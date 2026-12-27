import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4243789)) (.fork (leaf 11545476112387) (leaf 4260113))) (.fork (.fork (leaf 62129856913489) (leaf 55974555)) (leaf 66527500640329))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 139104933028021)) (leaf 141304358985975)) (.fork (.fork (leaf 96214716899367) (leaf 53331750395921)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 97318524526737)) (leaf 69827243729007)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 846815668756377456688769843222)) (leaf 4424093))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53689057392)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 58022805) (leaf 4366867)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 44025258081)) (.fork (leaf 95111849844781) (leaf 4456849))) (.fork (.fork (leaf 109411004637315) (leaf 50064736314)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4374793)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4276565) (leaf 1247920940039705221737177874552)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4334095)) (leaf 4227373)) (.fork (.fork (leaf 4473317) (leaf 70926084087889)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4555259)) (leaf 133605897429091)) (.fork (.fork (leaf 4309329) (leaf 29139004465157)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 114912858316945)) (.fork (leaf 4522457) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 139105067229307) (leaf 47830836387863)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 54893079)) (leaf 569)) (.fork (.fork (leaf 575) (leaf 4571571)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4260217)) (leaf 4243763)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 22541666164743)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 123709622395033)) (leaf 140202833862815)) (.fork (.fork (leaf 4588017) (leaf 119311441272983)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4243813)) (leaf 105015105871919)) (.fork (.fork (leaf 4424109) (leaf 4522495)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 70926084087873)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4505991)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 476665144109)) (leaf 35737416605737)) (.fork (.fork (leaf 4473321) (leaf 130306155323469)) (leaf 54680061))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 138004750229731)) (leaf 454248047345)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4292877)) (leaf 133606032564323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4571545)) (.fork (leaf 655) (leaf 7129))) (.fork (.fork (leaf 4374827) (leaf 39058595863)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 17044242358287)) (leaf 29140078370853)) (.fork (.fork (leaf 647) (leaf 15971647750865510403)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 817101480593356630685620125706)) (leaf 437603017411)) (.fork (.fork (leaf 123709622493337) (leaf 118209782145159)) (leaf 56138415))) (.fork (.fork (.fork (leaf 54696447) (leaf 140202699579599)) (leaf 69827243532351)) (.fork (.fork (leaf 66527500738601) (leaf 58039191)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 134702322573365)) (leaf 4325725)) (.fork (.fork (leaf 70926889525313) (leaf 52642485)) (leaf 55056939))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 911196409186092210184164016176)) (leaf 124808194449539)) (.fork (.fork (leaf 99516339658901) (leaf 125908377215173)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1010224359954776731096469012504)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 53330676293661) (leaf 4555237)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4587983) (leaf 53385567)) (leaf 65427317907539)) (.fork (.fork (leaf 95117218521101) (leaf 137997098901595)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 66526963769431)) (.fork (leaf 935920755438411884356153589818) (leaf 109410601984131))) (.fork (.fork (leaf 55531042021381) (leaf 1049828770395719859609753681960)) (leaf 653))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 140204578791547)) (leaf 46732801122309)) (.fork (.fork (leaf 127008828317795) (leaf 4325653)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 55417431)) (leaf 4309265)) (.fork (.fork (leaf 136905775554777) (leaf 4211019)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 127008962797667)) (leaf 99509896388659)) (.fork (.fork (leaf 120406926319643) (leaf 22541666164741)) (leaf 122610110881943))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 58384765)) (leaf 101716973658265)) (.fork (.fork (leaf 17043571204103) (leaf 443375084243)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4325665) (leaf 1143923699357457876775989264462)) (leaf 123710025179351)) (.fork (.fork (leaf 68727060930605) (leaf 62125695688749)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 55810695)) (leaf 4407759)) (.fork (.fork (leaf 444985893593) (leaf 16084304263614980227)) (leaf 4268551))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 478275953455)) (leaf 67627683438675)) (.fork (.fork (leaf 4538777) (leaf 141303419248833)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 136903762043081)) (.fork (leaf 70926621089897) (leaf 54499815))) (.fork (.fork (leaf 48453926946) (leaf 441898509007)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 4399639) (leaf 38521659407)) (leaf 136905372803303)) (.fork (.fork (leaf 132506789404841) (leaf 53332287348821)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 136904298930389)) (leaf 135801968320663)) (.fork (.fork (leaf 132503030849709) (leaf 127007486189767)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1084492905179650891422031331382)) (leaf 4555181)) (.fork (.fork (leaf 96214716899371) (leaf 443777786579)) (leaf 4227441))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 926053502972490749277473914934)) (.fork (leaf 55530505150469) (leaf 4555257))) (.fork (.fork (leaf 57056031) (leaf 4276489)) (leaf 56892171))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 123709890863261)) (leaf 140204578857083)) (.fork (.fork (leaf 70926889607261) (leaf 4342101)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 141304224751857)) (leaf 55401045)) (.fork (.fork (leaf 623) (leaf 4440571)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 56367819) (leaf 100617327796375)) (leaf 4276521)) (.fork (.fork (leaf 4588027) (leaf 125909316690019)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 127005875364007)) (.fork (leaf 4424129) (leaf 473711993635))) (.fork (.fork (leaf 47832447049751) (leaf 990405230067978467210733617168)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1247918824308831417896466317432)) (leaf 4587977)) (.fork (.fork (leaf 140203907735727) (leaf 34636696870927)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 58384657)) (leaf 69826572574767)) (.fork (.fork (leaf 4489697) (leaf 4374835)) (leaf 4473301))) (.fork (.fork (.fork (leaf 55450203) (leaf 56695539)) (leaf 4530727)) (.fork (.fork (leaf 4522497) (leaf 4440525)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 95110776053773)) (leaf 4358505)) (.fork (.fork (leaf 69827243728991) (leaf 136904835670185)) (leaf 4555235))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4292961)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 66526426865689) (leaf 112707257475149)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 66527500509225)) (leaf 139100905971885)) (.fork (.fork (leaf 124802288099427) (leaf 141304224686305)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 43756789853) (leaf 123709085573325)) (leaf 110512261111943)) (.fork (.fork (leaf 141303956250817) (leaf 66528305913909)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 133)) (.fork (leaf 473577759523) (leaf 70926889590881))) (.fork (.fork (leaf 58384741) (leaf 4506059)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 683387635040034771392100712452)) (leaf 57645927)) (.fork (.fork (leaf 4587981) (leaf 85221748859011)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 792339658304644129070137147424)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 130307497500845) (leaf 140202833862863)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 58384681) (leaf 4555249)) (leaf 43432789811215)) (.fork (.fork (leaf 641) (leaf 61027123585063)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 91818415939715)) (leaf 70926084153425)) (.fork (.fork (leaf 44964896879) (leaf 4440477)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 4538837) (leaf 131404458745903)) (leaf 4342025)) (.fork (.fork (leaf 65424633258023) (leaf 4440501)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4456911)) (leaf 4309361)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 767577834835439091427274276902)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 70926620958809)) (leaf 121510330736837)) (.fork (.fork (leaf 437334549187) (leaf 1158785629363652716749034913876)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 136904835899593)) (.fork (leaf 130) (leaf 4489665))) (.fork (.fork (leaf 134702591025205) (leaf 139105067032699)) (leaf 926053502972486242928262037558))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 124808731320451)) (leaf 4210987)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 990414902064898750246649167888)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 84122371432583)) (leaf 54532587)) (.fork (.fork (leaf 4292909) (leaf 4538849)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 57285435) (leaf 137997233135739)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 129207986053219) (leaf 4506057)) (leaf 70925010329681))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 64328208916533)) (leaf 4555253)) (.fork (.fork (leaf 31339772813353) (leaf 140204444672215)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4465183)) (leaf 45501833335)) (.fork (.fork (leaf 69823216672815) (leaf 68726792429613)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 29140078338053)) (leaf 58186665)) (.fork (.fork (leaf 100617059377319) (leaf 673482905652448238364382052364)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 70927023743041)) (leaf 141304224555201)) (.fork (.fork (leaf 132505178595533) (leaf 1129071441495734758279226654792)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 141303956119745)) (.fork (leaf 140204578824383) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 17044108140551) (leaf 43891023967)) (leaf 4473241))) (.fork (.fork (.fork (leaf 4260207) (leaf 22541666230281)) (leaf 4227353)) (.fork (.fork (leaf 4276505) (leaf 58219437)) (leaf 4391281)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1267728283084220669928156954752)) (leaf 100615985488007)) (.fork (.fork (leaf 57465681) (leaf 4522453)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 455858856691)) (leaf 136905775440087)) (.fork (.fork (leaf 53332690018391) (leaf 69823216607263)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 112711552966797)) (.fork (leaf 47830836371463) (leaf 140204577906811))) (.fork (.fork (leaf 4407791) (leaf 4588003)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 673) (leaf 69825498701903)) (leaf 58384717)) (.fork (.fork (leaf 95115071037453) (leaf 58384737)) (leaf 53332555735073)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1064700371882249584611865968686)) (leaf 4309317)) (.fork (.fork (leaf 42334217707533) (leaf 58384671)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4391293)) (leaf 4260161)) (.fork (.fork (leaf 58384693) (leaf 47380054034)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 62128917192721)) (.fork (leaf 4210975) (leaf 33538661785629))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 881482221023039860632889884708)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 132506252353681)) (leaf 4497955)) (.fork (.fork (leaf 4530727) (leaf 577)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 136905775554793)) (leaf 80823433846787)) (.fork (.fork (leaf 7194383321030331514884) (leaf 67626072694811)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4424137)) (leaf 439079592649)) (.fork (.fork (leaf 22541129293829) (leaf 66524279119897)) (leaf 4210983))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4424081)) (leaf 70926889525345)) (.fork (.fork (leaf 96210421899303) (leaf 70926621089889)) (leaf 4325755))) (.fork (.fork (.fork (leaf 455724622579) (leaf 62129722662957)) (leaf 35736342749201)) (.fork (.fork (leaf 57105189) (leaf 35736342732825)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304358985967)) (leaf 4424169)) (.fork (.fork (leaf 461496689413) (leaf 469148033815)) (leaf 4301323))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 2698708711537573147103288501221146424141955106)) (leaf 629)) (.fork (.fork (leaf 4506031) (leaf 110512261243017)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4227345)) (.fork (leaf 53959077) (leaf 53332287348761))) (.fork (.fork (leaf 4424185) (leaf 78624276406403)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 154) (leaf 112705109844037)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 53795217) (leaf 4571575)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 463107498759)) (leaf 68727329169461)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1084509830141125496230477217846)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53614971)) (leaf 62129454227497)) (.fork (.fork (leaf 4473319) (leaf 4211031)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 39192829977)) (leaf 138003407855771)) (.fork (.fork (leaf 136901614280873) (leaf 911196409186092210183895384112)) (leaf 4391251))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4538781)) (leaf 98416693764227)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 117110136348821)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 5014111)) (leaf 434515632827)) (.fork (.fork (leaf 469013799703) (leaf 42334217674757)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 53332555735117)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4276535) (leaf 58384705)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 135804653068439)) (.fork (leaf 4424105) (leaf 86322065875085))) (.fork (.fork (leaf 4538769) (leaf 26)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4473299)) (leaf 129208120270947)) (.fork (.fork (leaf 4292907) (leaf 64328745918563)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 41743278143)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 130303739125805) (leaf 14844950634499)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4309289)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 29138736029701) (leaf 99509896421429)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70925010083873)) (leaf 665)) (.fork (.fork (leaf 53332690051161) (leaf 1143928535577249675704961974350)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 4506097) (leaf 475188568873)) (leaf 56171187)) (.fork (.fork (leaf 4325729) (leaf 86322064891931)) (leaf 68727732084845)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 43354087511)) (leaf 135805189939383)) (.fork (.fork (leaf 70926621024345) (leaf 4424089)) (leaf 55433817))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 48934106603545)) (leaf 469282267927)) (.fork (.fork (leaf 105015642808479) (leaf 119311441666201)) (leaf 4227341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 18143888236557)) (.fork (leaf 132506789388457) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 57809787)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 1168690358751333830316596068440)) (leaf 645)) (.fork (.fork (leaf 4522423) (leaf 96211495673871)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1129071441200555326253214793800)) (leaf 35737953558581)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 53286355050)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4227393) (leaf 42951385169)) (leaf 4440573)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53331750412305)) (leaf 8246941245443))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 57826173)) (.fork (leaf 4506001) (leaf 58384767))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 40266702889)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 432904823479)) (leaf 4440531)) (.fork (.fork (leaf 117111747322053) (leaf 97318389293101)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 950815326183454880137596502112)) (leaf 4522421)) (.fork (.fork (leaf 92918464454791) (leaf 4292989)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4325695) (leaf 4260151)) (leaf 58384685)) (.fork (.fork (leaf 70927023825015) (leaf 737863646672391243276268879882)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 37933755179011)) (.fork (leaf 48856629288) (leaf 4243805))) (.fork (.fork (leaf 4391269) (leaf 51133264076869)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 52828443) (leaf 226)) (leaf 132507192058031)) (.fork (.fork (leaf 99515801968661) (leaf 112706183602251)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4243757)) (leaf 86322065793051)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 107212249784323)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4211043)) (leaf 53332555767885)) (.fork (.fork (leaf 4432411) (leaf 138005287166179)) (leaf 66528440164439))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4522489)) (leaf 136905372803273)) (.fork (.fork (leaf 135805190037703) (leaf 45099130993)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 34638307647519)) (leaf 57088803)) (.fork (.fork (leaf 35737416622125) (leaf 1064700371882249584611597336622)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 132506789404873)) (leaf 96217938911367)) (.fork (.fork (leaf 70927023349823) (leaf 4292891)) (leaf 4407803))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4456951)) (leaf 53330676293649)) (.fork (.fork (leaf 18143888236565) (leaf 57432909)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1188499817268455153417690808416)) (.fork (leaf 583) (leaf 136904835899561))) (.fork (.fork (leaf 4571561) (leaf 140203773255855)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4391291) (leaf 47782756376)) (leaf 4407731)) (.fork (.fork (leaf 57662313) (leaf 827006209981051255601953849414)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4505999)) (leaf 106114751783085)) (.fork (.fork (leaf 56548065) (leaf 1138976170440675999679115264076)) (leaf 4391287))) (.fork (.fork (.fork (leaf 4489723) (leaf 132504104607917)) (leaf 639)) (.fork (.fork (leaf 128106594902153) (leaf 66528037642313)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 47830433718279)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4588021) (leaf 131403384938543)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 26941189365801)) (leaf 40669405231)) (.fork (.fork (leaf 53008689) (leaf 34638307581975)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 1242968575345848894931856703606)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 62125695672361) (leaf 53221707)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 136904298930391)) (leaf 131407277777123)) (.fork (.fork (leaf 68727597867061) (leaf 135805726941411)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 106115288703145)) (.fork (leaf 841863304062539150880236142612) (leaf 55531042086981))) (.fork (.fork (leaf 40132468775) (leaf 4358523)) (leaf 653673446877058986333161201670))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 116008879808643)) (leaf 137997233119347)) (.fork (.fork (leaf 58384725) (leaf 4358443)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53328528777233)) (leaf 72019286728707)) (.fork (.fork (leaf 4276503) (leaf 123709085556937)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 72019286777859)) (leaf 45631544647683)) (.fork (.fork (leaf 123709085556881) (leaf 120406926254107)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 470624609051)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 53565813) (leaf 76424849481731)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 945862961526514563876414799934)) (leaf 87420906365063)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 1010224360840251973481320742936)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 66528440148023)) (leaf 105015105904807)) (.fork (.fork (leaf 4334095) (leaf 4260159)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 16084238292916330507)) (leaf 4358529)) (.fork (.fork (leaf 100617059360903) (leaf 87421711769627)) (leaf 130305886822477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1228113899115955196763739390064)) (.fork (leaf 96218744217647) (leaf 1105924))) (.fork (.fork (leaf 140203773452463) (leaf 101717107974297)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 4538825) (leaf 472235418401)) (leaf 135804250415255)) (.fork (.fork (leaf 4391295) (leaf 127005338443943)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4391257)) (leaf 52883652708)) (.fork (.fork (leaf 4424177) (leaf 1257824460501553204927940493436)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1005271996146404661023355322390)) (leaf 70926621139049)) (.fork (.fork (leaf 4235779) (leaf 46173003905)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 35738221977645)) (.fork (leaf 4243835) (leaf 95115071037483))) (.fork (.fork (leaf 112706183635021) (leaf 802244385921482852506127581188)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4227425) (leaf 134702322327605)) (leaf 128104447402121)) (.fork (.fork (leaf 140204578660475) (leaf 1049843277800703140339202981928)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 57252663)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 453979579121) (leaf 141303956299993)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 4325659) (leaf 1158785629216065251710269030484)) (leaf 46843117578)) (.fork (.fork (leaf 136905641238745) (leaf 4309347)) (leaf 69827109511255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 931005867666333557036501631032)) (.fork (leaf 83022322917507) (leaf 657))) (.fork (.fork (leaf 95111044505613) (leaf 1109252612881106658073752371264)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4243755)) (leaf 99509627953173)) (.fork (.fork (leaf 99509896388629) (leaf 861672762837914890463374573596)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 831958574674831012416107118608)) (leaf 123709622493385)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 97318390276241)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4325757) (leaf 4407683)) (leaf 114912455172233)) (.fork (.fork (leaf 57613155) (leaf 643)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1193447346517305449837751713954)) (leaf 4432411)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1163730740281207899548793618518)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 85218258280459)) (leaf 52822711)) (.fork (.fork (leaf 4571549) (leaf 53025075)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 96218744414351)) (leaf 68726792233005)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 67627817787491)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4522393)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 4407711) (leaf 633)) (leaf 4374825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 56498907)) (.fork (leaf 112711552868493) (leaf 105015105872015))) (.fork (.fork (leaf 4342099) (leaf 762606125262424593148619816980)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1134023806189564056888371396682)) (leaf 4506061)) (.fork (.fork (leaf 4276537) (leaf 136904835915945)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 139104127590573)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 107211712913411) (leaf 55630449)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4260137) (leaf 119310501748873)) (leaf 127008023060679)) (.fork (.fork (leaf 53823291506) (leaf 4268551)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4227421)) (leaf 4276533)) (.fork (.fork (leaf 136905372803241) (leaf 35736342749209)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 4506029) (leaf 112706183602245)) (leaf 134705812644067)) (.fork (.fork (leaf 14844279480323) (leaf 4243781)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 56335047)) (leaf 139103053652125)) (.fork (.fork (leaf 4358513) (leaf 454113813233)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 67627683438643)) (leaf 4522491)) (.fork (.fork (leaf 631) (leaf 836910939368709853920291733522)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 140204578693311)) (.fork (leaf 4497955) (leaf 112705378295877))) (.fork (.fork (leaf 4506083) (leaf 58384753)) (leaf 4456927))) (.fork (.fork (.fork (leaf 4489629) (leaf 95115071168557)) (leaf 4391267)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 1109271653573455062323789299776)) (leaf 61027123585039)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4555189)) (leaf 80814775779332)) (.fork (.fork (leaf 58384665) (leaf 87421577420827)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 435992208065) (leaf 54712833)) (leaf 136904298930377)) (.fork (.fork (leaf 464449839883) (leaf 4588033)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 437737251523)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 727958917284696616160911966214)) (leaf 599))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 136905775440055)) (leaf 70926620958785)) (.fork (.fork (leaf 56187573) (leaf 4473303)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4473271)) (leaf 53331750395977)) (.fork (.fork (leaf 4489679) (leaf 53332287299657)) (leaf 4506085))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 7147429601283)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 53331750035473) (leaf 99517815234611)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 80823165411331)) (.fork (leaf 16079734143533146123) (leaf 123709085573321))) (.fork (.fork (leaf 129207851573347) (leaf 1238016210762704572061983604852)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 54860307) (leaf 99513654517813)) (leaf 4407703)) (.fork (.fork (leaf 4473239) (leaf 140204578889967)) (leaf 39033669476355)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 51129237069837)) (leaf 635)) (.fork (.fork (leaf 67626206978075) (leaf 66528037642341)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 70925010329689)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 4211071) (leaf 123710025113807)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4440565)) (.fork (leaf 4473315) (leaf 4473257))) (.fork (.fork (leaf 66526426882073) (leaf 53332690001999)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 54139323) (leaf 4407687)) (leaf 95111849811981)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 138005018534011)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 26941055115281)) (leaf 24740152582149)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4358445)) (leaf 4358451))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 42280214599)) (leaf 114912724066449)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 54843921)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 478410187567)) (.fork (leaf 4227429) (leaf 103916265447477))) (.fork (.fork (leaf 4571585) (leaf 451026428647)) (leaf 55958169))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 58384719)) (leaf 4391279)) (.fork (.fork (leaf 464852542219) (leaf 4407755)) (leaf 4342019)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 95119232573485)) (leaf 132507057627309)) (.fork (.fork (leaf 54663675) (leaf 119311307448473)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4456895)) (leaf 106114751766673)) (.fork (.fork (leaf 136904298930329) (leaf 69827109511223)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 139105066262651)) (leaf 48933703852101)) (.fork (.fork (leaf 53017886822) (leaf 56154801)) (leaf 4571537))) (.fork (.fork (.fork (leaf 42817151055) (leaf 679)) (leaf 4522397)) (.fork (.fork (leaf 141304358969569) (leaf 12644987756547)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 54628696190)) (leaf 5014110)) (.fork (.fork (leaf 42686259806) (leaf 62126769446957)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4407775) (leaf 931005867666333557035696324664)) (leaf 436126442177)) (.fork (.fork (leaf 76425118900227) (leaf 1228113899115955198962762645616)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 70922862583841)) (.fork (leaf 99517816021045) (leaf 85218258296859))) (.fork (.fork (leaf 122) (leaf 51132727140421)) (leaf 58383297))) (.fork (.fork (.fork (leaf 4407763) (leaf 59930430972003)) (leaf 40134925950981)) (.fork (.fork (leaf 136905641205941) (leaf 30239724216359)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 4456929)) (leaf 57449295)) (.fork (.fork (leaf 120407060602907) (leaf 438945358537)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 13745036271621)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 31339638497305) (leaf 118211393151111)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 466194883345)) (leaf 51132727140365)) (.fork (.fork (leaf 35738356211743) (leaf 57072417)) (leaf 250))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 141304358969585)) (leaf 53332690001951)) (.fork (.fork (leaf 139103322218653) (leaf 5021876)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 62127843418185)) (leaf 39033266823171)) (.fork (.fork (leaf 141304224751841) (leaf 92919001325703)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 141303956250849)) (leaf 51944013910)) (.fork (.fork (leaf 121509793800269) (leaf 70927023824991)) (leaf 4276579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55990941)) (.fork (leaf 4555177) (leaf 4276581))) (.fork (.fork (leaf 4342109) (leaf 119311441764563)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 50467438656)) (leaf 132505178546321)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 55040553)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 53188935)) (leaf 4227449)) (.fork (.fork (leaf 4243837) (leaf 4227369)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4407727) (leaf 58384687)) (leaf 120407194820635)) (.fork (.fork (leaf 4358441) (leaf 140203907735783)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1228113899115955198964373520496)) (leaf 473846227747)) (.fork (.fork (leaf 140202833862871) (leaf 57990033)) (leaf 112713566560333))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 96210421899279)) (leaf 69823350956063)) (.fork (.fork (leaf 443643552467) (leaf 16516641038191779955)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4538829)) (leaf 4301323)) (.fork (.fork (leaf 58203051) (leaf 2163392811492445440261135065858036871672676356)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4571523) (leaf 85214097530899)) (leaf 123709622509769)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 132507057823917)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 757673105447744466510940487698)) (.fork (leaf 70927023611969) (leaf 4407695))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 95118293082253)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 56728311) (leaf 4440499)) (leaf 54494462076)) (.fork (.fork (leaf 4391239) (leaf 105015105904783)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4276531)) (leaf 455456154355)) (.fork (.fork (leaf 22541129293831) (leaf 69827243663455)) (leaf 4210991))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 43433863553039)) (leaf 58006419)) (.fork (.fork (leaf 4489725) (leaf 141302345474265)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 442032743119)) (.fork (leaf 4555201) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 85222151577731)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4972590)) (leaf 98)) (.fork (.fork (leaf 4522451) (leaf 72018481422339)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 851768033450251791294456725528)) (leaf 4424165)) (.fork (.fork (leaf 4571573) (leaf 72019286745091)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4456857) (leaf 135805324288227)) (leaf 4588001)) (.fork (.fork (leaf 130303739076653) (leaf 4374849)) (leaf 40133315338245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4522487)) (.fork (leaf 56908557) (leaf 53975463))) (.fork (.fork (leaf 4292987) (leaf 133605898084451)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 601) (leaf 4211027)) (leaf 52229017165851)) (.fork (.fork (leaf 34636696870935) (leaf 4563499)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1044890913106860332580175134758)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1267728283084220674327277469824)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4588005) (leaf 4309323)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 132503030833297) (leaf 53762445)) (leaf 66528440295513))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 451160662759)) (leaf 85214231748619)) (.fork (.fork (leaf 4440533) (leaf 16408554645524209763)) (leaf 4596271))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 460154348287)) (leaf 121509793849421)) (.fork (.fork (leaf 131403384741935) (leaf 4260209)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4260121)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 106115691372719) (leaf 106115691323567)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1188499817268455151218130681952)) (leaf 4210999)) (.fork (.fork (leaf 4227417) (leaf 437468783299)) (leaf 4506023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 140200551833775)) (.fork (leaf 4211023) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 708149458509379421723259224078)) (leaf 4407799))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 140203907735759)) (leaf 138005018599603)) (.fork (.fork (leaf 55528894341157) (leaf 649)) (leaf 4243739)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4342033)) (leaf 4342093)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 66524279136309)) (leaf 671))) (.fork (.fork (.fork (leaf 4358521) (leaf 1138976170883411369896697168012)) (leaf 4407783)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4555261)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 134702322065461)) (leaf 4342047)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 112705378295821)) (leaf 4456953))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 467671458581)) (leaf 55253571)) (.fork (.fork (leaf 53332689936415) (leaf 23641312026627)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 54319569)) (leaf 114912724033613)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 625)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1025081454921766890906921844766)) (leaf 4358525)) (.fork (.fork (leaf 110511187435657) (leaf 141304224768237)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 70926889590897)) (.fork (leaf 58384761) (leaf 56924943))) (.fork (.fork (leaf 4227337) (leaf 841863304062557166928214507588)) (leaf 53942691))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 70926889607277)) (leaf 54876693)) (.fork (.fork (leaf 137997233119323) (leaf 133606435217507)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 767577834835439091427274178582)) (leaf 4424161)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 46574649350)) (leaf 5218380))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 132506252353741)) (leaf 136904835801289)) (.fork (.fork (leaf 4325697) (leaf 4465183)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1138976170883411369896294056012)) (leaf 35738356211759)) (.fork (.fork (leaf 42682916941) (leaf 62127843434573)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4571565)) (leaf 4260193)) (.fork (.fork (leaf 45636067449) (leaf 128107668906183)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1183547452611514839356069363806)) (leaf 99517413531813)) (.fork (.fork (leaf 44535388905489) (leaf 461630923525)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 38790127635) (leaf 140204578824415)) (leaf 4456879)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 51129505521691)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 138004481728683)) (.fork (leaf 136901614297269) (leaf 127005338427527))) (.fork (.fork (leaf 450892194535) (leaf 861672761804897222335639683100)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 4505987)) (leaf 53778831)) (.fork (.fork (leaf 70925010313297) (leaf 70927023808609)) (leaf 851768033450220264447797690392)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 62129856700463)) (leaf 123710025162959)) (.fork (.fork (leaf 4325683) (leaf 127008828350631)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 4563499) (leaf 66524816023605)) (leaf 4587989)) (.fork (.fork (leaf 127007083520135) (leaf 140204310323383)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 18143619719177)) (leaf 101716973494325)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 109411541508227)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53328528793617)) (leaf 70926889607285)) (.fork (.fork (leaf 50601672770) (leaf 68727732084829)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 120406925860891)) (leaf 615)) (.fork (.fork (leaf 53205321) (leaf 114912724066501)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 54352341) (leaf 92919001391241)) (leaf 130304007577645)) (.fork (.fork (leaf 52212482138) (leaf 132506252353737)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 131403384971311)) (.fork (leaf 55073325) (leaf 585))) (.fork (.fork (leaf 49796268086) (leaf 4473337)) (leaf 53332287299617))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4243797)) (leaf 464718308107)) (.fork (.fork (leaf 64328477483107) (leaf 56875785)) (leaf 4391255)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4440549)) (leaf 56531679)) (.fork (.fork (leaf 4276601) (leaf 16516702610843853027)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4292929)) (leaf 4456961)) (.fork (.fork (leaf 4456905) (leaf 57629541)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4456873)) (leaf 101715094462601)) (.fork (.fork (leaf 55614063) (leaf 35738356146207)) (leaf 4260105))) (.fork (.fork (.fork (leaf 53598585) (leaf 96216999387271)) (leaf 105015105675311)) (.fork (.fork (leaf 4407767) (leaf 141304358904033)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4456855)) (leaf 54303183)) (.fork (.fork (leaf 113811198697607) (leaf 128107668906181)) (leaf 4309293))) (.fork (.fork (.fork (leaf 53926305) (leaf 127004935774343)) (leaf 130306960629957)) (.fork (.fork (leaf 138004481728715) (leaf 4276569)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 54483429)) (.fork (leaf 101716972740661) (leaf 106115288703129))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 466060649233)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 133606166782051)) (leaf 68725718556749)) (.fork (.fork (leaf 4473267) (leaf 139104664461493)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 132506252353743)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 4374801) (leaf 4489713)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4374829) (leaf 68725987057749)) (leaf 35737953542169)) (.fork (.fork (leaf 439213826761) (leaf 4555239)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4456897)) (leaf 121506572230797)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 66526963769429)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136905775325399)) (leaf 139103322218701)) (.fork (.fork (leaf 53330676293663) (leaf 121510330736797)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 125906229502117)) (leaf 141304358772929)) (.fork (.fork (leaf 4210971) (leaf 53328528744465)) (leaf 4522465))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4374811)) (leaf 87421443301511)) (.fork (.fork (leaf 4227405) (leaf 118207768879239)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 871577492225609515379708264480)) (.fork (leaf 140204713140347) (leaf 4407779))) (.fork (.fork (leaf 138003407790235) (leaf 124807791796355)) (leaf 579))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 452637237995)) (leaf 48934106603603)) (.fork (.fork (leaf 44) (leaf 137996964618331)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 130306960662733)) (leaf 138004481663099)) (.fork (.fork (leaf 51407077454) (leaf 4325753)) (leaf 4456945))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 95118829920301)) (leaf 4407743)) (.fork (.fork (leaf 137997098901619) (leaf 464584073995)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 13745036271623)) (leaf 4424149)) (.fork (.fork (leaf 4227361) (leaf 4489645)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4424193) (leaf 118210990497927)) (leaf 443509318355)) (.fork (.fork (leaf 136905775308983) (leaf 106115557138605)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 827006209981051255601953849358)) (leaf 4276567)) (.fork (.fork (leaf 141304358985951) (leaf 445120127705)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4440523) (leaf 132506789388489)) (leaf 4342043)) (.fork (.fork (leaf 58399683) (leaf 56515293)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39fe73b8a09192a39f66c387609cef1efc13e8e7b93a20b3c5b18e791cf6314462a8e769cf739ec1ae88bb13a20f641678bc5013e35642e14e7b825a158c5288e49189e2adc6a98d550b862f143c383d9117539e66298c571cef300c7248ab71ceb25345284e7399822f32738c38108f61462737c5f512ad39b652d870915ca255c7334e6b89aa170a734c1b90ada1e2c2fa8e67890637641354e6585a201f2731cb5b1cbd39863c08e5f91aa13aa72ece5d192636245e24e5d9b0e1d8272dce1d1c4639662838d2111d5395e6918d271cab141c70d88ea9ca7394c6f38a8c9ca70e4c6918a8d1c3e141a728c26b1bc22a32727cb911c9b2c14725cc1107fd392640c86da9c8f20cc32d4e45880a196a721c9f70cb53906310865a9c7f076c32d4e3d9616196a71dc7310cb538e617f865a9c6f239432d4e358a02196a719c0470cb538c65eb865a9c5f1fac32d4e2d856e196a715c65b097e086a714c65b1696086a713c65b0686086a712c65b1262086a711c65b0a92086a710c65b1472086a70fc65b0cbe086a70ec65b0442086a70dc65b087e086a70cc65b0a2e24b270bc65b01e224b270ac65b175a24b2709c65b0f8a24b2708c6d10edd383e14c876e9c1b224c3b74e0b89561dba704c0710edd381e5fd876e9c0b24b4407865a9c0724b41f7865a9c0324b44f0865a9bff24b4301865a9bfb2a3c4964dfb84da24b26fcc04d125937de5ee892c9beb1fc44964df3938e24b26f8c5dd125937be2a9892c9bdb218c4964deb925a289c2a34de9925a082c2a34de7925a2cdc2a34de5925a0cc42a34de3925a247c2a34de1925a14d42a34ddf925a2f242a34ddd925a1f842a34ddb925a0ee42a34dd9925a26c42a34dd78cb608fc08a4dd58cb6115408a4dd38cb6007408a4dd1925a24e421c4dcf925a154421c4dcd925a047c21c4dcb925a28fc21c4dc996fe1dba6e3c3a70edd37164ce876e9b8716ac3b74dc182f61dba6dfcaa30edd36f6362876e9b770a243b74db991021dba6dbc49d0edd36d6031876e9b6711f43b74db18ede011419f4daf8ede0f1c19f4dad8ede26fc19f4dab8ede173c19f4da98ede066c19f4da78ede1bac19f4da58ede0ad419f4da38ede22ac19f4da18ede022419f4d9f8e0e04526cec45f0229366e01181149b3330d408a4d97822a2ef451a4d95822a0ec451a4d93822a16ec51a4d91822a2acc51a4d8f822a1b4c51a4d8d822a0a6c51a4d8b822a12b451a4d89822a01cc51a4d87822a2ff451a4d85822a24f421c4d83822a155421c4d81822a048421c4d7f822a291c21c4d7d908a1dba6bdc4130edd35e6503876e9aef10e431a81149aeb10e40f681149ae710e458c81149ae310e43a481149adf04ac21c4d6d949e10e26b5c677087135a612084389acf007c21c4d65986210e26b1c8590871358621184389abf285421c4d5d88722ab40004d5b88720a4c0004d59887212940004d57887201ac0004d558872202c0004d5388720fac0004d518b22086a6a7c15b04353536543821a9a971aac10d4d4984d2086a6a3c48104353516024821a9a872f6c10d4d418fde086a69fc3cd043534f6046821a9a772d3c10d4d398eea086a69bc349043534d649b821a9a67153c10d4d318436311432d4d2f843621ac32d4d2d8862086a695c21b167e196a694c21b066e196a693c21b0a7a196a692c21b17a2196a691c21b077e196a690c21b1372196a68fc21b13a6151a68ec21b0be2151a68dc21b036e151a68cc21b15c6151a68bc4e3067d345605b833e9a272de419f4d118f2e0cfa687c371067d34364b2833e9a172cd42a34d098ebe151a683c32f0a8d341648d85469a07151c2e0892c9a03151c36c892c99ff0a8c2a34cfd8a8e0ba44964cfb843605f451a4cf984362a9451a4cf784361b1c51a4cf584360a2c51a4cf3984a0cfa678c1c1067d33be575833e99db1c4c19f4ceb85ba0cfa674c8cb067d339e270833e99cb2dc419f4ce38f260cfa670c36d067d337e4ae833e99bb0cfc045876e99b70cfc5a6876e99b31dc419f4cd7867e0d143b74cd5867e24cc3b74cd3867e152c3b74cd1867e04643b74ccf867e19843b74ccd867e088c3b74ccb867e11043b74cc9867e00243b74cc7867e310c3b74cc5867e21a43b74cc3867e194c3b74cc1867e04343b74cbf8a220cfa65ec645146932ee0fe8a3499732ca451a4cb78eae28d265ac327146932ce4888a349963149c51a4caf820228d2656c7d3146932ae4458a3499532fdc51a4ca7901a28d2652c3ed1469328e51a88cf0229328651a80b50229327e51a8b75022932763ca8a34993728d44b18114993328d409e8114992f28d43458114992b28d42338114992728d40178114992328d460d8114991f28d44fd8114991b28d43138114991728d42de8000991328d40c48000990f28d455a8000990b28d436b800099070cfc1e8876e990306ac19f4c7f95aa0cfa63ec6f7067d31ee162833e98f3132c19f4c7780022d5c51a4c7580021df451a4c7380020d4c51a4c718e160002637c4db000131b6055800098d72dac0004c698f1a0002633c02700013196416800098c710040004c6193e6000262fc00114fa10e262ec0010d4a10e262dc25f0001316600089bd0871315e0008ac70871315600086e90871314e00084bd0871314600080870871313e0008b470871) (q (ReplayFast.packedGroup 6 0x24fc2178651124214dc4d98191097202040e7871f17120dec01e88470a1e2e9c0b786bb1cba2b747358bc517ce0b3c7e5834ea02329ac500500f9a221ada806c6430439402e4bc83aea0133e8c42f500788662a7a802c5a902e93f366bd8fcca0073efc35f50019e02085a7ffc2e71ffb2904117893f14553fce7f98c4f156e158c73f857f11ae3024370810b1676048c5204ffb9a5e130a7fcca55199e0d827fbcf031bbe10a442f83ad176e268c3538ef91ae235d46d94ff58cb2358c19d4ff39c9229440968e7f0afe235c60486e102162cec0918a409fe33e3c5e24fef974e18dc2bf8fed91ae290460481230dc22cec0854fb39ea23724620844d176e0c94353800d1f653fae6288c4f1482048c59d810b0dc2302446b857f1cfe3a6c2b186ff156e3fa63c38fe79aa6170a7f2c2f11fc73024370810b16763f860918a409fbf25bc16687271af63c0c20687e51fb6085a7cecf9d18953f767b0834d15563bf40d04fdb88763f241064fd99f862a7a7ebc0e51fab118c21a4fd3888e063c55c4e799e4e28c2735cc591cd639e27e8cee906be258425a4e5d8ff6124435d8ba7108e39727decf511b723ef27e7c72714613f363f2820c9f97355c6ad8e829f932c9c11a4fc79af60ef47e28fad16713f166bd8e110abe0ef44cb4fc38866312a7e0cdb91af6373c6e58b391f5a2a727dfc97917513ef60e58a229f7705d42d486de9f73091c52c8bb71136182a7dbc8651f6b118c2784fb3944618746d94fb18d6e397a7d7cb27088d3eb65d4897918813eae321866a9f531f944cb4fa7928e397a7d2c3af1f4725e41334fa191362ae45db8b2714b2111c1238f0d0eb93e7e3ea8f9d886600527cdc44d0b5200327cccc4b1f2f10cc61c4f959aba356c5e28c591cf2170c26a8e5d15ba211c7c887fa9f272f9c5e24f91974e1aea7c7cbe7059d39de1048a7103de39da7c6cddf1bca3e2e241826b15ca04d2729ca8d1bce387c7128e531efa23ac6908d271f11394e426858705f61ca41c0847b1ca53e2628383931c963e1e1c0847a9f0b3df44754e6f9bbe37947374f8385f60e0423d851909361b045d78a8d1852387c7c0c5870e52141a7bfc26f01c2280453588d317fe2efc32487091d2615b4213852f095e1c6c2ba883b11e205941a74f7d982220aa725ce4b03ad393672680ce9ef7282473b4e7b953639ea7bcc81915f5397e1758e5e9eef03145c14f758f420dda7b9c96b0af13dc60a28a6c9edf1a5c12c4f6d88ea00e27b5cc2310813da62088a049ecf18c40f44f65962e1d1a7b1c31111e93d8628680e89ebf2e8c3dd4f5d873226327adc59d02d53d6624580529eaf2f8c3fb4f5587a6272a7a9c5e503593d4656b86f89e9f0b2445a4f4d899e02627a5c12714993d26339823c9e8f30bc42a4f45883a28427a1c63f03ed3d0659287509e7f0c844844f3d8a4203ea79dc63b1cc53ce60f98e629e6f2c7c7314f358e96398a799c31b1cc53cc64808e629e5f398c274876e9e5b398c060876e9b9337247314f2b8d26398a794c2551cc53c9e2388e629e4b00d47314f23983e398a790c83d1cc53c7e2078e629e3b280c7314f1b8c5a398a78cc1e51cc53c5e1aa8e629e2b398c4a18e609e27398c0928e609e23398c3388e609e1f398c11c8e609e1b398c2278e609e17398c00b8e609e13398c6158e609e0f398c4288e609e0b398c20d8e609e07398c46f876e9e03398c27b876e9dff2d547314efd8ef2398a77dc3511cc53be640c85b508713bde43c8e609deb12547304ef380b63982778cbe91cc13bbe3ff8e609ddb0f747304eeb9cc200ec19f4cf399e63982774ce6110860cfa773cba51cc13b963de8e609dc70e6c7304ee1931e398276fc59f1cc13b760b68e609db72a5c7304ed98d72398276bc2791cc13b562468e609da7398c42b8e609da3398c20f8e609d9f284c7304ecd9cc219047314ecb9cc207e47314ec99cc21d4c7314ec79cc20c8c7314ec59cc2242c7314ec39cc6148c7304ec19cc203f47314ebf9cc22ed47314ebd9cc21f347314ebb9cc216c47314eb99cc22fcc7314eb79cc20c5c19f4eb59cc223e419f4cbf997e3982759ce61065a398a758c5311cc13abe5e08e609d5b1f647304eab876a3982754cba30f760442753c7b70c561a441728aab03493a964c2834e9d47130c2834ea1802a3a7e21986049c9f393c7258c1100861a8c1c0839305f6075c4158e569d3739dc31b8a09174e1aec5f38e5c9d3b37a454687d70c923a4c6f58de51bbe1b0428c8e9d1c9630447278deb1bca0bec0eb8e8f10560f3c72b852f0726109c351856d063a05dc74d4e9d8702010c23d831d072605dc67e8e6f890639bc1354e9b8bea09aa749ca5b1bca3a4a74cc31111ea37346e88a629d2f0b541354e9594b63a4e572826a9d1f392c6088d291a4a0bec0eb882b1ca93a4664c8e91192e361c6c58e8f0ec13a466c48bc49d1f3a0c42382cf174e1aec5f34e8d9c9229446018c9b193201ec2598ab70b862f144a6849115ba1352745cc970a1e00f473e4e8998da0ab2743c7090d82146467e804308f60c741c981771bc617d41354e85964a1d441994e8396c63a0c6278c51156e170c04f85629d073924528812d129a027c55b8c550b853a067258c1105f6075c4158e5a9cff39dc73f8637174e1aec5048e5d17ce0b3c04f8d8b0b85) (ReplayFast.packedGroup 6 0x44de0f189ef168544d62b690c11bc209aa899cdc90eba062c51151319b96373414a512f9e5e157c7088a82a25b0eb461f8deca2573d144c15129839e2e22893cdb71ea2372461c8a9f0c9a25645f551259ea23724511504b886628ba752c3cf20ae0a740e4837300661d045498ea511e23a748254e719c36388c71285071ce20e4a891c4b1224323041db5007a00e28ba88fc34d221a2fe47e9d06d13c539be6f58e6f072543b66db81cb21d943567a88dc917e23f4c86a511d9ea2372430480b1065219345f5911ba00a003288cc57f1ef61d8288bce9f187144565558efd086a21bc001843b075a2edc1928b270236099c4f18103207202f414a8f5f03be40aa851c0310eee2fe2729ccfd1ca53a1e74390a2a227405c6909068a2231b941a050c983c64322816ce2b151a38a4360902d0a313e0e6918f82a0bf14dc82f842ca21f118c072502d9c4e40b2886cefd15561e6a816d02d1a42348c47583931efa41ae23d82fb070140b6835902ca12f296c57288c304d637846f18a8d0726425c43e510b9dea311a74bce970491440e30d9102a20f354c6ad9106a21335546ae9107a1663fca882c58709f2440e39489f11cb13e366f48a8d1bd63794124884d0a321b047c651019eb20a5a7c6cf8d072630a41358baf21ff21f416a50fd8b020afa87dc8d3028143e61378ad305863fcc3588d57069d43de1c1800b1a5943d652d86489f4f1adc7d350f39e6a3f72878cf51144543b66e490eca1df3804702870ca1db3d4451150eb9b96373444650c79c16260285ec0832179405e72d851909361b045d79017151a431c1c950e99ec210f2805c7772015439e67e8e53084e1f5c2978649079e41ac73650e59ec2311a84aca5b1d2a230c6f09094a1c730a407950e199fe34b43ed86e5044d437e321822aa1bb178449d50bd9b6a3c043ad868d217a017a86dce930c914146828834ea1b33dcc46e50d78e36259c15f5065a0ca2a3286acbf10c153f4e7e9875ca08f191c6dd9046a1a7290449f8650a1a3036c2838e4b0f55402e79988392015433e4598f16a08f2a24476904700d943367da87c0a19703845008a6b15ee40fc0d286a9069a14940778e689fab3f5427850c9871e01b2863cc291c4a43162c388eb218727c427c4e5b8c360bec1c0884d08f6161c1c984f90e5227c472d50a38ada3a0438484831bb637748515099a0d21c242b684270fae14bc32483cf14b642644614e698b4e36c40b9508f9ec2423a80dc66d203540661079018a0ab41540124e4f9c9e1d3273bc2f11ced394e7298e68a0af415c1954e819d021e2a860ce530be942fe1c9898108f6240a85ecfd9067542ee3ea84330551395630d8e54a123424453d4f8d99fa3e32737ce5319fa39ba85ccbaf18520e4a85bc26f0dea155c2178921136612e43078fe3206a0dec45886bb0d620d3c7e58f8f1f2942d600185a910d942ce1a790b18d6222c2857ce131c2e0f2a856cf2f1c223ce45418fdd070e42ae21986a8a1533c9c6de879b1462429e4f190a58b52000a6a1cf6b107e350c12b50a387262a34850c47b20c9427e843903ea13b12a4098509b9eee1b2284cce211c5238ac2838393151a1ca443e8587212f30a45d75051895e414284ac87d1519424e5db82671fb9424647589f111c1423e68c8d1d00094236081908b831e10ea844cfb51349421e7af902a9fc73f8c73b50858aba1c7413b508388661f52835cd271c42389c715850711d641ac5464f8393522cbc67e8e671a4e3e0c3248bbf079e38847138e2b0a0e23ac54689f110fa39464708baf14f62832733c24911860b5409a8e669f07395c2c3884d0a32186c67e8e6d1f061b047284e578c3613e439489f11cad42062c38e5589f21ca44f88e54a0ff2fb416a826aa0fb0c943d7500b9e06402a83dcf59112141be5a8906ea0f310cc5b950699f060e4c70e90170d8241a428350779206260283ac131130141ce1bd8846a05b38a48168392a0e3181c2ba506f9e063cec4ff900a9fcb25e444d4fef9cee3fbc73d8fe5123941b61928bb8a0d73df436090698e5214642c3884ca0cf21f446150658a321b027f0cfe11675418e7978a829fcb39e47f2842c9cf33c0473c506188c60dba82fc19101022bfa730cf4d1cc141767b18154a0b72efc5ff4e639a923544730c4d1116e39840c08e62a0b33d8c1315057986e41561b28e818372394e729831d1c9f010c7278e81070140fe0708a01207e29aa829cf6d0e71414638d81650aea413e41d88f0a09b143c20a837b206740cc38f504b907612bc824c71b0ae9411e02f9045a00e1f52821ce95143e012a726c47b1c9a036a820cb27133140fe57b81a5069a40e281ecf21067540ee3218810a0732f6478a87eca06f24844d95035974e18dc2bf8aff206702045208191127e194429b50318a6e0644040502f88c606ea816ce211c56141c738ca8d1c9639c43604fe39fc60bc2815cd851ba2375470b8224a0533d944635027826a2cba812c8d702161b84604502392ae1922729c28502ee394c28c50218ec2404c520500b81262fe480588aea03f380422e501d9ee215a280dc76520332f2c155881f09de39da80acc03156d394680b8e530a320a1472883930bea255c80a50179bce2a3280accfd0906376c54650139ef615fc46b8c090dc2042c59d8123116209bc35886f50aae))) (q (q (ReplayFast.packedGroup 6 0x3b7482f4f8397ce1bfa850cabd214222bc4bc8777075e359287ccdb51b7234c452090f901c2280453588d317fe26a45978f83202e45fc10481a90ef610bc49089b30972073c5c48e67192e326464d91871d163dec2c3816f0afe3e3484b834f0c921f5c8b784af1d1a1c6c2ba883b11e205948c586f51aa6355449f85c3178a19443c385370322020438f8aff06f610b473e86bb17ce1bfc1d287dc9ccf43e40708a0114d6234c5ff8f831cce082469890171cb629046db8db51b7636e471383cf177e3dfc32486f5212a425c49f89030b0e19444c08e550a6e06440408e5d18063a54128893b15a63f8c7f5842d074a1f7274ad0f901c2280453588d317fe3e0c69890171cce389c1e78bbf0c923a546dd8e5b212a240c4c090970b0e39545208f7f0dea24fc32885370322020472e8c0f1806082438f837b1f263bac686861b05f6080c3d58a5b15ca3adc6db8db51b72336c81a90f901c2280453588d317fe3e0c7338d31202e389c1e78dbb1cb62efc32490951206260484b85871caa29047bf86f5127e194429b8191010239746018db9041236dc736893b15a63fac1d287dca06b10b473b8aff206a3f8c604857f1cf62b4c3708e9b1276042c3ee919b145631e4749807d031a17141db838317260bf429c88ad0962136466c8e7312f60e2457c89511e7a266c3e38f5d1eda2a2c48e80db07560e3c350913b02c2269423185969d27303c7688edf1dc23b5406d822f123a0dac35088170fe60eac35980e5075a2bd410a83391e2a139a736cdbb21f203845008a6b11a62ffc7c18e5b1a62405c71383cf177e192484a89031302399c2ca82091efe1bd4520893f0ca214dc0c880810e3e0dec84b85871caa39746018f931de63bac6868eb71a0236dc66d8edd1cd93976104871f06f63e4c7bf86f5209a05bc72e8add1de63bac6868bbf0c923a4c75b8d011b6e36d466d917b22fa39fc49d857f04a22bfc2168edd0b2a39b47488c5700f639aa748cedd1b6a336c7488e8900f612cc7bc4e6d98c23194512842b10c230ec1c18b9309f614e42e282b91cd93a466db8cdb1576064c2e48ca707062e4c27d8539115a26bc736ccd91ce6055c1534f839a563e0a733d0f901c2280453588d317fe389c69890171cce0f3c5df8e6d0c913e4e6288c5918be32546018e7d1d061aec1678d891f253fa65c988ad19b13a6e73f8e9b22f61bfc7f44ca7957617241c184fb05be26bc153807d195e329c64e500f8dca1722733d0f901c2280453588d317fe26a45978e25151a388c1c991870b0e30a45d7887d1ccd39ce4a38e731cbe403c66c50f9948209bc37a893f0ca214dc0c880810e3e08241bd901b1b6e36d46dd8db919b6389c7128d3121f242dc748893b085a161c72b91871caa0f3c54691091aae300c1a786b111623fac1d287dca2134424883826f0dea41340b78e5d15ba39ac5e290b7085a3b7465f8ee91fe63a0c45882cf230201443588be70fba1edc1a786bb231e18ac6f28691017e204c1d98b2f1d2e21f4481898104a2343c03e85c5172622b48c285c3074a300c741904d02de46043ee8e4914a213544a68287156d3a46520826f0dea24fc32885370322020438f8e2706f63a446da90b7085a36e46ab8c03069e1ac44588feb074a1f72748cff31d2222c41e780510d621edc1a7862b0d2202fc40983b31f1a2cba8cecf4d0df5466e2b28f7aa33326a45ff5197920616544c0519591a629aa8c9ccbf055946467748edd00fa463e2b28e7c9c9b39341c9518d9e5a3bec6be8949048d452e8a58e7ca02303844699010a3173a44520837b0e3e02040c885370ca224fc37a8165069d45be3eb84af0e3615d441d88f11c4e31741a7816504121bd47f988b10d6203845008a6b11a62ffc5df83cf1d2245bc52051899eb637346e7837ca30f34946948e54a2b33d2c8ac4fa99c163ea28c2cc7318ee3362863cd23072634bc69088eb1c5a3df437682fb075a0e04130847b1b66240c8635183992a39f40a588d718121b840858b3b024629028c0c0550bd606cc7358491178945fe384856d084e041c14e81c906e600cc3a08a93130a23c41a7883b1d2615d4324871b0fae12ba8becf7f15a63fcc104517b825a158c5288ab7189e39228bcccfd22ef41a48bace711f09395e72b8e5aa2e7230425851718d620b0a747c58719ea33e46928d291d1e39543d5833d01b63bc410f516f927e0dec3289031a0621c7a6b2cf5717f235943674e518a0e23ac4f88e509cfb2e9c4238e7c9ef73dec73e50a19e061ddc0494e6f9cde4284749516d9a1e1194098516b9b923d4451151699b9e372c7088783132d3e1e6958e8f1f0e0e4a8b3c26f0de945966ab8ff30411458e0428ec513d539667138e211c970bec7258f7d1cb1458680d8a40a2bf40bc432515d8b5211328adcf9d146145664e78e789ccb33cc7a88ce11dc215cc73251578a823c3c5a051559ea23ba46588cbd0db9454e7a589cf228545167a88ee922894546744914f97620a928a6c00d064a05d48a4514b9afa3cb464f894f0cf2012c48e89491df6091a8a4cf711c160ca40588beaa28f3dc4705832916de2faa8a2ca531dbe1b728a1cf0114623e747425141a2623e7c7424fc9888e3f24742513f9e8e31ac1c64fe59ec237446e59039180a3f94133513d95a624ea89dc06d071e09aa89cc2fb0f55) (ReplayFast.packedGroup 6 0x3a8c7b3913b0d6e39a472f8d7d1eba251c1408cdd1fd6267c283919b0e513a8e8848f7722ca22c402887b70c561a4405f88131b1a3a6c1e783b31bd22a347258381165e3e342c384f91bca377c74b887d1bd63a8c8838d9b1b3a37ac6f48d8d1c5a1bb41d6817f1eee44244428aa71e4a459445880510f6e18ac34880bf10263a6c1e783b3151a392c1c08e6f143e012c3248bbf17fe234c5358a0101c209bc37a8141165e3e342c38de51bbe3a5c43e8ac9176e23643e0842915ea361c7e582cf1aba356c6908d270a0e0e4c520872908f624fc30d8519120619445a28a330d82260429b81910412020482690130e3e05bc3b0837b23021dfc7ca8be70b4a4274391917d0d2a00dc3ee8f6501aa24741eb879aa13b09ac57281350906343487e8dcf1b961adc54e8e5f1eba42744a34ea391d63df44f8872910e2141c6918eeb072611ec28c89030d8226046878ffb1de6120c09a8ae504d5466e30d8f7d146623ac693839308f6240c8cd4feb9ba2372c0d28eff1e6a175287ecdcf1b9a36ac8b58059117e1adc72f894719ca12a44ac856f02621ea487e5107a2123ddc8b288b100a21edc6c68e9b079e37a45468e4b070239bc3248bbf17fe18ac34882e5017e204c1d98b2f1f1a161c6f28e9710fa37ac71686ed075a11fc3e08dcf1b96441c8848f7722ca22c402887b70c561a4405f88131b1a3a6c1e783b31bd22a3472583811cde287c0258649177e2ffc4698a6b140203841728b2f1f1a161c27c8deb1c5a1bb41d6847f0d0237446e58e9111d63df44f8872910e2141c7758d171fd63a8a883c6b71cd2397c6be8f5d128e0a0466e914b11d63484693850707261ca423d861b120628cc8cdc981213b339484e514b89f237446e58f7d13e21ca443885071dd63fec7f5ced31dea069477f85d49d2309bc37a8f8d0b0e37a45468de51d2e21f47968d87193e3f2c1678deb1aba356c6908d270a0e0e4c520872908f624fc30d89030ca22d144c085370e4606441048081209a404c38f816f0ec20dec8c0877f1f2a45f434a803717ce1f7406a85a51af23a42884cf7722ca22c402887b70c561a4405f88131b1a3a6c1e783b31bd22a3472583811cde287c0258649177e2ffc4698a6b1402038413786f505ca2cbc7c687ab0b0e37ac71686ed075a11fc3e089a50d023cb46c38c9f1f960b3c6ae8d5b22123ddc8b288b100a21edc3158691017e204c6c68e9b079e0ecc6f48a8d1c960e047378a1f009619245df8bff11a629ac50080e105ca2cbc7c687ab0b0e13e46f58e2d0dda0eb43e089a510ca361c6e78dcb1ece36745af81a51c163fac705826f0dea3e342c38fcb059e373c6e58d5d1ab634842838a410e5224fc30d8651168a14dc0c8820901024134809871f02de1d841bd91810efe3e545f385a522963d9c7bb870323363d9434a8473160204bc3ee891d1326371c742514b832a2a727f5c8eb1efa27c439488710a0e3bac77a8ea31a2e065454e51099ce644ec8849165116201443db862b0d2202fc4098d8d1d360f3c1d98b2f1bd22a3472583811bd63e342c38f7d0e52141c1048e6f0c922efc5ff88d314d62804070826f0dea290449f86510a6e0644040871f06f63f2c1678f9517ce1aec82685a51ab635740b791811dd613e44f8887117aa3ddc5698a1f0f5638b437683ad0f821a046e78dcb1afa382c14089971a2e1f947f58ea30fba24ec762914b19da01f2884c8eb1a42141c5208729127e186c3288b450a6e06441048081209a404c38f816f0ec20dec8c0877f1f2a2f9c2d2917d0fba35e4884812f1d2144267bb8dd11b9600dc2398f5d1eca466c81c81a49d23091c77d891ca2fb253c5808036a277459445880510f6e18ac34880bf1026363474d83cf076637a45468e4b070239bc50f804b0c922efc5ff88d314d62804070826f0dea0b945978f8d0b0e37ac71686ed075a11fc3408f2d1b0e327c7e58dd11b9635746ad87c913aa16b428381a50e5240e477f861b1efa3d945a288eb14820824826901302de1d848c0877f1842253c1238d790fb939ce6e78dcb1afa3a4e7058280a3373ddc6e68dcb23361a1452f80db01761b3a8cdcdcd1b961a5423984f3160204bc14a87dd07ae247274dcd871a4a141c8b288b100a21edc3158691017e204c6948a4111d63a6c7be8b2f0e52161c7c64e9b9b1a362c6c489a907662ffc1e788d3192e08245358761140203848094e6d9eb61a6a81acf611ba2372c0c18f351385456e6bc8d8d1b1636247808f411d0e456c27e8c131452219462083ad176e268c37686a71df236cc6f48deb1c6238b28adcf4b1e02450c518915b10de2c1c2b78bb7128e1a9c72f8db315c21ada743c96f226b1c9c8ad4e538ada394c89a8e871519456e7a58f011e82456c5144feb9eee3bac1f48bf101b6012c77687c91ff53f8e6e38f711e821d6c064805f212e1d8a74ac77b085d45de6958d291a4a45da72ecf4d15b139567bb88cca12b35cc6ba870c9eff3d1c1714e5b9dd2051c67082a69fdf355c1a786b111623d1c10490b71fde2b6c216518b99c23ba44fc84a912a20a9c890d12109b140660919018a0573d7c51d902aa2df35ec7058dc70fca08341f09097a08208d27bdceeb1a5e20dc7768ea29d1723447868b7ca30f343c41b8a8b0cf9399e46b8c090dc2042c59d81230dea2b4c49f893b0ca2)) (q (ReplayFast.packedGroup 6 0x24ec7bb89f903c23fac4c04f7b9ef63b447338edf1dc2247406d90211dc2036c4ed8ee12276036a810cefb075626043cd8cef139e12d42b287dc9ef715ec7748c9f1132294c8c6891ca16f355c8bd8e7f0afe0822878cef106d2184a8c3cf2d1da2461c40280db1dca3b6c216822f1b7a0b9c87851879da23d4479690c715ce081a7f5c0db129239cc7f5913b230e3d941d589dd123a176c5298ead14420e328c3cf6b103a182c5c58f5d124a0afc3ee85990aca33b463d8af8a2771bd449f88d718121b840858a2b1da23b747338edf1daa3c046e082530cb2247411783ab1df6455c24484e69d233d9c0948ffb1dea0692884d165116201443db862b0d2202fc4098d8d1d360f3c1d98b2f1f1a161c881887117aa37a45468e4b070239bc3248bbf17fe234c5358a0101c209bc5698a1f0f56379474b887d1bd638b437683ad08523cb46c38d5d1ab6012c8848e911ece44ec8c390b71bd236345469165116201443db862b0d2202fc4098e9b079e0ecc5978f8d0b0e392c1c08e6f0c922efc5ff88d314d62804070826f22061bd47e58d5d1ab63dec8c0816f209a08227bdd1871bd63cb46f48d8d1c5a1bb41d68429151a37948b288b100a21edc3158691017e204c74d83cf07662cbc74b887d1f1a161c72587ab070239bc3248bbf17fe234c5358a0101c209bc5698a1f00964424748913b1b3a05045648bb711b213943e089a51b0e35746ad8bd5168a28cc4388f7b0a0e1ca47be88eb1a4e0e4c23d8903130208248108d5722f639fc2bf8f6701c209bc37a8fcb059e35746498bc514822f9c3bf904d21fa16944a7919b1b861f7287ecf671bca377c6e78dcd1b9611cc01b8f6515e63d7489886cf0e463db41ce8a9d0f32337479290fca16f24ec77490b722ca09bc569893b1bd22a346f28e9710fa37ac6ae8d5b1a4e0e4c520847b12062604677820920261d842bd8fd0a16f23ac7be87290a0e348c1c98a4108f6240c4c08d0f19de08247fd90131d8a1d841af807ca207440c27c4f7b9ea23d9c7968d211a4623ac1c98f7d08f61ca448189811a1e3dec06d8f25218e2b9c10351879bd63cb46f48d8d1c5a1bb41d68429151a37948b288b100a21edc3158691017e204c74d83cf07662cbc74b887d1f1a161c72587ab070239bc3248bbf17fe234c5358a0101c209bc5698a1f00964424748913b1b3a3d9c37a82e509f210d46c38d5722f639fc7e582cf1aba356c8c3916501c209bc56986f51aae45ec73f8fcb059e35746ad861b1efa2f545a288eb148224fc328853703220824040857f209a404c85b871f02de1d841bd91811f2a2f9c35d85a52322466a8c3c7290a0e34844758a4113e224fc5ea8b4510e2194429b8191041202042bf904d202642dc38f816f0ec20dec8c08c93192a3e545f386bb0b4a46448c390c71e423c8c216891d1542453a8c3ca411dd63d9c49d835f1f621f748c38ccf1ff63bd45af81a4a30f1bd449f88d718121b840858a2b00fa399c76f8ed5123a08bc17c91589f630d7c67684b514de32f44a3917d1f61464666d8dc11b8e371421687dd232224ea8cdc77f2336431c7918f25123a036c09780af08e5466e3bf916501c209bc569893b1dd20d7c2bd84b508e600dc44c8ced1eca2bcc7ae8e670fba1fe48a050c79ea21d7289dd13b218e1a2460c919aa18f141c3948f7d11d62c3c203919aa277392c1c0913aa33724ec06d8dc51e4a1d72748d165116201443db862b0d2202fc4098d8d1d360f3c1d98de9151a392c1c08e6f143e012c5978f8d0b0e379474b887d1bd63a4489d8e912212459445880510f6e18ac34880bf1026363474d83cf076637a45468e4b070239bc50f804b0c922efc5ff88d314d62804070826f15a62cbc7c687ab1bd638b437683ad08523cb48cd916504de2b4c7c685871e5a3df439485070d12306449d80db1b8a3c943ae519b91d62c3c20380db12763c946e2875ca27744ec6938625217d44ee4758f7d0e52141c6918465217d3a468b288b100a21edc3158691017e204c6c68e9b079e0ecc6f48a8d1c960e047378a1f009619245df8bff11a629ac50080e105ca2cbc7c685871bd638b437683ad08fe1f047488e732276466c13786f51f1a161c6c38fcb1aba356c690850714821ca430d8b4504124134809816f0ec246043bf917d0fba35e47d4519b91d63df48a587291a2e141a748d165116201443db862b0d2202fc4098d8d1d360f3c1d98de9151a392c1c08e6f143e012c3248bbf17fe234c5358a0101c20b945978f8d0b0e379474b887d1bd638b437683ad08fe1f043408dcf1b963a448b288b100a21edc3158691017e204c6c68e9b079e0ecc6f48a8d1c960e047378a1f009619245df8bff05ca2cbc7c687ab0b0e13e46f28ddf1d2e21f46f58e2d0dda0eb423f87c11e5a373c6e5913b0d6e39a472f8d7d1eba251c1408cdd1b4a36ac6d7919b0e52141c6908d23133e431c47583931fd633944f8847b01b628cc28c91870d823e2a748cea311d6348474885070d6e39a43948e5f1afa3d744a3828119ba466a7d4cdcf1b963ea2751cdeb1efa452c39485071a46343c85f5109a2ca22c402887b70c561a4405f88131b1a3a6c1e783b31bd22a3472583811cde287c0258649177e2ffc1728b2f1f1a161c6f28e9710fa37ac71686ed075a05fc23f87c11b9e372c7bb9109154e) (ReplayFast.packedGroup 6 0x48b67b88beaa4573dc443d52299ee2200a913cf71093148967bb828ca4473dac03f52219ed60fda90fcf5b06f948767ad8580a4373d6c4b852199eb629d290bcf410c9d48567a08b38a4273d043b152119e8228a2907cf6d0f31483664185e2a4173acc48c52099da203aa903cf5d0dcd48167b2870ea4073d9416c52019eca06f28ffcf4d02d147f665089d6a3f73d8c01551f99e9a2a528fbcf4d04e547d67a686b2a3e73dd430951f19ec217528f7cf2d048d47b67ba8928a3d73d844e151e99ec206828f3cf61079547967b5881ca3c73dac4f351e19e8e139a8efcf47017947767b5860aa3b73d8c09c51d99ec6093a8ebcf57094d47567ab8bf8a3a73d5c14a51d19eae01b28e7cf470f3547367ab86ce98bb31742b051cb9eea30328e4cf4d0595471e7a681aea38b3dd43b551c39eea044a8e0cf6b184146fe7a3838ca37b3dac12b51bb9ed61a528dccf6b08e546de7b0821ea36b3dd41fd51b39eea208a8d8ced3141546be7ad8514a35b3dc409851ab9ee219f28d4cf77093d469e7bb8aa6a34b3dac41f51a39ed600da8d0cf7112a1467e6808a24a30b3d0457c518f9942285a84ecd3112f9441e7ad8b1c9f173d6c47f514f9e06024a8c8cf571119466e7b8805ea1fb3cf431e513b9e820832810cd31182d46067749180a18f37248634e679ba63da447b4e5b9ea2396a747cf611d1d464e7a59192a1d73d5c87551319eae44c2899cf512265398e7a68e629cf33d2c73c50af9ec242ba81ccf612071455e7ba9156a0eb3d1c7454ffb9dd63fea8b1cf7522c5397e7b08a371d9a19727fccf711ff13ef66e48fbca2b336fc8ac50ed9e4643b284cd0e721313a8e74d84b2a297452c751892d155e196a751cea304362dec32d4ea38a8e04fc496514ba2963a8c2a38a6712593a8e10d80b90cb5452e49681870cb53fae6e48f23218d39ce7b883e0a2a332fc77191509f8f3d046e78dcb0f463f1a83ec1a515ee29aa897cd2f1b9e372c7e2912f20fa144a748c5a90e4146067a8807d05da1b7281acefd206939f673586bb1cfa0dec10450bf9e9a26227becdc70fca35ec742518d9e9a166a7e7cf011e960b347e7503d9c162a727cbcf97145d3a5e61c9187886623ca7c9ca6f19c24512809c9491cd1442616d836b1c9545ee2ed8a6b112a234a80acd891b163a148a0886518ab3be423189a29fcf1e1c1ae85631fce315462890149fcf3f9c8bd5129924226cc25c91289cb30724729c29d20af415c08384271ca60e0472c856d22121c2280dd01b14814136213852e9f2b204c7bdc0bf1d4b1a448b0c62b0f6e42c685884c922c145fe0d48e499c9245fc8bb8ea4a21345dc1e74e49a05a45fa858c0511162121c8584ff39fe622c43588d5d069d39fe1048d551cfd3fce1048d551fe542c68b2834e9caf213472b85869ab7356c8588e489ab7356c1a74f8f8412354c73fd17b0afe39fa724c2091aa63fca73ace751c91439e6918d2b21cd460e88191830d75440e8818f8f18be31447c6510398b23a6c5e24f8d98063a0a74dce9b1f1a045457884389f1b3e3451a89fd02293e360008b1108713a6e74d8f8d00021cec21c4f8d946a102c08a4e9b822a071421c4e6f9eea0ce2735cfcb059e35746ad87fb17ce2b747358bc49c9737a45468e4b070239bc3249165116201443db862b0d2202fc4098fcb059e37ac6c68e2d0dda0eb474d83cf07662cbc7c685870f562efc5ff88d305ca29ac50080e104de1bd488191091ef6290449f86510a6e0644040871f04120dec7ca8be7209a169413786f5148224fc32885370322020438f820906f6361c6ad8d5d20261d847c990b715fe10dc2148f2d230e36dc7bb8c93218e3c84791842d123a2a845d882a4a30f09bc37a8a41127e194429b8191010242dc57f89a508521a04796918717e237148638ed11e423c8c792891d01b610b479e8f2d193e37346e58d7d1292091c77f81a51de20da43098f6d11d22af44465187a16e3d442148f2d230e3c9440290c715ce081a8c3c42904de1bd449f86510a6e06440408aff11ae3024370810b1456461c6f48a8d1bca3a5c43e847f086a036c81e8681193e463281ec91d207a37ac6e88dcb1efa3bc41b486131046036468d90be9efb069409484a3207140f62168f011b7a3cf481e8dd11b963db487881a50252128c81c4f7ba212459445880510f6e18ac34880bf1026363474d83cf07662cbc7c68587220621c45198bd5056622a46f48a8d1c960e047378649177e2ffc4698a6b140203841378ad30dea050417280750f56379474b887d1bd638b437683ad042a12dc23f87c1086a1a0457a8d871aae45ec73f8fcb059e35746ad893b1dd23dec8b2826f15a624ec37a8f8d0b0e37a45468de51d2e21f46c38d5722f639fc7e582cf1aba356c7be87290a0e290449f86510a6e064410480810afe4134809871f02de1d841bd91811f2a2f9c2d28e911ce63ddc0168fea9ce725247c685871efa1ca42838dd11b9639cc68b914b0a3e069425190389d2337ac7be87290a0e348c1c9847b12063ba46e88dcb130209446878cef1d223a8c72f851f034a128c81c4e5f9302373c6e586b71cd2397c7ae89e9128e41d444782be9ef723ac6938393148211ec49f89030ca214dc0c88209010215fc82690130e3e05bc3b0837b230215ec7ca8be70b4a3dec520916515a6)))) (q (q (ReplayFast.packedGroup 6 0x418a9cbce1304ba46c29cace13008246c29c9ce190e9e03da9c8cc9f0d0247ba9c7cc9f12aa47ba9c6cc9f026647ba9c5cc9f0ad647ba745cf471172177c74550f19dce43c28a3c9b71b76451a7edcdbf1e963ca46bd8f011e821fe42e58a691fb60cea89bcf011e9617a489b50ad9a5e1e0c85653899b023d141cb512b9b0244aa9c3cd811e8a058a9c2ce151ee61c9286cce1521b14e0e7b785b89d1332fc7a58e889fa333bc7a88fd09ba73da46e980ec9eab3d5435753819ea6290a83dccfb20f5440667d9100a6ff346c7b98848a6fb33d47b38a0ea6f733d47b381f4a6f333d47b38b22a6ef346c7b98638a6eb3d3c0634c879e8a321c1a553739dd23d4444c53719dd23d4403e536f9dd23d4425a536d9dd23d44153536b9dd23d4436e53699e92229a9b3cf4914e537567a4814c9ebf3d7c6ea8662a6cb3d446e4864ca6c73d446e48b32a6c33d3c150501f9ede407a9afcf3f1ae618329aecf011e9628c2800cf4b20014d6e7808f4b16853fd67a58f011fe94d667a58f010675375e7a58f010cb13f366e38f411f993d666e78f591bae244a645cf5f19162f4a9abc07b0b862adc3fd923c9d53322c7544e7598062adc5b18e74a29f34040c78ad1229d4d5668085a90de6453a9a9cd0108660b048a753519a0225e4457914ea69f3404263914ea69b34040d3914ea2ff2904117917f0ef6219a80cca41203208ba74aca4122fe3a5281bc42d206e12e43074e77885a39dc08586e0a0e708248398760a23344641045129a25208229a5c20906f610529a4c2090afe18da871c39321c62602835d06b07254d1e1c9841907454136241804b12ae287a740c483079e3a04826501b8906012c740885aa047408c2415027a04e120a7bdc3cf0bb63dec5df8074a0ab0f3c02590550a5d41c61e7856d2099416e82d83ce9f2b3e541d983cea2c3069415f916115ee0502752cea505ca0692729c1a51ca641c272cce590f3a0afa87dc2bf21f645828b8c34f127645c480d504f869e413c0b253458ec2052c4235343807a1d829a0c50701b61ca44ba5091a122141a861c0db11d6430c4ba5139a272036a82bd0570daa176a99fc8950bb543fe54690ff04d5393e54689811c9e1b02833d06715194cf6546806101514cee572826aa18343041355339809615b442d50dd8096296c50f4e499c92437267fc8c1178633fa66cc8c10dde336299bc8c107814cd646089a6a6672304262533191821362997c8c100b94cb646089b4a6571b943ed8cfe9d9f1b942298ecea6531b9415753278dca2fba992c6e50ed14c8e37280dca6431b94048531f8dca0f5298ec6e501954c6e3728304a6331b9415e53178dca2922716c18f138238b298ac18f173e05826f6c18f0cd237b2867c18f219d36ce0c785891b654c4e0c787caa623063c624530f831e1d0a986c5a90f6a0582985c5a9046637b2984c5a902a636ca62ec5a916c2317277cc5a9121e3be2983c5a90e314c162d48a18a60716a41f253018b521f9a97fc5a911394bf62d48512a5f710cc1ca8160a5f310cc2258dec9e2f10cc04a8f16a5ef10cc3c28c5ca5eb10cc07f8ef8a5e710cc17052f1886624d2977c43306154bb6084819f19b1327608489df19394bae0848bc6a5d304243f152e782120a7a972c109128134b65c08a3d1a594b8e5c08acb19b13fee5c085d71ff54b865c085fca5bf2e0423452dd97020b4a96dcb81032d4b665c087dea5af2e041dd52d58cce0b1c78b52d38cce25dc6d952d18cce07ec77c52cf8cce2c52810c46300524082966c4630dda38b2965c4630b2e05828fec46307c647f2964c46312963172963c4630c2d4b162318244a587118c0f552c188c6046a95fc46316554af623185bea577118c28552b988c6301a84ec7b30716427295bc7b3135a33fa8c7c7b3084a463a95ac7b305be3272959c7b3007d4ac63d98b94a55f1ecc20b52ad8f662ac2955c7b3124d4aa63d985e6a54f1ecc34352a58f661e92951c6f1088634b2950c6f100363b3a94fc6f10e2e327294ec6f105763fea94dc6f118594a66378892ea52f1bc440052958de22d4a949c91d062a0e7a948c91d0a1e169273dc91d174e39ea7c1cbc50fba12440d94fe7978a1f747c18fe6a51f25e45648e2ca51b25e40098deca51725e45ac8f16a51325e43538db2a50f25e43e88ef8a50b25e42a6528392f207fa940c303213949fe626909ca4fb27147fd527b959a3fea93cc1a31ff549de4388ffaa4eb04746965273844e34b2938c6651a5949be2998cfea4db0f14767526b85723362934c4c119b1499e2e68cd8a4cb115c8c75263958a463a930caed1939497e0e18c9ca4bb17fc64e525b94c2408292cc19d1c59495e1e48e2ca4ab174c716525381be0582928ca451bd9493e2668f16a49b29fc6d9524b8eaa3be2924ca0d175d491e5f688c2a48b0924597524394020382920c14b082948fe287816e9cef302473b523b8bd648ea91ecadd2477135473a51419eae450291ccf570e7a3dd41d7865700da37ec5a050bd9e9642f2893cf71224d3ece6db8fb2a2a33d2c8a8517d9ed645f27f2cf6b1fc9428e7ab90a29f833d047e0500b9eae3404707900aa1e33dd487851499b76452291bcf4d1dbe096c32586faa2db3dc48b6510d9e8e4432885cf61221548d67b18a80a4673d8c2c552319ec20012917cf651219) (q (ReplayFast.packedGroup 6 0x37348ed54759bb2408aa39d3ed1932325c9ea8d872685439e8738e710e1151c68bb8708a8df33ac677936720bd51b6601807b1d464b42a35c7c90d1249daa34cf291bad519e3d192109cc718249b254559b16362477c53d5a5224f52a27cb031bad514e6f190c0a02f3b447918f1d26ce45fc6708d3b88ee4db29b3ce4921a5390e71b8e432441414e7238e3b24414cae6c992cc9cff3ae470c8433063e03da7c7d0b71f1e39fc9434cc7a386401c7394e559b0e4462970cdbb0eb6466a96fc75b24594a964fc825122e9480e8729231240614fc1f392ab19154dee63c8ced0aca22a47d3816718ca46145ea8a6f26de3b7476a8ee11d8a3ba469b937b10a608ec2288019254a4b7c9708e55198e4cac9d2845920a5395699b8fa713763ad462792670042481c72a818526ce0932901d0e5246214fc90153799df625246be8f7f28cb3a7c9c654638cea2af41a691d3207225fc84350b19b0e4462753cea72161512e6ad90b3230645c4a25943b1fe63fc47418f8d28c63f848125463a166518c9a494031f4e31e475a8ee9216636347a58db50e4e327c6c391190aca29bc0b3936f17aa06342e292d90c36395c94c879f1e7a266c6328c631cf63bec7938fef214a278ca3289e30aca3e9c0b38a6f26de0edc8b98f3d230a171494d9299031a4aac4d78ee921664de477d8f3d1daa40643f98f7ea6f34de44f18d231a7a34ec76793c7202e3d94a0050179f4e3fa4132929b2532405c7a28efb1efd405e95592a9231e398435a937d21d217446455379a6f64de407386b5231e405c68c8ef7256d405e76790e91a3e4f1c1148c8aa8cb452ca328d21202e1c24a0090b120e23d948858ea720b62fd499f945728a551963938db51e963fbc85289e31e4e4a648598d8d20d243dc38494650e4e36d47a58fef214a278c4378f271df64aa47d38d8d04ca513ca2a91df1e8a1fcc8c78e63203151967f4940128aa342c95b54639fc20e9473b54619b6a1c9c7938adb26ba517e8538f7ea89b513473c545da172419aa2dc15d21f5516677a9424a8af156c8dc514ba1624a647748d1919fa347c8a5908f2542419476a870920321fcc8ef8ea720b643d48118dd9267551568588f6521ca3a9c82d945128a7268499c54518efe46e2a27c9e31e4e3bec7968f011fe63af4769928b27261fcc7bf544da59210d2a25cf911fc240949a454499f4e4edc0528fe8a88f35f49d454459a22499aa21cd1721ed51066da943f9e523fd2a1ecdb91e523f3aa1dcc5318ae50e660193569f2b36347ca543795164e92a1acbd51a2e1f242f692771d8a4dc2a19cef72749408681084b723c550c60649214a85f119493b51058c364412a16ccfd28574cec81354299f02349c7c25427a1824ce2a12d231221614fc6455423a48250867f09024a83f00b4726541da48640caa0dcbd50c364bac7c09139005a3bb493e5419802a3a7c43292bb282f3bec6c394159efe4f8ca00541380b23e9aa08ced5279a11dc0c692a9238d3d7e70b8f5ea48f503c6958d291a4a491c83393471c3e3894848540fa7b234ac6948d25249242e470e8e232121503674a8f291e5640dca05cc97280d502667a8cf7237a21d48dd54079cf6361c839540599f633d468885f2a807325c6c39118a06709bc85986f520664f72a00cefb239d4ffe735928ca7fb41dc83593f3a7e63e229fdd3ed192e4d0c73d929120e639ac9fcd031209e4faa9c3cd871e5a3ca47808efb1efe473c6b58ba107864e1c4e4928aa7ef34a469293f5a27243449f9ce1b1f094fc62b989611c9a41da9f7ce4921a640c464b8f911ab3361c8394fe79fce35643ee87fb036535666aa8d591d054fb674a9128a7d71bd486953e99df636fc6be8e7922a621bc38193a8a7cf3c849ae53e59b0e4d0c9488efb1efe473c9f1cba1270d4f867908db505f20b9c9efd35d1f3245aa9eecc971cf94f6e64d8c991d463de61528f78a7b334a4692861b21014f5e9eb8c971b0e41ca9ebcc991f224f566c58d891fe23e329e9cc9719323f9c8398f90a7a336f46e1905f1f1e39fc7c18f8ca22b3d5c7b09114a23f3d5c555911e9f73327c7968fb8a47701ec2e18ab7178a1f7418a899510e648ea7d8cf511ed63ec2823cf711eae411a854cf4b1e0242a27d0cf511b923e827bccc0300f63de28a1cdbf1e96450a850ce0f1a02428285ecf71217943566e28f6b21a941be6808e0720dd3f7e7a08f4b1fbd48f603d85c3156e2f14248923ca79f01ec2e18ab70fba015491d51539b7e3c9c8a953cd9dd23d4423b86dca23b3dc46dd911ca19317a47ab90c8a33f3adc460800f233d4f2e66088c10ece2f329e4ceb70dca30ec8cf53c79d721b944438806a0c734bc0c78b9720c546c6709818f08f246c29e2ceb902122aa440353c3998204241088bcca7833ae45c086cb100d4efe6608b81167a2f329dece190cce2c8407b51ef993e199c1b191eea7773864231851d01ed4ee675c87b300ce201a9dbccc10f6614e45e653b59d6e1bc4430919ea7673ae437884a1100d4ec666086f112462f329d7cd2f12f2163483153ad9c2625e442591b0a75738644bc890701ed4ea664f897914b247ba9d3ceb7045a467a9d2ceb70432467a9d1ceb9051e201a9d0ccc1066a2f32905cc851662482a9cfcc730fea48329cecd2f070e418a9cdcd2f01a2418a9cccd2f0f5e) (ReplayFast.packedGroup 6 0x39ac85b8de927ba4d2c73e929119263254a6993dd1eca04dc05794d1192a324ca43947d22ca42dc6f58dd11b96536c85b902522ca37a4832884d1cae2f548a28de920ca395c5ea8199192a324c74e84af216e37346e88dcb2486465483e905b20722a1483694cb0b461fe48e68f6d22a2417c9b38f93296d532e2e59130a28b09bc37a913d1dbe3e4c8a2918126e252dc12d8f7712c21a24a4b8db91ffa393c9fa85cb1c163c7ca6554dba1b650b482d94972172465481c9243150a09bc83686f5227a434c76f94cd299e3db48a8905f14d21a3489c93f10c362f549b854d3a9125204832905b1cae46540cc924304de1bd489e90d31dbe172ca6c8e4f29aa03bc84194cf1eda1a3482f8ce722a153666f4948920ca395c5ea94871bca377c677918126e209448bc90c12099534674e84af22ca37ac6f48dd11b9e372ca6890db20ca535c72694d9299e0ebc7df8fa3207241f4921826f227a33bc72785cb29a553469ee9165216e37346e88dcb20b6525c8ca903924862a14137906d0dea44f48698ce720be172ca6854d9a16e37a4534846d28de393aa6bcde51bbe5282a6acdcf1b96534e7058996a9a31fe48e954cf9b9a372c8eb85a3239953360cc900f298226bc9b854cb9e6a11b46634fb1992a31ec6768ee91f6232546498c7b19da3ba465c8cbb04e24dbc152818d076e4b6475a93b719b21e7ca644fb1a30a205444b8c0125ce4b6406193711f623b045b49448a9932da48d154c399da363481894c311522d148c28c692992531e86986f504de490c8ca905b1d1b33dc67a91a2a99340c44b085730d12101c9fa8f2b29923cf474a8d8d290e51f46f58dcb2486465482d8f871d1a41dc1d2903714d20654a6391d4a99309bc37a90d2a98f3704a62d08d26b1530ea43947d281e4042953cdeb290e51f485c8ced27ba39f46498c95297e059c53794c126de06341db85c5135e4a9c8b99327291e335c6628c79054a31b43618c6b049a463c6a68275070a43dc94e8ef51dda4812a60c61b0d12101c84050bd9bd637a4832906b1cae2f544548ced216e461465c85991e7a4dac9b790fb1da23b7495290bc9d2737ac6f4906520d6395c5198bd522ee33b474a8e6b1f22373c6e58fa7297e41cc81890d30dea09bc921919520b652cc9b8936f202e3b5476e814703ba45fc81b8f8505f236d47388f3d26ba45b44378e4f1f7e3a4aa5fcbd5115233b46ae8d5719263254a478a6f02ce31e49b7923d131631ac93154bd9bd2419472b8bd5115233b485b91851972166479e936b1fa243ec7688edd217b393c82f8e0b217952ee9d794b98cae470aa58d4b321b637946ef857b197a468c3e494b0a96f52cc86d8b4517aa3e9c6f28ddf26de15ec65e91a30f9245e48609022a967436c6f28ddf296552d68088bd519c236346f28ddf14de434c9b786f504de490c8ca905b21b65204a59c689080e52c68bc90c1204540466c68de91cae419486990db0dea416c808826ea7db521ca3e8e6b192e4fb49f793fb281e4d0c454923f1f9633b4a578c7910fe3a32a57d185133631a47465003a95a400c869923f20624d2aa56cd871cd63e4483990d32061400e6768deb290e51f485c8e6b21a640c49a592911dbe52ac4548815112e395c96c918126e2431487b825120ee52a48019146a95732546498d5d1aae524c7d38c7b230a266c634923ca953373c6e58e0b136e265a7e5cd5d1f96355c9e7cf8318a6315c62c93cea93b2af4a4e54a5a2ca1bd4a52913ca94f4d2c8699030a94b39ac6ae8de91f9641948698e57206222a45ea934b1cfa48fc9488c931f263e0c7d38ced18f6451465c9184a94733f4860904ca94333f4a4fd0c1204552066f29426a91b37ac6f4906520d639ac948934b2062434c37a826f248646547e58e952252309c9498d5d1b0e4d0c6498f831cae2d146c68e9d095e3d9408b8b0914be4cfc72691af293a02cc436948d1e62392c7c48a790f22476c8ab8f6908da468c2328e4ea91b3c946f490651cae2d14a468a791c963e14388877f2386468c23686251c9d46be9218c95192637a48328e57125635746ab949518f631e47d3923d02ce18440ca90d71c9e31bc1ab888f235d52768368f3d226152566f490651cae22a4308819521ae5254727549b9b1a3a7425790491b0e39ac86d9489285a526c6f5948728fa42e46c68e9d095e41246c38f6522ca37446e59039293a40cc9fd9243182a02bc8ca93f729024cfaa4ecf651b96374481c8a851b1a39ac82d9195248609bc37a90d320624d2c73e923f252230540578f7b29023f2c6498d5d1f0641b497e8deb290e51f485c8dcf1b96393489c861b1152524c7d38c7b293a2b8479e9130a93b265c308819521f6525483b549ba92e04dc9fd929120b64d2c8ca90312933490c8b390d2a92f3a7425791651d4a41f4a0ed41d20b5520679a9480a92b16646789184a92732546498d5d1aae523c63c949190fe48f2a47cce302ce4612a16d4871bca377ca16548188fe41840ac93112156163c7968d5d1e4a52341bf8a791c961c449ce8daf2901523679291db1cde38e4a45c7111c955226a438de526764372a43d16523323e548ca941ca90b37446e594839e7247c2a40d2d527773ae49dd547fa7523104908547da48a37946f490fea8f70be46eb54799c1e023c9aa5477a2fe40c49eb51db9ba2))) (q (q (ReplayFast.packedGroup 6 0x4a447e58efb18f6565c4db9586ab2f393c0e98d7d12922684a4a8fb8ab2b4d8c1ad95938c12392aac8c4df0bf2392aac5d58b206239ac7c88d8720e64d2c91f8de920ca395c51990b725223bec6be894923de4ea418c886f2952393c67881d31a2246ac79e95071eda417c7938db526b1563e5748b6f1c954de68188e6b1f22361c8398c9519264d2c91f8fcb292240c49a5923f26f23f2aa68d4d123b9563679090c6ab1740c47358f911b0e41cc649934b247e3254a485589929235f470594a9063223ec8f790411e2a451c8318e4aab0b4f849f153799cd640c49a592911df63e446c39073247e42dc6ab8f3d2a0e417c6be89491b6a3c9c9c6937925de3a7c7e194012b0a39e2ac3ce6b26964a4477d8d7d129247bc18c94d4ab0b0be49f15583a1a61bd41379243232a416c7108e27299556067ae88212382251486b557f81f2343c93b557d9c363e22abdcde912c24ff4727942caaf318942329174aa173b7ca8555779b1a5072abad46b22e955ce3128465299555c605881bf07d2538aab7cc95192653aaa62c53b1b863c84a62556d992a324c0bc80f505494ff6a43947d1bd6101c4b0868927f953163fc94c4a9cf539ca93556b9cd637a483295051cae46545ea924304de1bd486994ad20623e4cab4d34b252150763eb84af22ca43ec86b941caacf21946208fb51f7e48744cb8a1d2acb38447254ecd9cd64d2c9488edf1cfa4f74ab1955d26e24dcc8e08ccf0af632d40a1879f12d243dc98d87c91d9a3feaab1c18d25b21e7c8e091a50efe1f2487b54ff9b9a373c06494feaac333bc727555f93aa37a48328e57168a46e45ea8deb20d6514465e8f8526e619fc7388ec528d55576735934b1cfa4a4465e8edf26e53ede7db921caab7338476f9370a07b35ec6e78dcb0fca40f2aacc357111e47048b6862522e9555e064921aaa5747048d2877f2a555556aa18e6b269639f49488c93192a5242aa9d5431cd64d2c73e929119263254a4855519c164b7aaa7cfa72a86521ca3e8deb1b9a37a46e78dcb206239f4aa49195248609bc37a92b91cae4194a16948921725304a6e92d90f3e47047b4877f06ae431487d8a1d0c22433690f90cd1cd14ae67d38a6f1f96059c64a8c9319c642dc8128dcf1b96355c45489bb17aa523c9b58f3d2a0e331463c8ed520be0a947fe8db518da0be41268e791ede21bc21a8fbf257240bc73482810c223694708935f1c96205c386554d8b5a4392aa0cd8d2a81552e67b8cf5237954066f5948728fa42e463d8e7d2a0253047d8948f22465372a80cc9519da3ba463d88a9168a4614a478cbb2a023ec48de8eb5080e1a245b492752786499aaa4d3dd1b1a416aaa3d1651cd644f49f7826f248646546c6905aaa8b5414a9290d2aa87540c91f934b1b1a361c81893432a83325ca93553f832a531634690eba98a43aaa9ecde919e20654727553b9b76459485b913d26ce09bc921950d21ae382c47d875b2082466c346950720bd3a5e74b91f49d9b3b348df5533a32a37a486d90651cae2d146f594d720d640b474e9532a9f337a486d90651cae28cca6b8deb29f154e67088f88a9f33db43468a6929f154de735934b1cfa524c94854f99c9a53e47275535a30a31d4a485533aa661dfc2ad8f85267e39c440487c91c9a30648d255339bd2436c8328e57168a40b474e84af1bd6535c83591bd23821f242d68e7120fa3e143668b0f1c9952466ae8d57292154c6129947aaa5f4d9c818552d894617ec2d9907d267e39347568a211dce46faa5ad481296637a486d90651cae2d146f594d720d645dca8191a52382496c7e5923f26964d0c81894b50efe3e9ca95cf850f9239c292dcf69296637a486d90651cae28cc5ea94d71d2a37ac83595031cd633b4a90937126de393476a8edd1dbe3d3c6a88cbd1f0a4d0c73e8e71252240c481b943522fe3e9c17c815103ba36d48b68e4f1e7a256c1948e79214a496aa94d1951bd2436c8328e5717aa0acc8168e9d095e37aca6b906b2a06309c2d985fb0946393499f907d1dc254846768fcb247e4a4c9a18a211d5a46faa90cee123024dc47c2802d1ce154469a595112a41549e82d90d32a4b465437a9523a48609baa90d23f1f95547e820922caa3b1f047da921aa9a33efc44d551b83ce490c13786f52a36395c5ea90d320625342a8dcf5d1eca521ca3e8e6b1ba2372c9a594d125222f5409b80af0c36525c89c9039150a4bf48369513299e1c8c2369076a9a33d447b28e6b26964a4476f8137015e53449b85499a85a535ca8291952931546684191ccaa2f0944a6555159b6623eaa89cdcf1b9639a2a88ce7d192a324c9a58e6b2a124a42a87ca991c9554366e78dcb1cd1542e9529370aa13266c43f82a4aa0f32546498d5d1aae0a1c1d2923caa0b45dc816905aa97f33b4a5f94b6aa073a54894549193365242a80cc751aba355c6498271247953fe3ad921ca9fb46aca7dc62508ca29949fa54f994ca46aaa7bcdcd1b9653148eb54f5a90e51f46f48e57281e419486990db0dea09bc921919520b638847139104a9e7147ca78cef524ed53be2c791eaa9db345c93b54eb95422ec415254e9a6e2339c869905ea9cf389c71094e5a0d65386a708f88a9c7434489c94e19a423e12a6fccdf22a153766708a6f26dd532e7c28f80a28b25847e894db997a468aa69cf6522ca) (ReplayFast.packedGroup 6 0x309c91f90092686275434f945121ae02bc3ad9293245a446c7f55009a6f237aca6b8de921b641948358e5726d239c47c28b0f168a40b474e84af2a06309c6e88dcb247e4d0c3bf952b234602bc52f8f67252641f47f5900920714da63e48d1718324e22ae3cdd11b963bfc79a91eaa3ff4de46f490db20ca395c454934b247e3f2c73e8c7b1602523a9bccc9f26f15756aea906aa7133bb493b550b9dda542a980d0312ad1414e6dc87a30b4248548f18fab0b8d53466e78dcb29a239a2a96cce12a4157561b582db29c15746ae8906aab934d2c83e90312486459c86955bfa3ba418c55c55d3957238247989062a6f34de4a4095d326f25204adf959122ca436ca6b8deb1bd241948358e5717aa4424726958f1c9e568c89e826f248625241de902d1d3a12bc6e78dcb1b72572418c8fc51c963e24aea95c5094641f2aead0db205a3a742578de920ca395ca6b8e711c7257147f2907cab7f4de46bc8d872902436c8168e9d095e37a48328e5729ae37ac6f28dcf1b96355cadf90d30dea09bc92195d52b125202aeace4f077a2524aea952d26ce370c7d095b124420c6400385711f8a265c7258f891b4a414c7218e3f26c6003442f8c3922ba4c0498193a925de461c7428f0d1e2a3c1477f8efb271241f48ff90852b8a231472695c726d15756a408949077a344486d94d721a61bd413792431af240b474e84af1bd637a4832906b1cae373c6e58fb923ba3c5477f86df225e41f497e8f89132e3bd428f8dab24ee567c9529366aba736e46bc8dcf1b960ef480983191f563cf474255d195d22dbca7055cf9d423a12ae6c9492026572ead88318ab9335e47d58f3d1d09571e2a191c4aa5b436c6f490651cae2f546f594d720d633bca9085b31c9955b6545949eab8b3bc4688851f2a1720dc93b55c3a09639baadfd3791af2361ca408de921b6419472b8bd51bd6535c8358e6b1f22459485b8dcf1b9640c49a590732b7e393cae192912a160ef44a48db92b8a4de46dc948112920ef47359031269656fcae1929121b637a47278d871f2241cc8168e9d095e419472b82b329ae37ac92191952ada54b46c38e6b1f2240c48398c95192635e46f490db20ca395c0cc90b71aae567c8ee90150dbe1fe4836905f28de4544a6755c584de44f4ad88fa106323f14ab78e4b20be414c9b1800d22ba1fe474251519eda4542a6fcde921b6419472b81991bca377cace94deab87436c6f48e4f1a2235e4a4090651cae28cca6b90b71bd6373c6e58efb077a25247dc93a923de0eac620885f063239347e289971f1236ac41b8eed1d0a3fac93b89cf0486417ca3780d9235557061eb9014ab6b4a94a6e55bfab12520285dce7f1e2d567e7d091dcab4f3bfc0948fb8ab5724946e39597934254a61eb9140a9ff371ca7f80c903a23eac90a5379a9024de4a9494812b2e4de46f490db20ca395c5ea8deb29ae41acad5958f2b22393ca859366ab57436ca6b93791bd2419472b8a3317aa22a474a8deb20d656ac63d95891c9e344467881d32a1646149b38c7518d23cf44cd8905054a324cad38e7cab2f52049bc8de921b6419472b8bd51bd6535c83595972212563c7268e4f2b22568c9b355979bd6535c6f490db20ca40b474e84af29024de486986f504de490cacb959f1cae28cc6e68de51b96377cac48e4f1a2242ec6888d7d1bd6535c6f490db20ca40b474e84af21a61bd413792432b3e361c72b8bd520d6540c613923f25264d0c77d93a9271647bc42f92fd0b1e56fc6e78dcb1fd636ac55e8996ab7f4d9c677952126e24dbc7268ec50af640d47c2949520f942ee7e58cf103a646ac79e8f6d2182408c5458e4d0b662af485d91d6aa53436c7d38de920ca395c5ea8dcf1b9635f44a49529157a39a418c90df23de3c34adf8f772b2256d2adfcde921b6419472b8bd51bd6535c83595891c9e542cad79366aa5356b46c38fa71bd2436c8328e5717aa540c7359291268654a47bb959129ba4d9aa94d5ad1b0e434c37a826f129235f49218dcf1b962af4a4e8e691eca0c64a9490df23de4d9c78695ae9a83350483555bd8abe495aaddca6929ed56e61d58e4cab6f11b47399045239956d6aad9366ab672af480955b1a1be47bc78690c6ab5f36dc86355ad929235f46e78dcb1df64e2c97e8abd2025350626f85f929c1569e81b8f211b7a431c00690a526b23db4534901d235639346a095a6aa13324c64a9508ab57361c86d94d721a61bd41379243232a40b474e84af1bd2419472b82b32a0637ac7e5923f2686252455e952d293b527436f91dcaa1733bca85552d9eca54b2ad4c7352b4f20dc8ba55a5a0da474aad1ccef2a4142ee85d91dca92b39c428f9276ab3f395c7b3835b02523e2483e8d1729e1565e6c390db29ae52049bc90d30dea09bc921902d1d3a12bc6f490651cae22a474a8deb20d6540c6138e6b1b9e372c7bb95972b3e31ecac48e4f19e2074c952918526ce35f44a495a125264a449a195070b3240dc6db90d71e42431c7d09495001a488497e8a992aca265aacfcf7721b6535c6f490651bd641aca818c271f964a4cacf8efb2b35567e72792a52b3e4d9aad0cf3d1df63c8c9d481c713425002acfcf231b6e3fac61c8e9f13423cf4a00559d8b2a527aacdcd7d129252a4accd2fd2715565e6c39243205a3a742578de91cd63e449a59073247e)) (q (ReplayFast.packedGroup 6 0x4bf4a865593953a0c6486f95b126c6134cac9561b9b6e373c6e58e0b153a0c6447d90df20824d8c4ac922cac334214a678db72c1a4de486d94d71e4a431c00692fd2b933d746e78dcb1cd23d9c8168e9d095e37a48328e571bd635f4b0984d316be2a747278f8919ba2094a178fcb1dea572491f54cfac1a3d74842937921b640b474e84af1bd2419472b8bd51bd6535c83591651b9e372ca678e4d2a5a44f49b3826f2062490c9a5923f1f9620945c68e4f21ae36ec705875b245a1afc7df8d7d1539533eb068f5d210a4de486d8de920ca395c5ea8deb29ae41aca818d872c26547672788251f9648fc9a59343206256d49b356139afa373c6e58dbb1c162a7447d9041245a0ca47258f3109a6418aadbcdcd1b9636ec70595b6ac234574908560da1b637a4b068e4f19ca535c9bc8deb20ca41acabc8e57146637946ef9611210a436c6f4960d1c9e584cb0a8db929ae4de46f5906520d655e472b8b451b9e372c79290c7001a437c97e906d2a3a339486d94d71bd637a4832906b2af2395c5198f6523b639c468791ab1eda533aa8ed1a51ece172c7345611ac223932aaccd791cd63d940578a5f29f241f4921826f0b961bd48a090d307ae4c02b0acd791b7258549bc90db205a3a7425794d71bd241947358deb2c0a4d9c137903124864d2c73e95591eca53b472680af25220f5cb0b555999ca436ca6b93791bd637a4832906b2af2395c5198b45205a3a742578dcd1b9e372c8d291c12ab23d9c7b490d710420324a8e56178b964502a8ed51d1cd153b69218d791eca571c83e85cb29d94e269218e571bd637447b28a5f20fa40fc7b387831f12343c9c451db800e37a486d90651cae28cc6f594d720d640b47c2925709523cc47fc8f6d2385585667293791bd2436c8328e57146637aca6b906b2bb2051c0ee8f8522da39c2b09d0db1bd258347278ce529ae4de46f5906520d655e472b8a331bca377cb09908521b637a4b068e4f1afa3a4c8d78db719ca535c9bc8deb20ca41acabc8e5714662d148168e9d095e373c6e58f25218e003442f8c3925fa3a7c83c96151e4a37a486d90651cae22a47b2948d248609bc37a90d320624d2c91f8fcb23b654dab0ad1a51ece0a0473493a919ba384477f91ad1f12223c4cf861122c1584e7269611a182408c6868a8b2355583e74f9400a9f335f46e88dcb16be56c42c79038a3b73bec79e91cea91b35f47b295c726f237a486d90651cae2d148168e9d095e535c8ca907d022e2c2409b948d23464cfc77d8f692752476c2698a791c9546be672937921b640b474e84af1bd2419472b88a9216e58149b3826f20624d2c73e923f1f9654dca478f3d2a0e335c8d7905f1b6a3c9ca7c90eaac1b4214a8f960ca19730645879174aa3f36ec70587e5207a3f0447d83672a3d577e70581952bbd583684296091b7637a486d906529ae37ac6e78dcb1c1635f4b0690851b7658246be8e0b1b9e372c79290c7001a4bf40ca8a9cac1b3934b068f672b620c64140560d9b764de46f490db20ca395c5a2902d1d3a12bc6f594d720d639acb058f65015e297cb068dd11b9e490c83e819516be432ab06c26f0dea434c818934b25223bec7918feb18723cf474f91ceac17350c8d28f85183239c2b04cdbb21b637a48328e57115239ac7c890b71b0e35f4749936720624d2c839923f1f9654dc79e950720be581e793953e9d27361c9bc8f6b1bd2436c8328e57168a2f54a6b902d2a0639aca5994dd296a556c9a1923f25223f2c749925b1ece468ab02d3791bd2436c8328e5717aa459437a913d21a652cca6e9603a06239f28b4cf3922d21e0c97e9398ac033824affcf31275d57069bc8b0f1af2361c6f490db20ca395c5a28e6b1f22355c921826f0dea434c818934b20e651447b280af2b8157d67b395f52b624e6c42f8f0f218d579e9bc8deb29ae37a486d906520d6395c9b48e711f0a2c3c6c38b45205a3a7425795031cd6350c8d180af14be1dfc73e934320624a448698efb1fd61bd442f826f1f46490caf3907ca29b1f947d4914d2bb557d67b387c927523e2478a8e09275d57a67b385ad27523bfc83e55fda1b640b474e84af26f2490cafd8de920ca395c5a28deb29ae41acafe87e5248646546bc8dc726f2436c8168e9d095e37a48328e57168a37aca6b906b2bd2571c83e94ed237a3da42ad8357267e435caf995f4abfb39349b48e711f0a2c3c3bf91a2abf735e47b385ad1f5257e683e95f786323bfc8f755f59a863e12af9ca7923b6245c0598e912311571e77f8b5f2bd6571aaf8d4ff21ad57bea958f65015e1e3c94883d70a764052af6d063271d57ae8f7858eabd3490c9bc8f652a6553b66bc8e6b1aae1a1409b95c1ab824a42af2d3791bd6535c6f490db20ca41ac72b8ce129665764af281471d8a3e1473887c929d9579e9bc90db1bd2419472b8deb29ae37446e590351c9a4da47c48f39155647aaaf2d3791bd2436c8328e5717aa3384a599370abc737a486d90651cae28cc6f594d720d637946ef87232af2339468891ad235612a48608f85204639c468395e18f9249daaefcdc51e4a431c006900508da39caaeecfaf271d576e2698e4aabb34de46f490db20ca395c5ea94b326dd575e9a1923ea0134de46f594d71bd2436c832906b1cae4da47388f85161e3e247048dbb168a40b474e84af2a06) (ReplayFast.packedGroup 6 0x3c9472693691f12134caf65533aabe361c86d8de92c1a3e9c9bc960b0e46393c4ea8b011eba419472b8b4529ae37ac83595031f9648fc9a593432062434ca9986f51c9a09bc9b490cb248639c48048f851eca5142aafd60d1afa436c6f48fa726f2582c3918e4f0d3e2c047ae902d1d3a12bcaaf923f1f96548cb06960b1eba3e9c9bc869f21b637a43918e4f1afa2c04aaf923f1f9645946e384f313aa40b474e84af1bd6535c832906b1cae53fc86b95f126f252cc86d8de92c1a3e9cb0587231c9e27547ae90651cae2d145ea95b71eca1f3caae55f19c9a4da4ae09174aa4740c486994ff0dea435ca91555daaba46e28b2d0db205a3a742579165227a09bcaf89242aabf58346be8d8721b637a47d393792c161c8c7278e0b1eba40b474e84af29ae419472b95031bd64d2c9a1903121a64d9c37a94b32abe09bc7b292432b6e39349b48a5f1f1245a483e560bac1a582c6bd8fa726f237a486d90651cae2d148168e9d095e37aca6b906b1b9e372ca588dc3296e40c486986f504de490cafd8e4f2af2556486d94d726f237ac6f4906520d657ec7279579296e40c486986f504de490cb06960b2962370c6c38d7b1f4e395c5a2902d1d3a12bca818dcd1b9e3c94863800d10be3a44af491a5234653b47b493432bfa2084aab55fda1ae57a4afe55599c9a4da4aac95e71ce23e247b38f851c2256c4ac08319132d57ee86d94d7296e40c486986f504de490cb06960b2962370c7d39379205a3a742578de920ca37ac3f295fb2aea382c79290c7223a217c72584d32c0155d6af38e4ca96f582cb0694b11b86361c6bd8fa726f237a486d90651cae2d148168e9d095e37aca6b906b1cd63e446e78dcb20e652dcb05960d2962370c7d393791bd2436c8328e57168a40b474e84af1bd6535c83590cb2ab254aaa5bce4d1e4a431c006915d25fa453472795791a2254ac7b295c70b96485406494b71ece1f24a9c54b7aaf22d148d1877f06ae3e148b094b71ce154e6a9c8996a96f3bd4a1755fd86ae468a8a6c00d25fa370c6bd914ca9633e9c9bc8de921b6419472b8b4517aa40b474e84af1bd6535c83594b11c9a4da48658e711f0a57f481890d326ce1bd4ad18ee104de393c9b992431aa257ec8d155fd9bd2436c8328deb29ae395c9bc8fa7296239349b48f8909a641ac8658d871af63dac5a2902d1d3a12bc7358f9122ca41ccafe952b1c9e534caec8efb227a47bc137858f271152c66c38d7b1f4e4de46f490db20ca395c5a2902d1d3a12bca8194b12062434c9b38db90dea52ccaec826f1c9e490c3f294ff2bf6435c8d191a506ae4d0ca7654b19b0e3e9c9bc8de921b6419472b8b45205a3a742578deb29ae41ac7358f9122ca4d2c83995fd1c9e55e4aec952b227a09bc6dc94ecabfb361c7358f9120e64d2c6bd8fa726f237a486d90651cae2d145ea90b7204a45943f295fd04de1bd489e90d3296652c4a5b937319ce3b5476f905f1ffa4a448a9c2f922a5582eb068fa721b637a4b058e4f1a22535c9bc8deb20ca41acabc8e57146637946ef9575299e55d4b068d7d21b6535c9bc8deb1bd24194835960b1c9e55e47d38e57168a40b474e84af1e4a3f4c81890d31b6e1bd4863826f10be30e492195e920f252348d24fd39b0e3e9c68890db29ae4de46f58de920ca41acabc8e5714662d144548e6b1f2237346e5934b20e648fca958fcb1eca33c4a5591ab1e7a4a447b694011fa6475aa67ce4d2182408c5458eef286e46ac4a98cdb2bcd55d66c3960d1f4e436c6f4960b1c9e5764a6b93791bd641948359579205a3a742578e57168a39ac7c894bf26ce09bc8189243269641ccafa952b1c9a02bc52f9369252241f48568f88abb3344486d94d726f237ac6f4906520d655e472b8a3317aa33bcaec9371235a3b146a79574abeb35f46c390db29ae4de46f58de920ca41acabc8fa71cae2d14454902d1d3a12bc7358f91269641cc91f952b1f963d9463d8cf12b8e461483e8cbb0b5a468ab05d60b1b7658347058fa726f237a486d90651cae535c6f58d7d2a6639349b495e72bea3e22a99cd7d1b76382c79290c7001a4bf40ca911d2bb65352b05d60d032a382c7d393791bd2436c8328e57168a40b474e84af1bd6535c8358d7d297e09bc921960b1b0e06549bc8f6b2a6640c49b394b51eca56daa99d4bf04de490c6c3960d032a3e9c9bc8e6b1f2241ccadb8f652a65582e72693691f1245a483e8a5f0b5a582aa5fcd8726f23dac6f490db20ca395c7358f9122ca1bd489e90d3296a40c49a59073247e52fc7e5560da6f237a486d90651cae10dc8168e9d095e37aca6b906b216e40947358de51bbe4214b068f5d299e36e4a6f8e4d2196547ca868e4f0f52435c921826f0dea581486990312ab24d2c860902315163bbc8f98ee71dca3b6c948905f1ffa0f5c9f054dfa10a533c6dc960d1eba4de486d902d1d3a12bc7358f91216e37a46bd951f1c9e1ea4a8690d7248609bc37a960521a63c9481890c71b0e4d2c006907322ba324c64a8e8507ae1fe494894df20bd54366bd8db921b640b46f58dcd1bd2373c0648fc1242a38444328fab24ae58667da8a1d2439533eb06908526f237a486d90651bd6535ca6796191c9a564e6db8f5d1bd241946e78dcb1afa586c72795931b6e395c6f58cdd1c22392c7c486091dda4d8ca17800d1ece))))) (q (q (q (ReplayFast.packedGroup 6 0x35f46c691ff29a604dc5af9496aa5b3beca5684d31c961f946e38e0b065248b41d08fab07ae3df2a56cd7d2b323ea29f6d1ff2a86361c6c695470fae12bc8248fcb16024fb45808c7b1bd6521ca3e90b923fe550c6c38e6b1f223d1ca568ced23fe550c4548bd5168a4614a9693dd28123d94a61552da3fe363482d9195248609bc37a952d21a640c2a56d40f2022530481890732a024a9c7d853eda7da416c8ca924304de1bd4a56954120625442a96cf3d19da47fcaa18d871cd63e4485b907321a632e4a83936b20be36ec768953eaa3b521ca3e953b2b1241da801d3ed20b65494801556786ae53fca0e50639cd63e449a590731f264a428a9ced51dba3ff48a9905eaa7747fcaa18d8d2a8e37346e78dcb2a763d746be90632c0e2c0434f8fcb283a03246dc95672429418e6be8f5d1b1a47fc6f58f8720b64654921826f0dea361c7358f9129ce40c48398e571b9e372ca0f90632a3a5222a9dcdeb1f0e47fca7390311cae551c6e78dcb2a764ff46bc93f30b96581ca968efb206a47bc726831926d254e2a9dcd8d23fe37ac7c3905b232a490c13786f51b0e39ac7c894e7206241cc72b8dcf1b9657bc6bc906329120ef4a8e541f9866090c6c38e6b1f2237ac7c391ff29ce40c48398e5717aa41acaa190b71f96544417b8ced2a0e417c793921f26e246047c28e1b1b6a3e24a9d941ea43f3d1c6be8d8d23fe37ac7c3905b1cae0cf47628ec31dc2480c72694971d4e571aa9dcf3d2b771f3cadd552d9af23dac6c691ff2a8e534c76656079cae36346f584d316be3e24a4b8d172c0d40d677d8e571bd647fc6c68dcf1b9647bc18c858f132e40d466e8e11292e3e24b03cef528d54fce83584070d124fca9fecd871cd63e446f58f8723fe539c81890731cae22a4aa190b71f96544463d948f1e7a541c7d8905f27fa3704b03551d929236e4b048e4d2a3a3b846bc8bd5216e409401694e926e6096c7fe8f1b05f23cf48a1551d9f123f1489783191e2a47bab04c949077a35e42d991dd0dbe457479e8e84a2c33bec1d58fb8ab73361c7358f911bd63e1c8ff94e7206241cc9a58e5717aa3e4c6708a6f25224dac77d8ee12b723ee2831cd791bd2393c6e387e51c16418c1d08fab1e7a3df2831d22d0652392c2698fa9063223ec8f78f1520c557de6738edd230157be6c38e6b1f2237ac7c391ff29ce40c48398d8d20b6550c7e5951118f63bec85e9489157a26849bcc9491afa3ee2b06ceed2afd570683581bf016253828ffd1ff2b8236dc7d38de921b641946f594d72c1a58547268dc91eee4de48168e9d095e395c6e78dcb2962393cab68f5d104a1ea4af2923f1f9635e4a8695ef1b9e372c6878eed285e3d9c4cf8e692bee4582af7cf891c6638c47348fc10632100c8f78f1325a5433678693a8abcb37a4a588e4f1b0e36dc7d390651bd658547268f77205a3a74257906b1cae540c6e78dcb26964d0c81890d30dea09bc92190d71afa57946e68dcf1b9634bc6878eed1c9650bc71b8e391ece4332af2ce711f123e1471984a90efe2e14734927f06322eac86f91ef22fe3c34af1c2e722d555b66f28ddf2ada34348609022aadb33946f490db20ca395c5198de51bbe55b48d555c19bd2436c8328deb29ae58348ff96151c9a3ddc9bc8e5714662d14835948728fa42e46f28ddf2b82395c0df96052ae157067278d110e464da47388f852182408c5458eef286e3fe44a98d4d2345585683587910e225382b02d3691f11522e3c8948aa96306fc0588e4aa3ff4de486d902d1d3a12bc6f491ff29623e9cb02826f24865854a5891ff207a0c647d58f3d1ef9585672796151eba1ea4a8690d6a96347fc6bc960d26f2436c8168e9d095e37aca6b8de920ca41ac72b94b11eba1c8c4ea84f30d3e393ca5f8dc71c9a4da47388f852b8253fc86b54b1a3fe35e46c3960d1eee4de486d8de920ca395c5a28deb29ae41ac7358f911aae52c4af195e51c9e4d9ca5f8dc7206239349a595ef20e547fe6c393791bd2436c8328e5717aa37aca6b906b2a0647fc7d396092a3a58247ae90db205a3a7425791ff1f4e58141378d7d2486361cb0693791bd2419472b8bd51bd6535c8358e6b1f2237346e78dcb1c1652fc54e8e4d0f8254b47da936720624d2c839923f1f962e34a9d90d709a61d6c7258e39243d582686d91ff1f4e35f46f496091d2646bc72751ff9b0e58347bb93791bd2436c8328e5717aa37aca6b906b2a0647fc81893672bb22c043918fcb1c9e48fc9a194bf1c9a4da47708e712bea4dcaaecd1ff2062436c9b38d7d21a61bd413792432c1a3ddc9bc8de920ca395c5a2902d1d3a12bcaec8e4f032a57e486d8de92bb2393c6c393791ed652d4a6b950324b657ccaeb8fcaabeb15ec7c254bf9192256c72551ffac1a3ddc9bc8de921b6419472b8a3329ae37ac6f28ddf269647fc91f8fcb160252fc13792432bea4de49a5923f1f962c04a5f826f2486535c86d8d871cd63e44839960d1eee37a48328e57168a37ac835952b1afa40b474e84af032a57ccafc55f59c9e3444afa8cf11c9a55b48d555f9a3463d9c2d695f929a957ce8ca8f65205a3a742578deb1bd241948358e571ed20e141ab877f267e435c7c295f31ce24da4726560dac1a436c6f48fa726f2582c3918e4f1c16419472b94d71bd635f4aaf8dc52a6645348638f0d1e1e) (q (ReplayFast.packedGroup 6 0x52d46f5948728fa42e46778d111eee363488483bd12923f9430d8e8d227206341db9331292a46aaa5ad48929b254aca8295451daa3b748ca905f2486273ca5a4fe599de34447bb91ff17aa28cc9b8936f235a3b147708d4f27ea44e47c292771c72147ca4b84a31fc9568e6f58de920ca395c8358e4d17aa568aa4aca8b256d582e8ff95472a76562c6888f772a8637a47e58c7b03a6582c72b9065285a52247499002ab173ddc6c38d8d23fe39ac7c88deb1bd2562ca4a941f2a1e090c33f948920ca55147278e5720d640c4a5f953917aa41cc72694971dc23bc49b992770af645d2a0fd4952b1647fcaa18de91f96507c6769065294a5222a4ad58b1eee47fcaa18d871b1a39ac7c88deb1bd2525467690bca92b3f2ca87948920ca55147278e5720d640c4a5f953917aa41cc72694972a423b847788ccf26e615eca4a8f84aa1f35f47bb8d871b1a47fca43947d1cd63e4485b90251bd64424ac794a5077a41dc6738e571f0e39345ea905b29ce3b848ca903120be4dcc921907304b609bc37a8ffd1e360be43fc9142ab17521c6f28de91bbe33f4a1690c11c9e563c82650bd9eee521c6f28ddf18f642f467e942d29324304ac5904ca17b47fca5294892a0a551485e9602a94b3ddca43947d1bd64424ac790771cae39345ea952d9dc24dc2a9dcd871b1a47fcaa38e6b1f2237a4a9d8d231a4e50b4a4c90652062213472b934b20e62f545a2952d1c9e33bca5289610e4645149b885ad1afa3b8476f949727ea4a440c195c6a94b54eca168de92a5a393c8328e57067a37948608cfd23fe550c6c694871bbe4134a528a7703a650747e582431866543c7598eff211e525aa52d53b19fa379486094871bbe4134a168de92a5a393c8328e5717aa2134a4c903123fe551ca5295d91b7257caa52d1ff2a7650b46c68d2b20b64654921826f1d265292a96cd8d23fe54ec6f290c119fa550ca438ddf2b124134a968f5d16021a7c7e5941d1af253faa96d53b19fa379486094871bbe47fcaa3942d29323634695905b2b1241346c38e6b1f2240c48398de920ca395caa194bd1f9654b4a619566a97b31eca5e553ba3fe550c6c39547290e51f47358f91216e37ac85c953b1a2233bcaf78f6b12c21c8ca808fcb1f62186ca079011206241cc746818d076e558c99894d323563db495b8a8b0b2a44e482f8f2b1b7e560aaf7d1ff2a8e54ec6888deb290e51f485c8d8d1cd657bcb048a7711b6090c619941d22a237a477d950f2912536490f9064a2a354ac8a8950f0c36503c8088f151dfe40c4897949726963e049488ef504a24a7476f85c52bad58266778d111bd6521ca3e90b91cd642dc6f4960923fe39ac98091ff216e4094aec948929b25414aa28ed51dba465479e905f248652d2980d1512601582630d8e57281e4044832903129124d2cb048de91cae4194a4483bd1292186c6be8cef1a2236348ff8dcf1b963bec8b0938b1f7244e497e82911dc204ec7e2949726e2506c28f8f80ac134a4476f95d7031a0edc8d7933123564adc54585952272417c6df9608abdf47fcaa3953b2a8637a47e581d32bde4194a448e932005560e4e785cb21d53a366c691ff290e51f4a07905b232a490c13786f51cd64044818934b216e4094aeb8ed51dba3b7c7fe905f25220be44e793e89f631c8c4b08cef1a2237aca43947d217247fc5ea8b4514664dc49b791ad1d8a353ca358fb120623a34ac14fb19a2233bc4b08bd526e23b14a358723146646b49b78d4f1d822d147748e6b1f224f748399275192a53748a293c3014a499aa80c72312c234448ff95431b0e521ca3e8e6b1f2231ecb05940f202240c483995011f624a9ca4791231f25582e6778ee911522f54519918526e24dbc8d68c751d823b5465c8d4f0e66499c9ba93b115f954ae8ff93011cd5575e30d8cef26e246041289080a6035224a6c95451dbe4c028a8cbd5033235f46778deb290e51f485c8e951b0e47fca818e6b12920ef46dc95f3206255049a192911dbe4dc48c082510276560c9fa8c99193616cc8a091dd1f721fe41548f0d1e2a40dc8259151238557ce6778e6b26964a44b048edf26e24604128813b27e9496e3fc9140aa1f0ef44a48d7d1b9e372c9d4938b11364bf49108fc52a1d52d69f4826f0dea57e617c8ffcabb33bec6be8dcf1b9625241de93a92716310497e89971b563cf474251af84a227e487b5003929247fcaa18fcb1afa361c6c695470fae12bc82490029d273cf44a48d7d1df64ea41d791fb9b9a372c55e8e999342474aa8ecdb919de361c8ff8e6b1f2242dc812954920e64654aa08a6f29ba490c9b58251027627e41378ed11daa3b749fa86f51ffa417c1d582f9139e50048538e78aa77521ca3e8d8d23fe37a4a9d906520ee35f4a8e948927da1f9474c869f29fe507274cd48728fa54ec83b951d1bd24194a4493ed1bd642e48ff95472a5a552ca07901129823b326a1d54120e53b3681894d31d99552e6c691ff2a72525ca4494c30fca371c6be8d872a8e540c7358dcd1ba20acc5a29567206255049a194ff2522507476f8ead026e46fcaa591a5237a350c79e8f450d1215cc7b48a4b1d0a4fd47bd886520c23a644af91faaa733bfc5af94acaacf2d143f28d7d1b0e36348ff8e6b1f2241cca6995672379530e6c691ff1ece16b4a568eff292d534e735934b2522) (ReplayFast.packedGroup 6 0x372ca908f5d22ce3d746f5948728fa42e48a991ff1afa3e9c6708d872a0639ac6f48dcf1b962f548318d7d1b0e47fc7358f911bd63e1c83594e7206241ccada94dd29123ddcadc5063a0ca52244a49013063247bc77d9063206255049a192911dbe556c8c08f7704a204eca6885b327e9459e30d8e57281e40448409065206252249a590731292404ca6e83191f7e06344d791ef11364c6c9948eb31dfe3beca4b92911dbe459c8849139292a43c28b3d1ff29a248847b2857122ce46faa90d53b1afa37a4a9091ff2a8e54ec8a98d7d1f4e37a4a88906529122524a8e83191f5647bc77d90031b720ef479e8e84aa43395c83294891292547418c8fab23de3bec8018db9077a3cf4742561981923f0490a8e1110ca586472552b986ae223c0718f8aa2cf28847bd50818c3609444fc9080aa3b373c6e58abd202555268ff894917aa454c6be8fa72a86361c7358f91206255248399063232a54749219167257154465ea8deb290e51f485c8d8723fe39ac7c88f8720d65444a73903120e6418cada951d2911454e8ff8fa71b0e521c7358f911bca37a46ef915319fa50b4a4c90c120ca393cab59031109a395c77d907317aa566ca6e904d1eee54828a9d1ff1b1a35f47d395431b0e521ca3e8e6b1f2237ac6e78dcb2172454c7ae94a52a3e395c5ea91ff1bd63e1c9f99602aa3f41dc6dd8e0b2a3e2a747bb94bf11f6410496f8bd5135e186ca079011265244e48188ee120e654e47ae90b7171a5074970868d2a0e417aa9ccfcb2a723f04a4b836714be3bc48cd8f6d23e552967d38ce11bd637a4a5291531eba47fc6be8fa719c2361c7358f911bd637a4add8e571f0e2f54a73903120e629bc9b58ee11c9a584c72795b929114b7e67091ff29ba4dc473e8ee120624fdca93551f9eba47fc7d38dcf1b96547c6dd8e0b1f962a745c688fb283a410496f55b9929256e28a9cdeb290e51f485c91ff1b1a35f47d38d871cd63e448a991731eee531c30d8e57281e404483b9031297e41cc89c94dd25b21e7c95387e52a7253fca4b941d14be553a8b9d1531ed637aca43947d217247fc6be8fa72a86361c7358f9122e6454c8ff8fa7290e51f46f58bd52926547c83b957b1f0e580aa49cbd522a637aca43947d21723e9c6708e951b0e544483b8dbb2a4253749b88e7d1da23b7481b8f3d2a7d45ce72b940f2022530483b90312a3e41cc7e594dd076e4b648b9879f2925553e1ab91c0a54f3e9c6c38e6b1f22521ca3e8d8d298e503c808903120e6537496c879f076e45cc7b591ff1afa550ca498fcaa98f47fc5ea8b4529ba39f4a639030a927524ca9b92a7234a3d9caa75603a9ba539cb015521880e1a242b993f5032a584a8a9cfa719c237ac6f494a523fe36347d38ce11b0e39ac7c890b71bd637a4add8e571f0e54445ea905b29ce547c8ca90311c9e490c8399063291209bc53783bd0dea4dac6bc915320495296a52948920ca4fb472b906b17aa5482addd48728fa37a483290772b125222a88cbd523fe550c7e58ce11cd63e4485b8deb1f0e539c81890732a2229bc9b58f3d2a0e3b44770905f1c9a36d4add553b9b0e36348ff95471cd63e446f4953b1eee562c9fe8cef0e4654046918d27285a52648329031109a395c8398bd5168a4dc49b791451afa3b8465e85ad27ea4704a4b8f652b8d54063918cef1a2247fcaa18d87290e51f47358f91216e37ac85c95011f9635e47d8940f20223a34818818d076e41cc998956323563d9495b859520be36fc3fc9616a7fb562ca9d91ff2a863634aa38de927fa3d74580869f1f9650746bc94bd285a53fc72754bda3fe550c5808fcb1af2363434f941d1eba521ca3e94bd23fe550c5808fcb1b1a1a7ca0e948728fa35e47ae8f7729b62d145ea8deb290e51f485c91ff2a862c047e58d7913aa3d746c38d8d1f0e581cafa905b29ce40d48ca90312a365572a6dd4ff20ed52f672b94ff20ed4ff6ac5953b1eee47fcaa18d871b1a551c7358f911bd24ff46958d231a4e50b4a4c905b20ca393c818884d1cae52fc8398bd5168a4fd4a5e8ee11f964dcca6194daa7fb562ca9d8f771b0e36348ff9547290e51f47358f911bd642e49fe8ecd2c163b348ff95472a76562c9fe8d791bd6521ca3e90b91ed63ddc6c38de9168a51ac66d95f520ca41dca6187e52a9646947b29528a8d72d145ea91ff2a8e54ecac593fd1bd6521ca3e90b91eee4dc49b78ec51dc23b3472690772986468c6a8946b27e9582e30d8e57281e404489c907720623b84a61953920e6525c52f8ef1234a558c3cf937126e6333c2bd8ffb1a5957d65ea91ff1cd63e446f58f8720d63934a7393691dc240c47c4937320e6386cafa546b9a2e51aa766d1ff2a8e54ecac593fd1af23dac7bb948728fa37aca5f90771f0e172cb0394e7206a3b329f6cdeb1bd2419472794bf1c994ff6a43947d2b1647fcaa393fd27da41daac5d53b23fe551c85b8d572b1633bcb058d792a5a52d47ae88db29b247fcaa3953b2b16582c677952d296a236c6c68a77283a3d747b891091af237346f28dcf1b96355c6ef8db90192485443280151f6a420c979921b029240548e687f9241d5366a4494d92a565514ad18edd07ae1f3c82f8dbf202954b67bb94871bca37a46ef8cfd1a46349ca1690c120ca41344268e5722122f54a9693f4a96b562c8ff90b7204a))) (q (q (ReplayFast.packedGroup 6 0x29a49cb5145a2d644cc2308e4b1cf2134ca80d3a910dd4ff681b93e5a7c24f92a8fd51f2399562e312958a9ff73bd47fd558b88ca43daabdcd1119e235f4818934b18f654ec8ff8e6b216e541c8c294ab20be3cf42cc8cbb252236dc79095771df618448758f6d14d253ec8d594fd26620dd2addcdc51e421a34add90c6a92740c49a5953b1cd642dc9d4885f218e3fac79092912a9f55bc82f5173aa7652c485b9507032a417c79094d4ab9706543468e72a9fb45f48e08f671eca4c1c9c54fa19d2a28cc4548c7b23fe550c6f5948728fa42e4a9d95031f4240c4aa4954122a64d0c73e94fd18f622a474a91ff2062454c73e819529a953f683b8cf11a22461479e8c7518d20a941d290371b7a53f48634fa19afa47fcaa1953b1b9239ac7c890b71aba377c9a590732a82541c82f8db71e023c84863800d10be30e486f906d22624ea42698b5f0e063e846e68dcb14d23cf48c84fa1a72e3c5c73f8f3d27c153f600690a526b23db453494fc9cfb54ec7358f211e4640dc9488ce92a695356705953b1b8a35f4863911d001a392c97e84d329a944c664a8c931cd63beca489290a97f189425491acaaab42dc346950720bd584e3c78b0f23814e1e7918feb206e30e49f092ef1d3e4f928a9cd8d22a54bfe6c392ff1eba4e1c8ff8de91b9e372caa18fcb2c26522481690652a8a40c46be95551bd2584ca4490652a7637acae094beaaab393c0e995391cd20c648f78efb2aa954e66f58f6709a62d7c7c4949726bf343ca785613a5fe3d74ae6961323fe550c7e592ff290e51f46f581d326be41dcaa49030a6bf47fcaa18fcb1cd63e44839935f2a714c1e6e68de51b96377c8369307239a44c41ce920eab9b54ecac895ccac2754ec5f894bea5ff361c97f54d189be54fe2fc9104a5ff4e1ca9d91ff1cd63e4485b8de92a863f2c97f8fa719c636dca9f953b25fe56446be894929a154fea44902d20ca551472b9031115228cc839948f2a0e54dc66b905f1e7a3c8ca9f8e4f235646b47b6888f2c25580e96e8896a5ff47fcaa18fcb270e54ec7358f91216e37ac6f48c7b25fe47fcaa18fcb1bd6521ca3e90b92a7639ac7c890b72c0654ecac88e7cac07186c72b94f5206241cc64f95911afa580c4a48fa120ee205444b8cf11a224b748d58abd256e2a2c2ca913920be16cc6de959ea5ff522481690652a8a395c81888a9146641cca83905f1b6e3c8497f95c11c9e33c4688918523563cf42cc8f6d2c254bfea9d8f211bd2419472b8db714664bfc8638e4f001a33c468890a523563cf4ae55613a83a184487555cb9eda4d629c3cd87270d56ee88d8e72a70f3ddc9c394bf1eba47fcaa18fcb290e51f47358f911bd656ec8ff8f772a863f2c9c394bf1b1a3d74a9d8e6b216e37346f48dcf2a8240c49a595391f4e36dcae694891c9e0334a0e95cb09a6392c3048a1d26c600348528e91243a1a0ca848f3d2a0e4a4473c905eab9754ec6db8d7d1b9e372cae58e68ab7741cc81895452a92522483b81d32b9b54ec6db8d7d1b9e372cae65539a3fe5504818934b2a863f2c6be8e6b1bd2074c72794891292542479e929123f63bec96fd3a9075d52fe8ff8e6b1f2252fc8ff954326be3f2aa5fd07320625514b019488a6bf54ec6e291ff216e550479e950720be3c84a9f4e43aa76586c7d35387a3fe550c7e58f772a7639ac7c890b71bd637a49c391ff2a863f2c7bb8deb290e51f485c953b1cd63e4485b96031cfa186c72b94f520ee40c48398abd1c8636f4a83905ea70f522483295451cae40c4454934b20e635f4a83905f1e424bfc6de90c71c9e003442f8c3919e242949778e9f29563cf49488e7926b23bec9c393a91c9a134c41b8f88a5ff54ec7908dc51c160654863800d200a1a347394e43929235f464f8f772a76373c6e595b12b3e0c642d989972272384441b8f80a44357747f54e7d915237aca43947d2c0647fcaa18fcb2a0639ac6c68d7d12923e849a18e7d2062552483b8cf129a231ec7499291295e549aa68d53b2a3a36dcae54fa1929247fcaa18fcb2a8240c455e8fa1291e54dc63d89a129a13e864a48d7d193e54ec6e78dcb1aae36dcad88fa10632265c9108da51c22392c3048a991c864d8c00692ff26064d7c0565603aa763714a54cd7d129256c418c94a8aa3f41b400654a59d823afc93354f19cae53c47c45003930e223c7c55511a0764782a98cdbb204a3b447708ed51dba44e47fe953120bd525668b927cab733df484b8e72ab6b3b7c9b54d938b2a50aa9eecd9327b9418e5b78ae922094f769ee9526a2cf265c7218da5015940464f19074a54f2dbca63cae929953a666e68dcb1d3155267c394e6aa4354848e7556b9f3a4d72a90d03b0b1d454e64c9526aa7747fcaa394871cd63e446f28de91bbe361ca9d8fa71afa454ca908cfd1a46349ca16949921824194ab59031109a395c8398bd514de53747e88f77027641349fa89492a923d748b05521a3fe551ca9d91531b1a35f4aa18dcd1b9e5484a638f5d104a1ea47e5941d1b725862a63d15312c247fc6c68d7d1f4e33846c3948728fa39ac7c88dcd1b9e531c953940f202236e48189073192a53740c683b7255a4abc99891012572507441080c91f82485466e8865235a3ed47b7921caa4337aca43947d217247fcaa3953b22a636346be8fa71b0e39ac7c88de91b9e) (ReplayFast.packedGroup 6 0x4a44b09800d22ba3a143fc956f20bd584e8ff954125fe54ec6e190b72ade417c7909613218d549e6c68c9b2a4d31a66bc953b1b863bec79183d722623a14ac8948b188208d49d48faf262631a2a62d1ff2a8232546498d792a7639ac85b94b1298a417c89894eb252144c66e18feb07ae3f22a6ad53b25fe370c6f5948728fa42e47358f91216e5354a7a9031269641cc6bc91311cfa172c97f4e7d9cfa4a44a15800d22ba3a143fc956f20bd50ae97f8d792a76370c85b95ed2c2655bc82f56139b86372479087f9202b45ac899915aaa1354ec6e18f212a12431a73ecf6b25fe35e472b953b1b86521ca3e8d571df63c8c73e90771a22405472b948728fa39f483b8efb25fe35e46c68de920ca37ac85c94f50c3654ec6e191ff216e584ca15800d10be457497e93a91d0a3d9c4e7905f19d63e845af8f81292e119477a9535235540561eb90151d0a1f3c620823527523ebc9898feb18d344cc71991a6aa6b4cc493c4e7daa763c8c97f8deb290e51f485c914d2a3d50aea438de51bbe057ca1552db9e4635e46e1856f05ce50649085613aa763c8c30d92ff1b8637aca43947d21723fac8998f772916431489c877f2c262e743c7879f25b64b748b18d471ff144c697f8deb290e51f485c94d529ea40c46bc8e6b1f2241cc9a58de91cae4194a9d8dc3216e5224ac89131077a4bfa898d1312a7637a483294892b224bfc6bc8dc31fd600348ae8f3d1d0944c69489131218e00348ae8e850ff255bc82f5131aa7642dc790956f20bd566683e9242a95b3bac93354d5a9aa4bfc6bc8a332a76370c8ff948728fa39ac7c88deb295a5514aa4954120ee41ccacc85cb25fd5666acc800d22ba3cf474255999a223a546bc953b1b86521c6f28ddf2b3254ec6e18dc91e42431c8b591330ff2456aaccd03719d657b47bb9598a95b4bfc6bc953b1b8639ac7c8903120e652b47ea800d22ba3cf47424fa19b9e372c2698e11132d56666c991aaabdb54ec86393631e1a3c3c3048e4b09a63844af655e39e32578a7ead031269635e4a9d8dc31cd642dca89905f1faa5664ab792909fab54ec7358feb2ade4a42accd53b1b9e372c77d8f232266392c7188e332b32265aa89d53b1b86372479090c722d644cc3fc915aaa1335e4a9d8dc31e023c848b591330ade392c90a8e311f6552b62e592fea9ab54eca5892ff1b8653543f292fea9ab4534a6a93631e1a1824aed94aca72f484c84b9228aaa7273c8ac868324214bfe6c3953b25fe554c8ff95431f962c046db8fa7171a55dc4128f5d290e51f47358f91216e37ac6e68dcf272e41dc7c394e7206241cca84800d25fa4294748951309a6392c50e921d0d063cf4a8393e720bd5426818934b2a762c046db8fa723fe2e34abb8f5d2a8639ac85b8dcd1b9e542479e95072522417c791916b0ade11844ac93e71faa4872aa9cd872aa5547e6e290c7226606fc8825553a5fe47fcaa18fcb2aa647fcaa18fcb25fe37aca43947d217254ec7358f91216e37346e5951f14662d142a288a923fe550c7e58c7b25fe54eca81948728fa39ac6f58d8d1d2a3e847bb94b1226240c4aa4954122a641dc9a18e7d19e234448d591852a6a3db479e8c7518d24a441528c65074a501481b905b1b7a53dc7b28ea70b5a4692898d53b25fe47fcaa18fcb1f42522ca588f771afa2d144548c7b290e51f47358f91216e37ac9a590732a82541c898905f29fa54ec7908f0123fe22a463d8db71afa36345a28f6b1b921c0c570861127524e2c984941d10de217c2cc835722d646148e084fd2a7a3cf473c949aa9fb53f43bf8cbb230a33c483b906b1c9a3e149b4957caa3f186c72b940f29ea40c48398d8d2a3e3f2ca9d8dcd1b96371470594b1032a55547398a9f21063cf48c8551fa0ee33c4688957b102a225c97392dd0186562c8d58f6d256e2a2c2ca913920be3c946de951f23fe3d9436691a50b5a525aa8fd48b218e547c6888d7d1b1a54ec8ff870315c256c4a498f151dfe4e6ca4b8f810b5a11947fd5553a3fe3e9c6f5948728fa42e47358f911b9e372c6be95531d2a54ec6db8fa719c647fcaa19503290e51f47358f911bd622a451993fd137622a46c68ce323fe550ca9d90b7204a37346e58c9719263254aa0948f02ce541c82d9031198a31e482f8f3d232a54dc15293e1248631ac636826f0dea3ff44b69263049a3da42ad83571ede3decabb8bf50c22462484491d2a7fb4d0c83990312a92454c9fe8d7d2a7652c40ca8e42a7fb41dc9fe8f77270e47fca9d8db719c639ac66b8c7318f246b48d582a5111e3db4abb8f3d29220a1c3089291206e3c8c8755387a30a39f479e8c7518d2261c31182a52aee3fe41d286111eda43ac81b53fda3fe40c48a98e952a7636dc67195031cd6355c9fe91ff2062454c74a953b1b6e540c7358d5718e631e41528f3d29220a1c9c39290a7fb4614a9a8e7d1e7a31d463490c7054a30e41d292ef1d3e4ff2aa9c61b1cae503ca7a903120e632548a28815112e4ab49579101272e41dcac592b92aee1844aa98d8d1ece134c5af8f81292e343c7fd55539cd20c648f78efb2aa54e5e6be953b2962065472151459cd63e44818907323fe35f4a9d8db71f4e550c85b95372a0e3bec791905f1e7a4514a9d93e11e0235f46db8dc91aba377c006885f1872437c85293a91cfe4d642698b5f2516)) (q (ReplayFast.packedGroup 6 0x4ea2ab6cf231df635f486d902d1d3a12bc6f4906529ae37acab68e4d2c2a1f3c7f594f910be437c83e93a923b63d9c269935f1ce1522ea7f948b2b0e522c8b994ff2a0653dc6be8c9f2062526486d90d30dea09bc921902d1d3a12bc74a8de920ca37aca43947d217253d4a7f8c93192a294c0979367290235044a494a91c9e53ac81b8dbd157a56c4acf8319094616cc7d0907d1c9a57147c454f7a68648fc4278fcaab0f550c4278fcaa91753fca81948728fa39ac7c88deb1b9a372ca4595431f96561ca4595031cd653dca82948b2a863f2ca7f85652a8e39ac85b95411afa2524ac8903126964a447918efb2752217c8638dbd2a0e417aa82d343260e4a42ac3d5872a8653fc73590b71bd215944a7954729124194a828e57232a28cc921826f0dea434c818934b25223bec79191091c9e344467881d31e7a541c82f8dbd21d653fc2b295472a0a4654921826f0dea434c77d8d7d0e064ea447781c72b0943ae8758f6d23563ddc8638c3925de3a7cac25587a68641cc9489031293242e4aa2954929ea522451983f30bda551c7918d7d1df63a54ac38e951afa40c48a995271c163714a5890c710be4ea438195bb1faa40daac3d0771a2233c4ac38d9327521c0c2698e4b2266003461c906d1d3e3cf4a0087cf232253ec7b691aaa7cb3c8ca818e6b1aae2f949f255879d2a40c48a995271b7a40dc14383a50549364e42f886f1e4640c46f5948728fa526485c94f5146655147f58f7723563db46c9903717ca4d62884cd7d29fe1594aa39543216e382c6e294b1218e217c9d487032a0e56ec82f5307929235f477d938b157a2684a979109260d53dea818e6b29ee26dcac39541206153de9a1959b2521522ea7f95031cd63e446f58de51bd2377c86d94d720ca41ac72b8e951466522ca7b948b1bd2436ca818e6b1f2250647278d1103a6577ca4590db1bd25064727902d1d3a12bc83294d71d2a53fc2b291fb21a64d9c37a826f24862af46f58d411cae540c6138e6b1afa2524a97929325225274a83934b094616cc81b907d1c9a36f4ae295b11f120c647d051fb9e7a39ac818934b252235f44a48efb27520ebc8fd55dfa68641cc94890db29ae40c46788de920ca37ac8358d7d12923bec9d483af2bbe4a94ad09366abbf436c6f490651cae28cc6e68dcb23563db455e89a1239953dea4083f30bda253c9a19073252240c49b38f2329ee3bec6be8e571bd657046e28feb10be4ea42698f8926d2577c72654f79c9e34446789579235636dc7b690c12046165454590371c9a2f943e794f6aa5f3dac4d08efb1f715066a818e6b283237aca6b8de921b64194ae894a8a83350644db94ff0aca54bcac35419a6864a44acdcefb2b3552a66e294a8a917436c8168e9d095e535c6f58de920ca41aca7f9503184e3f2c91f929326964d0c8188cb121a61bd477d826f2486522c86d94d71f9648fc9a5903121a61bd413792431afa3bec8168e9d095e37a48328e571bd63dacacd89491c9e4e348f790ab0632506483e8abd1f423e24ae28e4d2baa4582a45d48106be4d9c791948b21b6535c6be8de920ca395c6f595c11c163714863800d10be40149d4870309a639cc7c4936908da3932a45ce4f1a2255e46db948b1ece134c5af94f120f9522ea6b90db1bd637a4832906b2af21c8c9218d7d1cae2d148168e9d095e4ea49c6885f2156431c899948b1c9639348ff938923755656ac88db721be5654ad85173a9fe39ac7c8934b20e648fc33c8fca9fab0a1c7ea5585a0624d2c91f8e6b1f2241cc77d8f23216e355c79e950728023dfcac2905e9fab0e9415251459b62489a8ffcf670b5a521483e55539a2a4e92a0ccdd11b9604a41489038a9ff361ca7f52db9e4635e46e189cf25b64f848b59419001a4294aa954ffa9fe52648188e6b1f2241cc8ff91451faa53fc735949920624d2c8a29173252247fc6bc8f9120e654ec6e1954f216d45ce8ff917318d145162e591ffa3fe550c7e58d8729fe50b46f491731c9e419472b88a9293237948608cfd290e377c8a294ff293240c47358f9120e650b46f491731c9e33c48328e5711524d2c4268de5218233f48ff9543290e377c0e994ab25223a4cabd904ca28b45147ae88252b9a41328b9d1731af654ec6e294b1229a57b28b9d1ff2a863f2c6c394ff293240c48ff95431cd63e448b99072a9ff361ca7f4d93a90e37946ef8d92a9ab4ca48f952ff9a2a50caa7fd4ff25fe47fca6a8d7b1f4e540c7358f911c863a54a8494d525fe47fc6bd94ff1c863e9c73590b72a8240c49a58c6925223f24a62905eaa134d0c839903122a6549c6348fc9252253ac81b4fc9aa76370c3fc8fc92a11553e006915d1d0a1fe4aa754ff8b964bfa721d53b2962390aa62cc95192653aaa6ad1ff29aa531439192ff1af23d74a9d8dc3290e51f47358f91216e37aca7f8c6920ee3e1ca739031269641cc9489513001a457474287f92a9d544e73592ff29aa3d748ff94c529fe31a46f58723290e51f483b8f8729ce40c49a592911f2241cc85b95132ade417aa7fd1ff29aa531434f957725fe35e47ae94fea98b3a5497f8d7929aa3d74a9d8dc323fe540c73594c520625514aa0915329124d0cac891312522549caf6800d22ba3a143fc94eb206d531697f8d7929aa3d74a9d8dc323fe39ac7c890b7269641ccaa094c518d2) (ReplayFast.packedGroup 6 0x43fc92254239b0e44246c3923d284642cca088db71e46460c7f98d5b1f4e52a477d8d7d22e6550c74188b912de51fc908894909a621946208015046a4afc7da92c31f7e3a7c7d7904126263dfc8e7916b1fd644cc5ef8d6d12b2399c8b05411a16645c47d38ce1230636347f98d5b27ca52a482d8f2d1df635f4a1d91732a8636e47c68e83117225bc7e5947f24223f547b3894916be21946208015046a3b747528e9f2106410475885cb18ca50447858f1d2b36406423b8b1b1ef650641af91191fc24092a0ccf1d20324f94a0c8fe1204950667d38b1b08ee3ac476e8f9519c2446465694191576064c80792a925564a644d791c71cc2423c9b68ebd1a7e509495154199e563ac476e8fa719c2464c7b69197283241d27bdd36b031a0edc99692b523263db48cb90751eca2fd47bd5411a7ca356c7f991832a863e346c6905b16be3a9475890831d3e3b744a48f671d063bec7ca8fa719c250047bf8f650f9e3d146b587f31ada406423b8b1b28223f84812911906be577c7b395ad257a40bc7d38f6d23221ddc2f791fb12b24d847128e231c824b2c9ff55dfabbe464aa9dd53b242131a66bd83bd1d09553e6bd91ff2a774574791800d22d54e267c0802d227147fe2e58e84ac23584400651618b961f3c90c91a71c16466c5778a9d1c063d62ad0caab069a35927bdd41104523deaa4ece0f0eee453a8cbc68f1ada47428fdcf6d21ba3e9c23b8edd19c243bc8fd85c526da3ddc83290671ce6465cb0d51fba53243948328ef70e124132a08c47719c24daca0885c51d7a4a6487255df9576064c9549299238e3af4872523da1665086a108e7aa847361c8848d87284642cc91e91831b1a3fcc6ad94a92a863e347419505074a3f526c9d0751ada474aaddcd6123c143ae802830ca213323485994a2a72b35f42698e11240f36cc9c7550782ba0bbc62e55e58fe6579288bcdb71e460b9c3f9916b222e3dfaa82cd7d1df636dc7918dc91e021c9c8ed886f1f864294acd93a918725714269913324a9508e91f90b3284548f691e90b3230645c47d38ce31fe6356ca2595051e7a300c1d28c6518c63f54a8385652945541e7968efb1e023c9c6da872723b64294ae28f7727ca40341d095cb13c635f4437959b086a300c63c94a91f2a49146c6905b23063e9c6718fe1204a44640b38a6f2a0e3e9c7f09025223229bc77d8c0318f2338c4548bd5067a523cac9936b20323b143f991df268a3d9475390fb21ca43a45c68d1d26f5541e30d95071e5a3bec7808f271b6a1c9c8ed90a52b8a40342948d7d10de566c21a8d8d1fe63d749038e0f1c224ffc92b8203071e078c86492cb0d422aac5c793952756493a903cfa727ca3c046da872723b621bc7f09025223229bc6be8efb1e5a300c75a8ee91b1a4a2466094611e8a2f7c3f98f7b2032564c0c683b7231e4cdc66c87b9012e481aa83d48f102a225c60092ad255e4b6494c91012b264dac99e90191d8a3b843f991df268a3d947538bf50f9e43ec8748f7b2272025c68e900321c5541674194a92a854eae75c93aaa40f008490355c59c26386492755cb9c16572aa97cd7d12922af4a97534582ba0bbc964523da166460c7f987c70d86300c9ab923d1f22324c7f09025268952a67c89421a8424d22a7bcdb52b0f2b6c9afc7271cf1476e56d8e78a9473fb488c4fd59fc239daacdce051bfe4a22ac2cbe527cd4bbe601923caacb382c1fc8e72ab93078486255939daa4f32af2c3fd217d41fe9a3907eac374374384933b1bb24132a0ccf6528323194ad6ce57067a213484790e522163bc48688e1d1c99506686e906528324b24607933aa83343741c7933aaadb0e3c96455919a32347c936551d83c23e12adece0b1ce5414e3d18d7b1b720ef490a8fab0b8e414cade91dcab674dacacac87526d93f2e45c8db91e4e3a1aa81cdb91da23b747e7905eaa8750ec7f84e8b91723a2c7509210a2e750ec7f353e59fda500aa45d4ff29164f948b990312a864f948b99031291653fca818dcf1b9635f47e58d7d29fe373c6e58a53025e4d9ca409595063256ca7e5d343247e3f2c56f870129024d9caca8319157a404aaa1d5432a8a3f2c6be8adf0e025224aa39595063254729f2d48b27ca436c6f594d71bd24194835948b1f4e53fca818e6b1f22564486d8deb29ae37a4832906b29163e9ca7f9503184e55b46be948b29fe373c6e594192a06309cad69292a8333f2c2b294192c36565418c8abd2025586e735936720624d2c9839290aadb52044a7835f1f9648fc949934b2062434c9b386f51b6e09bc921956d291635f47d394b1032a586aab6ce4f2af255b47ae87a92bca3facac9800d1c9a4bf4ae45591a68641cc91f929120623f2cad690d329021bd41f985ed04de4d9c9218db72b2240c46be94ff2b5a52042f693671f4e52c40ca961aab23393cabc956ca7cb550c7e594ff2a0639ac7c88e9527ca3634a7f8e6b1bd255042b2894f2062551c9a58db725223bec791959129124194ab2948725de3ddca5895391c9d4bbe6db8feb18724bbc74f9584a7cb4d0c839929120623beca9391532a8a4f94acd9306a7cb52242f695471b6e3c8cab284d31c9644cc61c92ef1d3e4f947ea9036a90f521c6f28ddf294555966db8d7d1b9e372c9d4938b10be4bf489995650501564677d8d7d1292564491054f989a6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac484794c32c16364aa6dcfd51e023c9c56d87271fde21bc852959b2b8a4a3c26994daac173d943e790e51de2538a766d06917aa3e149528e5aa987126cae38de7217150a66919428aa3709449528f80aabb22e477d938b275245740e39217206b359c7bf55f5805a532ab03cb5f2c1d536e77d938f2752422c0e394bd9fde55866b58f7e9d1b2d7c0c1960eac2f1fcc7bf51138aca523a834d0691a46444a9a0d177205a416c8ca92432682389471190b31fc240949a48e7b20ca395c6c39563856646549218d5b1fe64d247c895431f1a3aac74190b3230644646be95631faa36d439385e9133645cc4b785cb227655ac62080151da23c8478d908322e240648518a530c963d948df5341a68245dc816905b232a490c8598fe1204a4d2473d96171b0e45dc816905b232a490c6ad8ff321663f8481293491f22550c7418f8d230644647968d7d1d1a2f54ab18fd51e0236d439385e9133645cc4b785cb2ad644ec7908f1b188200548b890192b363f0c529825b200256d43469560ac2f45dc816905b232a490c8598fe1204a571c7028e011bfe361c7d8502b98823e8c43292c123e240ac8f45563a32a490c6ad8ff32a862ec47c64e8da20a34bc8344fb1a32a490c6ad8ff326923e44aa18e8321663cb46be8fb1232a490c6ad8ff32a862ec47c64fb19faa3c046da87270bd24a2443785f7135654f49ae88c51e364d82ae3c84d20c94d068429422a923524491650e199c6441451988252ae646ac7fc8d0f1a1a12a487050ed9dae43b29e6c3d71b723ffcaa751618d7e39ca801cf5d032a184483b900321ad4a9e6948d25254d481e7968efb1afa481a9bccefb26f1524688d9364a1db2c6c8c9533fa5d6030a749ce0b0a5a466a728cefd1e8e0a448544e219c56389c71090ff9a46349c72890fea83b3a5489450ffa48a33f487f90672839508ea119243232a36546c68e92aa2b545435e55e59c224a22782cc391d3e461c8f08f052bc9586e67e961a9d27508c92191950fae12bc824904f0dea55547498c512ade46647d3905b19f233d4a0190d3204a40c4a05949b1e7a319499f8c651e7a12bc824904f0dea434c818940b2806409467a8cf9248646548cc8fa719c60e9482f8f271b6a1c9c9ae9505086a44f48768f6513422aac83e8e5f067a2d2494c8e7d25b215dc86e94090bda2e34ac990d729223ff2876c4af2092413c37a90d320624624a05533fa2e636e46bd896f1f96484482f8c41002a337c74f8fc32106172c99f8f6513422aac876907d227a397ca81833d169239f496c90dd22c2565623b959527994cfe66f9403204a1bd48cc924520ea3d145ef87f31ada3cb4a00933f1ffa47447858ed11e463cac58d8f6d2b3644f48c9933d08ee4d02a48c7f326894e1e9188ed31dee409c707877700624d328b0cffd1e3a3a7c3f98efb1efd43b65fa89a1117236e44b78d7b0b9644ec11a931320823ebc00a8e9f18823efc43292c31f6a4afc8ae8d531f4e3c8caa7913121da44cc4ac8e671df64e2c7bf84d31ada45829a0c19915764d0495488fd1cc14d06695940f2682584c9a3508993c6477a8c4cf271b6a1c9c9ae90a513c65002a9bd08723cd331677d9460a7fb35f44a4960e9b2f1c9c9ae560f9df6583c9c64d958fae12bc824949320b636546cb8f8d2a86555482786f49ff7413c37a5543aa8631647f85493a7ae40c4869904f0de93a4ea119243232a55bc8cc8fa70fae12bc8248c51209e1bd44cd8bb12aaa45cc7498d8d20b53a4e6dc86f51a4a34a4a0190d3204a417ca4d872712de55ac7688f211d2644f27bdc6fd1af62a447bd507fa12241fa9a0c61b1a5234948618e1b268155ee6dc957aaaab363482d8c9721a655f68188d589d27172c6dc896f1af61bf489d80151f8633847498fcf08ee3c6c7fe549b9b163624aa18e82aa7b1c9ca0c541d9bb2409a851c5e9214643249ff54fda54641f26accd591f2154d60669002a8573d947d1928524864654257933f210e27d483e8675207d39f6a0792472c27379ca08556fa7ca363482d55139a32347c950556b9af6172c3fc956b227550667909418a9cf055c7f4556d981e55b2a62cf9f23a541a672b861b0936419483492491c3e38946939090a227186c8894fc99a32347c7675423a166508aa84c94921995066a0c93e69c874d74a0cc39d1bad43367429143219a3102af6ce0b251157362e58f210ff2450aa11cd872306508c7f98d5b2952550c7c695cd1ab63fcc8c194a92a863a0c7c68d7d2bda356c7f991832952550c741896f1f1a36349f2905b2832356c7f991832952550c5d88f8ca8333f5439382cd1e023e9c6dc8d7d1e5a4f947ca8c650b963f6c89d886518820054acd8fc326ba40047868f1b1eda078c0189019225a3874a08924928fe3aac9f28f9512922d7c752941922323f8481255eda26a45c2ae6c99b22e5518e2519462aaf70b347908e869d271c9c7808d7b1b72172c37e913b1882005411a8fc31fb63f3c8008f092b36078c34680311bda387471194111f0a49247c09341212221345ea9077295704ec9b651fba0da4642aefc877050218447ac52a39afa3bfc5af93a8a26b25bc6dc8f3d17623f547909134a8333b7c5298f930c962f541db89af0c36395c98d9065237e1c2409b8369209a4d046898ef7233d3dee2e5897f22764bdc00a54119bc6) (ReplayFast.packedGroup 6 0x40c49a390731b7225bc84884d322ca34a46929243232a4664a07961320fe491499e93472122134c4b78db9280635ec8d483bd242a310400a93a91f863c347e78bb120bd46a66948d25248646548cc940f2c2641fc922933d268e424426991a9280635ecabd8bb120bd46a62e591a8a2cb39ec45c8efb28fd53263e7900b20ea49446b6873d23a154ce8659243232a363482d4e21a33234ac710905aa35334a4692940f2c2634ac83f9245267a4d1c8488e1112de36e4a018d7b0dfa44ec00a82351f563f0c9898bb120be1c9c7ed8fcf20023c3c34691a9273543feaa18e82a82344ecaecc0151f563f0c80081e32bb141fea0796131a5634a469292451bc2387c83f50cba84640b4a108d5b1fe65574aa18e832196504445c8d7b21664f947ca8d8d1e5a3bec6dc896f1f9651fca3592111faa1c0c4a483db0ace134c432801522ba40bc95e8e9f210654a480c8ed7243645c49b08ce7249243fc88292cd201254cc1af94c922c954ce88c8fe1204949267028e010159486e96292c31f6a40bc7918feb1efe35ac5ef8d6d1cce486c7e492cd1bc657146d084dd2322029c80f4fc99c0a380426e5411a47a3aaca108d7b1ab63fccaae95431d0642cc9f28eb518a631446dc94111af644d2a08d1711dd23b7ca088d1b1a3e544c7e489cd24c248dc80c8bb11faa0b3478d8e86a8233b7ca108d5b1fe65574aa18e832166432c4b78db91e5a35ec6c693e51f2a508c72b902d17623f54166872726023a1c9088f0d10ca0054a3f8fc31292134c8009105259a4024a0881b5249254cc8268cef0d1a41da826cd7b1b7225bc9808c5318a24134aaf9370a88725bc6dc8d7b1e020b3439382d70bee40bc944886515c244ea861cf1527514c067008e051e021c9cacd85f709b957c67748c7f1d6a3144af84fdf8e4e0b344b78db91af61f947ef8fcd260221948008309225941367ca9245267a0b34774896f18fe3ad4628904d299245948619371031a510ca6c504d9dd236e463f8eb518a2395c38490dd2012419c862918129b2344468a90771fbe4132a64cee918fe3ad462891810efe101c96c94d90f3e19fca6450c3a68e43147a08f7712c215cc87190c304a645baaf8cd170d12548a8b2cee918fe3ad46288e1d2822492484895331a2e548ea6c9370a013437490f945ca1974214a1152b79a221c8c8d58595256d54ce20386892121557e96c925ca8cb3bec96a894928c9543e790950ea247192c8df518f81c60d5c8c74fc58e4646aa980cfc3002a44be4b7913aa43f378c82151519bc2410ab04cd792af5560e4b79212a9a7075478d8e42abdf3e4c9decfed2231328e6e1896f2c22578a736c15d1cd94b560d889a120e95086a109243232a3654a109243232a1f5c257904918a2413c37a955522e64b54a4d899b1afa1bd48699403192e40c48398e7b1df63cb465181b1074a417c7808f270e4e36d473c886f284a134c9d452d5a842490c8ca8d8d20b55076a0e8c26a22344444b44ebda52e4a642f99231270e345475e8ed325aa00c481352d59e4e3c04806903b25aa4d6c8ef89c9277946260d88aab2311559e203868921ed50866c68d5b1fe65574aa18f8d216631448b994211d063cb477d8d7d074a3f547808f270e4e36d48ed8fc3284a134c9c655f38a52474486495d98062494285ecb01230945d685291371fea00c4985550fa2d6507e0068c39214a44dc7fa803125f13f966da935cab47465c83a55eb9afa3bec5af95eb1fb954ae65c94a2a9b306341db93b719b1581e6be9606abcb21bcaf29424a96b26849fe54db99c629bc753c56526d5581e7528ea72c0d557685994a8a843314485994212306266c8b9542590de3f0c852959b2b8a49629a0d1e923e21c548435183a16652a29d6d28f1bb64eb2816cd8722ee40b482d91952486356c7f990b31fc240949a48f912a863a0c8c193411afa50947ea955d22ee40b482d91952486536c85994251faa3f848129349223241a45ea88a92846356c7f98f912a863e3463f8e83268252d48429422a96b36d439395051fde45c421a856519da40bca8d90fb05de28745b68f4f102e4dac76a9018aabb3f2c8b9551b829e16648c25425a2ee40b482d91952486536c8598fe1204a4d246be93411df641a419e94231ab63fcc7c895431f1a31fc75a8e83230650947f0902522ee40b482d91952486356c7f993491f22550c1d28f8ca84b45cc45c952d22e250948ca92432166356c7f98fe1204a4d247c895431f1a318c8b88e25232a490c6ad8ff31fc240949a48f912a863e3475a906919be3ba483291191dba2f54537936b06be4db47418d7d067a571c7118e1b1e8e45dcac88e712a3634dc0168d331c9e39343f28f2b2aba2d7c75280110a36480aa12cee919ce36e44b7947f1ece2d7c75280111d62423c7388d171dea509493393bf042554b677d8dc328d6552aa94cf1d2c2d552e7919132a8d735f4006885f22ba4ea43818e84a98741048cd54dba2ee40b482d9195248642cc7f08d5b1fe640949a48f912a863e348c194db1b7236d48b983a51fa9536e8bb902d20b6465492190b31fc240949a48d7d26823bec79694231ab63fcc7c895431d06460ca6d8d7d1df645dc816905b232a490c6ad8ff32a863a0c7c69069067a0e948b988b912de51fc9088f670e06134c5af83db002a3a9474f90830022)) (q (ReplayFast.packedGroup 6 0x41dc81d9386a7b33e1c7158d2b19f633d467c8cf7281e4f6473e90dd21c617b488889611d7a586a95bd1731af24214a96896f1b7254cc89e921128fe417c6208015046a1c0ca09894907b6339c74f9083208241fc95b833d258a364a83fce231c4a0ca48cd89ff11da4a3295bcd2b281e4f6486e90e318fe34ac3918961280a0f7c24b92dd256d565676a9594ac3715dc8d1514b9e7a36543eb84af2092558c713905b2926413c37a8c9b2aaa434ca4d94031c4638944cd8bb122e6417c6bc8dbf12de452aa89cdbf12de1c9caec9210ac1336dcaa54d959b0e36527eace0b032a1a346e08ff5201a0e84ae58e3723353a967f08e76aabb557473d55339af23f2a74bd5e31e323a5a6cacd952ac6465492190b323063144a9991731af24f947ca8d5b1fe6550c741942318fe3ad47118e1b1c4a40b479e8c6518c63a9484294229d4b25bc6dc8ea51b7225bc79e95631b2a388c7128bb122963f52752d23d1df654b487d8fcb242245c4381941312922d7c7ea8015046a3ba4752851b19ce3b7474f90412a524064a5196090b8a4baca8994d91a2a49bab04d60926d64db419e95911eee21d486e961b20fe00b409d8f892c2641dab04d36d2c123ddcb0954a384b6528ab09c329245941fe77d8c41002a3eac9d48e9f210653247b390d11dea480ab04d36b26da21d4b04545b9d3e54a28a5c727282143ee6bc88b928fd55ee6bc957aac0f32bc8ce5533aac646549218d952846266c91e9195248642cc6ad8ff32306550c74183a51faa3c9c77d8f0118c6319479e8f2d1c4638946be9533067a1c9c6da8e7922ea21bc4f1960727165004a948f671eca4eac8728ed3249d54ce8ca924321663c9c6ad8ff32306550c741941f22e233b477d8c7f1d6a31447118e252a6642146da917513c643ec72b8ee91e4e205444b8c0125ce4edc9718d1716d24f946988e27229649d287dd0fb2a3644647f09024a1f746549218d5b1fe6550c74187271b6a39e421a8fb51afa3bec87d945b143a0bbc308921d0ace4e2aa99c56522323f848124e2b9602074c71556099cae4374b0d908120ed38ae83b90dca83f3c9c7118e251b7a507caa551119eca4b1488894089c533c547bf521f837e41daa7ccf3726a145464db8e72ac374544b0d5421821e4b547509582a7bf072c9ef50dda2a2419c86e50099dde4e9ab0dd61b2011558e6c39562aabb3fb49a45563aac636566ca91952486356c7f98f8d2aba550a89acd1524cd564e6709592aa9f370caa7550f9b7a543a865cdc31e32432c74251099db2448aab1d56318a244243eb84af2092413c37a9555226a45cca1194212ade42cc6c68d7b18a25554a4d88b924860cf43eb84af20b633e467a8efb1b7225bc908947f002a1c0c1ed8b5f1d3e420c83e80111cbe3d946c951358fae12bc824904f0dea4424ab1913518a25554a4d8d8d1e4e2b6c7808f2d1df635f43938db529f239e289ad1352806434c1d2905ea26b363482d521ba546071c0d895eb1e1e44329c3d067270d558eab18c5122121f5c2579049209e1bd4aaa949b2ade42cca10902d2846486c6bd91351b7e0b3490f8e291c5625bc39395d92421487e6289555293644d41668dbf1af6490c8cc833d0fae12bc824905b19f233d49fd8f2d12de1c9c2e591ff26024334432894916be134c966907d243e004409b8e5ea26b1f5c25791352092500c9fd90d31762417a89acd8d20b54ef67a2956ca823172ca08521b98a21bd4aaa87d7095e45cc90d8d8d20b5486e824899b27f557d6a718ee126e24604afa55f199be3b74537936aa58b33d467c8f651556397c83e4fb19b1a500482d8f6519f233d472f54619ffa4092ab1d085284557be1c791d6a2133144a10833d284646549218d5b1fe6460caa18e83221235f4af7923d1df6558c8ca9243216657bc91e8efb2306442468f8d191ab63fccaa18e831b1a3ad4a1094612a0a0e947ea5461a2e23ba41d28c631faa49b4a308ed50fe64062ab1d173117236e44b7947f1ece2d7c75280111d62423aaf7d195248642ccaf791091fc2409468194212ac638147008dff1f6157be8429422a2134654921910921664f947ca8d5b1fe6460caa18e831b1a508ca108bd5205a57bc91e8efb258a35e445c95f1210a508aaf8cdb912de3f2ca35921128fe3f54432801522ba1c0c4a483db0ace134c81792bd1d3e420ca9490192be23bec796921aabe345c49b0924924aa487caf8835f277957c66738ed718a63144afb936b2be2096c64e9274a03f29bca5152c5a32a490c85995ef247a3bec7968d5b1fe6460caa18e831b1a31448b98d7d074a3f547808f271b6a1c9c8ed94f990de53e4a1255efa32a490c85993e51f2a356c7f991832a863a0c6289421056640b4755899b22e635e437e95ef0b9636e44b7913b10ca310400a902f257a4b147e1901f1af244d280fd1711dbe4a8c5d88ea51faa1c9ca699001219a4d8434681e312922db4821901f036a04dc9a28f45237d57be8ca9243230642cca108c51133645cc5ea95ef2166356c7f991832a863a0cb048bb11fa957beaf79170a84350846ca91952486356c7f9955d1c43550c7c65421993e5082865cf9b22d54f7e6dc82cd0e4e3c849ef54218fae12bc824904f0dea3144a1090cb248646548cc9555248a526c7108d7b2a66325c6928d29281e41fc869933d2c26) (ReplayFast.packedGroup 6 0x4fb4ae894e1290239346bd8f7d18823efc7d4903d1c6658129f6cf3d27da11b4adc53eda7da371c6f594d71bd2436c832906b20d258dc79e8e4d29ca35ec7be8c411f7e3ea481e8f6722823d9481b8ce71dba10dc5ea81e126da352c8b150379f0a40dc738563998ee31cc93355b99b8e382cadc53ed9b8e58dc7a88f3d1cd63a54b1a934b2c4e5204948920f002a420c74c5637ac6e3cf49f68f3d2c714fb6aa38dc71af23a1462082351f7e41046bc8de921b6419483494d71b8e3dc46f5903d1c163ea47d089491c963e24a40832926d24fb491654e1a0d6256c46494e0a9bf3454a6f56399b8e58ec7d796391ef958ee11a8d791d0958e68208dc91b8e37ac6f48c412962431c9b18f0b0c1238b46bc8e092abe076494456379b724bca907cd791d094bce79e8dcd1bca372c6ef8d7b23fe450400a908325e646442db920eac6b42dc82f8e9526ce58cea7f96291cd540de7768d17005a49da894cf311c12331aa72cde51bbe0e44a4f4ff1a01e26bc0c98ee9194e539c9b650719b1a33f4838945321823784a728ff0a95b36348388ff121ce52b472b51999b1a3fc2801d00320cd574eae99066abcb3634af254259b1a5092821d0432331414e6c69052a0ab363464b835f20a9525e6c69496a52736343eb905528e24ce2740cd8d1d0141de83b9066a81f503c8334f959f2a4a4a91dcf9524754d0e89493429d2b3a5481b4e2d9b1a38b292acd8d24a949666c69258a4af363492b52cd9b1a4b32b18cd8d251d58be6c69070a17342e4833505b9b1a416a74ecd8d1d3958a61af8d58a43f419c72b921f220950a683390b92ae241dcb0a8e4cab8357040df80b1285155a6b149568ac5b34448d0562b9a46349c9fa5629a9fe39ac0978d58ac4f53fc735962594a635626a1cc85191249b2abece6b29fe06d409793672af94f7674a8e6b1f2242dc82f903727ba350aa75d1291b0e39acaa0952722a64d0ca759290a5ff30f497f5623a676409a9a8c77726a151e679d9478a2a3382c8a8562190de4d62b0fc9b72671542e687950aa1ab3c8c86a561d85ce4d92a6fceef072211249d250ed99be43b2b0dd61b238552367998e07198d41e64b9873d22ad3f4e3e4942ea99f112475885ad1dee4392abacf9d2275560637e896f23a23e7c89d55e79e4e4d62aa6ceb100223bc452f954ca0171bf480555579e5244daafec73509524682a76d05f1b7e3fd26afd2151abe3a126f9ce6f1be6470aaf4c2f9231955663148f2b2385556e0da955aabf736e41668727200152de45c9582a2d334347779436ab6f337c1c890eca9673c9440290c6aabf382491650ab9e662224a3c886d2385398e6db8e62a5e34bc48559087207145ce8819172a7bf3e447fd902526913fc683890650e113f9e88c93491b22363c7c88c591fce3fc49ef8e82a09b325464993491f223f9cabd949aa3534ce46f190c0a2cb356c7f98e832a8642cca5453579b7a3c846e48d8729161fe46bc8e85046a3ebc89990c722b645aa9f2cdbd1e424ea442f9132a8fb33f4a4393d92ac5409e8cc90f52ac6377c81350678936419c6f0919928fa558c99d90f4a0cf4664a3e956320ce43d27cacc2722533a548945199a33246549218f95206740cc9f24c5998ae314c6018c5926ad4e1e6db8e0b0eb64e1a848c80529c550766d28db72a7a3f0c61c8f211e0235f46c68dc92bca507473153479b9236dc7808d7d1e423e9c944861d22d5399e71f8e66a83b37247908db72a7a429478095c51afa21bcacd900d0e4e36346d28e0f2bca4a341018e352839584e88191732c26440c4cd9172ac2721fca1c4e219ab63fcc71052c5a56a20526c9d33308a1586e9a886569d7b4d4c07753eba622040a801c815255e22a472b861120060d5c86b541d83c63ec61c79252a8774124a1d90491f6244447c89049283a2ec46018aa1120a3a8c91d8c9327d550ee82786f5294e4a4488191732522440ca1d9049209e1bd475e55ddabba4492a2eccfd28b93af6869903126960e949ea5111992a4fe69fc8d589ff73f84827913c9cfb3fec73e50e39ada43768eb8acf23a139f683990d32061577e3bb95dea7d741cc818904f27d54e1eab894909f63440c4829172a7b3406c99c8e2b9bb24302a55cce12806409478d8f291ffa4fdc23b94aaa31357fc44d91dc9e233c447bf55d39cae3ddc84095c923ba574c83b54f39a2e53caa0fd26704ca464aae4c61b271244e470d95c8a56f44e47788f812712147ca4a514b9dea5252ae6cd792b99457e8af82d6a84735ec1de9214a05b35ec8ff533d9e6a331aa8bccef2302545c9b8503f9eca04dc81f524597560de493f55099af236fca844d3b9daa34eaab7ccf12ae6461465d91a2a407423c901555592b644126cacee123024dc401690f6ab0b36f4ac24fbb9f764772ac2cf232b0a2f94713d0a513c64432ab1cd872ac5485e6bd85cb242d558eab18e271b2a416c64d87d7095e4124a49904f0dea5554869949b2ade42cc9218e252332491499e94031c4640b4a118f3d18ca452c9fd8efb256e36543eb84af2092558c713905b2926413c37a914b27f6318c6328f3d19365554869949b2ade42cc921942318fe500c81683a520be507c89e918920fa3c9c77d8f2d1aaa3894713905b2332491499e8e231f0e33d467c87d7095e52d47ea8e2b27b2151419e94051f62))) (q (q (ReplayFast.packedGroup 6 0x372c9ee948b28fa0ef48098fad241d521e9ee90b7293240c4a6b9637290e454c85b5487a90e55a4b1989cf2a8e3bec6ae952d2bb5454eb1b8dbf293240c4a6b810f22a64d5caa395972c4d3e7eac6953fa26654fa74cd6371b6a043c74c8f9f241d522e6c3948b2c6e355cab4963325b6551a85bd6371b0e522c6df9153216e436c6e68de51b9631a48218dd12c6e361ca458dbf22a637346e78f5d0e461ea4b0c95769ba337447b685cb0ff245048ff4dd1a16e436c6e894971bca31a48218d87291637ac85c963729ea42dc86d8de518d2410c6c3948b2c6e28cc90384d31b36392c9f296371b0e522c6df957d1e4244ccae696371b0e522c6df87f928d55736ae68fa6a7cb4f944e796232a5a3444aa38cef12c246aa903c437146642dc86d8dd1292e379463490432c6e361ca458dbf22a637ac85c8e6b240e3c846ae8f151df655a4818954126864a4485d8e11271e3ddc38890f12a4942ee7259133001a4bf485d8cdd290a2b849ab54859b9e372c7d38e6919ca208480e888f2aed42ee6c3948b22a6373c6e585cb132d481eb1b8d87291636fc8a98f0129fe39acabe954719de0d7c4b0934323564a4466e8d111df6273c9038fa7080651faa7ac61b29ea40c4ab496331df6273caa38d5d1ece134c7258f812a5a11946878ef5253a2d9cb11cd872916436cb1b8de51aae3e9c67292db2a8e25848d58d0d2c454f966c38e6b2ad24a44818954126854e3ead8939a9abb58dc7908d87291636fc8a98f2d1e0235749c7938d27ca3ebc725958d22d638bc17390ba9ba3379485b8c692086454c86d8deb217237446e58b5f1dfe52148f795470b1e58cc4b0903923e240c47b28ed31e6a53d4a9284371dc247ca634cf3d18d2361ca4583bd129258dc6df9153216e436c6f590b91bca373c6e58e851882005411a8fbf25464ea47e18faf20263e84a4b8f0d26b2392c7b691332a8e589c81894f525fe4cec8134c69929258dc6c3948b1b7e454c77d8c68a16f58dc6da90b72846361c8a989491df6522c634d3a9139e31046345423a84640c486986f504de490c80a9611216e3f1ca4583bd1f4e58dc6da90691d3a12bc6f28ddf2b3a496c85b8fc729160ef46bd96371b6a4a8c62087f91d09496e83e92ff2182408aa11ce6b26964a44b138fc7216e522c1de8d7b2c6e36d46f58de920ca41aca549069086e3a742579423227a09bc921959d24b616cc2518e4d20fa56a48785423877a4d5cb1b5015ac223e9caa290312c4e551c79e90149f8f4f7485b96111f4e3444b1b8db51bd637a4832906b20d2373c6e58d7b0f460ef47e394231f122194620915d205e4cac7df86df00f2459c85b8de91bd64194aea85b320a5459e72695a91dda49dc7b39166a8cf35eca3350b7ac223e9c73594a9216e361ca4596111f4e37ac6f4906520d645dc921919520b65204abc85cb0e4645dc921919520b6361ca4591532c6e36d48348a331d3a12bc6e68dcf2b3a3fe47b7917921ae03247db9430a16f09bc37a90d32062456ca408f3d29fe39ac86990311ab232bc6c3948b2c223e9c6f58de920ca41ac8348bd52c6e42dc81290152a8e33bc952962726da4fa476a95f8a90b454cb1b8b5f1dfe47bc9f2858f290a392a80acd872916454c79696371b6a3c047909015001a3ebc8ae90a52c7648449ae8ae111c64c2280ad6371e42361ca458f2d1b6a4054ac6515b9b0e522c79696371b6a55a4b198f27139e3bec89e952d28d656348ad916aa2f31c8c8348a331ff234446f28ddf218201bc81191791de63f4aacecd872916454cb1b8dcd1b963db43fc959cac2358dc6da8deb1bd24194835906914663c0474e84af1b9e339484296111e5a361c8a9948b27da361ca459153210a58dc6da8dcf1b960ef480983191f561fe474253eda90255e49f6826f2486543486b888f0f5245b48d685cb1f1233742698fc1080654529f6cd87291639aca5496371aae1bd486990312ad258cc96d913caad355a47355611ac6e551481896112a8e4fb4b1389cf1af637ac6f4906520d64a946da90cd1b1a54e2866cefb0b964334341947eac235844b1b8f211b6a072c8b5800d22ba4f743fc902cac23522cae6d6371e4235e46da87f92b9a1184341961122d54c1e770936cac6b2f94af351539b0e35e4a4551359d6e44d2a93d4812ba25622ae7cd792c6e36fc79389cf2b9e500292dd6371b7e496aacece8522833e7c8c8550d90425432a92d3f721a6416ca925637ac6e361ca4555ab94be41f2979c1d3235553ae70581951ce54f766c3948aa7db361ca4556378b9658dc9f693dd29d635ec979963727da4f7479e8dc71d0a00548418c411f7e37346e595ab228246443e78aab1eda525c6738edd29fe37ac6f28dcf1b96382c54e959d20625264aa290b9208653d443a8199067a53cca9391531f423a24868954d054956766f58de92c665224a438fa120d241947c48e4d005a53caa75d62729d640c2b13ce6b2696589c94852f39b724bca9f6d0db2c6e37a49f68e4f2b3a39ac74a962726964a447a89635260e5202aced0db29ae37ac6f4906520d64a94677906914662f540cc8de51bbe3b749b6959d23263b347388d0f234246ac5cc8fa72182090c8118ef324ed56766f28ddf2b393b36677906917aa4a949b68a331f0a3b346a7962d1f4d4fb66f490db20ca41a4a6b8f3d1bd6) (ReplayFast.packedGroup 6 0x379480789af269635646c58d8925ea2a7c6e794870332395c7358c0328aa278c76e8ce72916379480789af195e294c9b693d52b923cac1d58f3d2801373eafb95d7218a451c83b5597a90e395ca079043233212bc82491112205410e72b948b1bca387c7129104a35f356462c4e6b8332395ca458e6b2b9e46bc0cc8e570c3650b46f290c51c4a562482193392b2e41dc6e793b3271241942848dcaa767066472b8de5235e50b430d8f81281e314c6288edd19ce32fc80789af265a064c774936d1a7629bc9d9925f1d5e4a8469c8ff09cd7573c6298c511dba339c65f81991cae403c4d7940f265a2aec7748fa7274231fc9358cdd1a2e34546888e6b21ee41dc70f8e1d2302562485c90231e6e551cae78edd19ce403c4d79181033215ec1af936d267257244db855f0b66574aaa3d25f05a24ce4831855f2a8e4e62a45d5cf19fa404e6f59475ab1251d48324dcb979e38f2acbc199235e50b430d8e571bca3e0497490812b2e49ba821cc5318a23b746738199281e4cb4a66835f05a2497a6e7c199281e314c628932d1b9e521c0cc91af285a186c72b8de51f024314712904320ca565c9c48509281e46642579049209e1bd486990312696403c4d783a51f264a44aa29173071e16cc5e78d792b01373e64f925eab2f344c6298c511dba32fc0cc940f1fe1410e974926e9bcb379485c542d9c36387486290b8a35f573c76e900f135e0664a078e570c362aec6908d271aae396cab391af20ee379485c8f812272387cac4942d267137966f38de320c950b60cc85b3179e0d6cae9563391da17a44f78dc12b96456e7ec90009d3334949b48e572331465667a8cfb0be5416e83894999a4a34a4a6554b18a5a303c97d55279eca297c6b2834d1ca555a68818c5919d20e447728e89074a4bba897c6fd225d436e9418fbf1eb2265a9a0ca85068e4d02a2eccf719ea46ea9f1d3e31bc2378ca6b945d19fa39349fb9198a9af573c6f18de11bb2408c7408f872b11551e4ff877726a937a66db8de11bc614b4b188e09037e489a73ad1732a860e941438e749aef303c1c7930c9fe333847a88ff0994f334c6668ca6ab3f327cacf518b9ea23dc48c54e979b6e0b9c74b5421917250829bccf6b26f151668478d2528b13a1e1668db91d0d45be7a08f7122dd55466dd83f92aa150d66768689286948ee7518c03247556566709594a5df3a8c977549b9936526a9e2cd1f27894e4e75c9392a78f32249e353b39a3e4eca9e0cd1f27814e8e68f93a2a77332249dc53ab9b064eaa73fcd831cfd3d667018d771eb1322e67c8d1d19153aa668e8cf91d5155f69f18e4f267541969f190652675563e7278708ab1341943845531a1a654c2ac0cdb92b014e1e1fc9386a22b3d1c88a511f9e8e447a7dccf6b1f7144a64649128a9233714a485443a8863e9a980cdb526014e567979394a32f11bc8cb55a79ed6569aa3fcd7928fd3f8e3718fe2a08f020c82354679b72519aadcc7e52b7154261de9508aab33cccaac500b8b96402a749cdbb1d2543ee77d90faa8cb35f4a3253ad9c2636349d6556b9b7e55aaa8dcc7b2a353a2e2be8e8aaa77370ca9d55059b1a54128ffcd7b23fd4ae63d492b8a97f3394a5f506f9eae41baa46cdc3218d553e1eb954ea91336d4a9e55cb9b82572ab06ca652c1955fe232957ea89f36d4a27542f9a1e50ba7e7cdbf1f9d34ee6708d3aa297147c8a555c1ab822132ac6cdbd2b1950666de9418abc736dcaf15601919258029ead48927a94f9e6de93e6a913522462c5439a20650e2aa2d103293538f6a4387cf12b6388c7128e3d1b56381c19492290d7e2a7c946904b2a8938f6a438f2b0f9e256c7118e252c4e38f48968dbb2919551635091569c7b256c1418215245638f48ab562792b62eec350922b200e455a9a1d343247d42fe6c08d83217d511e77d84d3288d38aeb178e2b1d01527eae78ddd1bc6527a6f5d5cf1bb63784a4f5453ac5e1c24a2990c11f1237848324e6bab9e186c8348f810e1242e46ee9022a9ff186ca079098a7c743d4ae7d4872ac5453634696349aaf3b840f08e5aac6f0d7c0da93dda6864a42a44d29119264d0e6c39342a8f736d478d947aa90f361ca43948927ba35ecb1b8d57229a3c9c4e78f7d2286219400a92bb1d3e0be477d95cf27c63dfa8a6d14d290e53fc7358deb2c4e40c4aa2958f2b115516aa2957d06be4d0c9484deba29a521c6f58de926ce551c81894d721b655a4a939064a29b521cb1b93dd1b7e4534a58958ca90f521c7358deb1bd2393c83b949921b63e1c818905b29524654921826f1d32456c6f494871c9e436cb19954720ee37aca16948927ba35ecb1b8dbf1bca410c6a0958d001a45743fc8e84ac6752648188de9290e393ca4493dd1af658dc6df8de52c4e58ccacb90429d3337aca4390771f0e37a472790db20b64654921826f1cd652a4a4c903127ba58dc6f28e991bd2521c727942d20ee5224b1b93dd1b7e37ac6f28dcf1b96404c7d39499206237a4a438e4f21b6522a809d0431a82563480992fd00193a6689e96272c66273c74c9042a9134f74a4396371bd2355c1de87e51c9e526486d9489206258ccab495471df6357438192db1f4d55166f2904329025512a4cd499290e37ac6f48e4f20ee436caa450b7865258c2a43cf3d2c6e521c6da90b729ae3e9ca4c90311b9e)) (q (ReplayFast.packedGroup 6 0x365496b8de5218a56244ad94cd25e20d7c2b2933924020eac87c832920ca1a848ab886d214a4014a27922920be24947b152f1ab9e521c0cc8d95299a395ca458de5218a403c4d7940f15764fe464f92b71cd63fc48219199095e412482786f521a64b5c818934b2b125374ab3933925e2521cae781992086395cac48abb2916503c95b900f135e4fe4a6e956726723384537936b1b2a37948628e6b1fe246642579049209e1bd48698e23292a0eac8329487299a256c72b940f208646642579049209e1bd4a458de50c361a845dd915710da195c8529005200e36ac91489252a624d247c78f912ab2300a978d2f1290e573c0cc90431cae562455d948b281e403c4d793f929ba559c99c8ce114de4dac6ca94cd1bca43144ad9199095e412482786f500ee186c1d590f906524194350915710da4294802953124524d247ae89251f22523c8b952f1a52239ec9a4954520be37047fa900d0742451a93cd0772102343c93c4f63a6923e448b95201a0624d2c9488e7b22e64d24aa28d791d0e417aaaccc7922e55256a43903126964a4473d93d5269231e4aa2905f1fbe45caa66d0431cae14248325461a8c24d22803cdbb244d33467628d3326d936569fc8ce10332395ca45940f157643dc6f2900f135e186c97481931dd2572489c8d3b1dc23bb46ca93b926da32bc95b8ca519524a84668927ca56f521c0cc8e57281e410c8cc84af2092413c37a90d32062565c55d91af25694fe6ae78ff10332395ca45940f157643dc6f2942d2086466425795892b2e403c30d92e91dd23e9c9d08d1727f2490c95b95cf0332395ca45940f1576410cac49007299a559c2d99338a99b066472b948b281e2aec87b8fa727f2490c8039043233212bc974914b0d9a41f295bd5c922724adc7708eed20fa5334a4a93391ece254c0529559240218049d3926ea403573c0cc8e57281e410c8cc84af248641f4ac493392ab2128c9968abf00ca480455e834d1ec61eb497891cb153e3db476590231c1e3cec8a7877302b2427a765cf6d0332395ca458de5201e3adc545926b20ee336c70590631ce5556625181991cae410ca458de5265a2afc974900f23e641949378f6d15163adc83b926b032a0d34705906319b639cc54f908325e2164c8e65007a90e066472b8e6b1fe2522ca079043233212bc824904f0dea434c96b8abb21ee3e9c68b90312696565c6f292e91ea2401c7c892912692417c6da955920ee420476580a5235e329a803d4870332395ca078fa7208646642579049209e1bd4869900718fe587a803c1991cae522ca078abb21ee3e9c68b900f2b2e4e840c98ee9200e336c7f48eb52c3d401ea4381991cae39ac7f892d7291637948628e232086401c76590771c16256c1298329244e0e8435f8a9f201a412ca2791c31e664a32653cca71d8a49f2765d5cf27f2490c0cc8e572916503c55d90f71f4e345c80795972742379486290432b12466425792e903263ba467790811fd2452c7658eb720fa53348119339183a0dac85550078332395ca45940f157643dc7d38d17201e565c9d08ff11cd6064c774905f269239ecaac907719de3fa475a961f98065512aacd5cf1f4e066472b948b281e2aec87b8de5218a410cac48e0b12b60ca4aac90231de64194a66961f2c5155663149559200e489a96bcf2b1e52322673d905f26914fe6a4381991cae522ca078abb21ee3e9c68b900f2b2e4e847f88e6b1dd2356c7f990b3295255747528e212a863ad463f8e8324d633b4a9991729fe3573c0cc8e572916503c55d90f7208656247578ff11de64ecc8114ff1993e521c0cc95971cae503c8219199095e412480789af265a3fc47c993f89fe3573ca4381991cae403c4d78edf29163794aeb9077281e2aec87b90c520865624acb9199095e064c7748fa7299a4ce47f8936b26e63324ae48c89256a4b5c7568eab18064594921907d1112373a96bc193191226dc0cc8e571c16410c99692a12746192c96b94870332395ca079043233212bc99687371eca22248df8ead1d5641f4601924322c94b5eb1490649d5f521c0cc95971cae503c8219199095e41249968a5316ca4fe692f93f918b132266428c89254146be64991ae9fe33ba40c98edf1fe23abc0cc95971cae522ca0792d725d22aec9378eb72542321495a8cb5197a096c62d95cf0332410c72b95892916503c55d90f71f4e533499c900f135e3b7c6f295d720ee431495895c90b66066472b89b71c16410cb149064a563521cae781991cae522c6278c0322ca490c55d900f135e3b7c6f295d720ee410cac4940f21ee3e9ca669339218a4664257932d157e4acc95892ab0c364ba48a58ea920fa34e4a438f651cae522c6278c0322ca490ca0790432332379430d9063136e19d46e79139049645ec13d922328aa1b7a69ccc6f094648cc6e7913926ee46ca62dc72b18b53fc60cc9597281e4cb455d8c892746096c95a4eaf9d6a3aac95054cd9a2e066472b948b1bca4ba4a6087c924f9373e4db8e0b2086395c83296298a12589a735ce6b18065514a4395cf0332395ca45940f208646642579049209e1bd486990311dba339cac48de52c52521c0cc8e572086503c8cc84af2092413c37a90d32062373ab14d3392c5253326e5c2db1e623cac1d58df2a767410c72b8dd920c9373ea4381991cae39ac6018edd2916) (ReplayFast.packedGroup 6 0x4806a438ec11a4234a47d38e572b2e53fc83b84af1a22412482786f521a640c464f91af193a497c92e8705279646b452b92e29a8b314c6288d2906be0b4492e5567a0ee575cac750cf9e0637746ed8865046a4b347978f37219d3206a43886f086a4a248878d75217e4a1a757cd592a8939ae99695d79a4e348470f8de71f114cb6a438d292b1e58bc2579049209d49e66018d592a894e869d0926a9fe33ba40cc8193201e395c4d7948b1bca565c7f892791f4e4e8499695d7290e573c99681991cae522c6f28ff11a624414708940f208646642579049209e1bd48698e6b2b12403c4d78abb1d5e32047bb95672b92351499c8f310abe48044db93af2b6a1afca5c4c818332395ca458de50c363204ae78eaf265a49e47d38ff10332410c72b9589201e26bca769339292a3b4466794870332395ca458de51a6244144648f311c2238748218cdb256e135c3819601273a1afc32b9353244e47146fb92f8a56f336c0cc8e5729163794698910511923cc480789691ce644a435f8f65275e3d9ca288c9f256d333e9b7857b193e4adaa4acff1265a403c4d793730af6327c95b4c81a2724cb47f8900f135e3b849b9857b193e4adaaebd07719de420468895d726de3b042bd8fe919024adaadfd47b1ff953b6a4381991cae522c6f28ff11a6244144648eaf265a3844a079043233212bc824904f0dea434c735900f135e157c90089b72c023b7c35f93712973336c7394eafa65a066472b948b1bca3fc480789af0c365334ae491391dc24dcc2bd8c9f256d4cb6ae781991cae522c6f28ff11a62441493c8e111f4e410cac4932d157e403c4d7861b25d2064c55d8ee91d5e52e499c855f29da3db4adf900f0332565c93c93a11f4e395ca458de501464ba40c98ee919de420468891ab14ae5252adfd07715d253344db95c922723b84adf8d4b17564db49dc926f199e332477793a72542112461e8ca5241553b6ae781992086395cac494b92672403cacb927927423e9ca458de51fe234c488292e903263ba4a768c8122c22ba483b8cef1a223fa475b926ea2c3573c93c8fa729da32040cc8e57291637948218ff11a624414ac494b92672157c7089161290e573ca768ca524f23e9c6408c8f0332186c72b948b1bca39aca079043233212bc824904f0dea434c7f88d31220a3abcac494b92672480489c8ee12b92157c807959727424cb455f81931dd23b4c79b90231d6e34549508fe9274633bc5d59077239646cc4db8ecb1eca3eea8b0d3af27321afc8b095cf0332395ca458de51fe234c488292791c22403cacb93a11f4e410cac481931dd226dc26b907726aa33bc6888e09204545868b0900f0332565c93c93a11f4e395ca4592e903263ba46778d112929458683b8dbb1ce556fe8e591631da63d94adf5495a4de382675b8fe8a9db573ca4381990c36395ca458de51cd6503c8219199095e412482786f521a63fc469891051d5e5624a5c9339240244e477095c90abe384480789af256e32bc2b2936d19b633bc83b8ae9136e39cc1d086bf200a40349d786df1e1e47744d094eca9730d7c16892b6a4034b5c7988e1105b6157caff886f13da195c8e291c30756277473d934920be513ca3d90d8a4f3521cae781991cae522c6f28ff11a624414a079043233212bc824904f0dea434c7359589201e26bc30d8abb1aae44e493c956721024ce483b8c9f256e3e4c96b92010aca0d6ca5c5201ab9e521c0cc8e571cd6186ca458de51fe2403c4d78d572272503c8219199095e412482786f521a6327c95b8f9325ae49e48409077299a562455d956726723ddc69891051e6201dc90095cf0332395ca458de51fe234c48829279210241dc70490432b122aeca07956726723ddc30d900f135e355c89c8f310cae0d6c9d75201a3860eac9008e091c3a39eca4a934906b6523c82f95ff1eba37048b05279a4f2521cae78ce11fe2051c80789af26de396c76f8ed10332395ca458de51a62441430d8d5722723cc4a079043233212bc824904f0dea434c735958901464ba41af8cb10aca4ce416d8f8f09524a047b98d951eda4684686926e9f1f41dc1ad94b8a4f3327c95b4d95a38a21b400390a5207653b41d593f9a90e3beca2a95bb280153b6818934b252239ec8b9934929da5512a5cd48705b63cc472b940f208646642579049209e1bd486994cd240258041d594b89fe3521cae781991cae522ca079043233212bc824904f0dea434c73595891bca403c4d78abb218a43dc7f893f91b2a4b5c93c8f671a6e34ec7c781991cae522ca078abb21ee49e469e8d3727f233846f2900f135e064c7748ca9290e573c9fc900f135e066472b948b281e2aec87b92791a6e34ec69e8e6b1fe2410c8cc84af2092413c37a90d31b2a4b5c6708de5218a40c49a59589014629bca6e8fd10aca4ce4a73948706d63d9c82786f507564bc47b691ab1eba4de2a73d2911cf645cc9a495451af23a1c82f4ca9a56e32a4655936f2bae3b04a734f8fa0ee256ca668c9f256e53741af856524024ce41d592f1a5e245ccaa28d791172583a978d48721a63e449a4902520be3ff40a8915710da001ca2a903b15b6500293cd3f919c2066472b948b281e2aec87b8de5201e26bc9968c9f256e29bc6689279290e573c64f92b70332395ca45940f208646642579049209e1bd48698e6b1fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171439392f123b64dbc7e18b0d1ba24612a64d1731b7225bc37e85cb225e310400a82351f563a7c84190412992005484188651f6a333c25785cb18b61bf44b78e5729163794a608fa719c2490c6018c532b2e410ca078eab1dbe06d4aad818d076e26bc96c92ad255e4ad4998931b2652440453793bd290e08d48208c410b9636e47d38e57291637947058dcf20fe3db490790c4a77b41dc95c90d702ba4ef49218ccf095e3e9cacb92ad22024abc95c90d71cae522c6f2940f1eda483c86290f7143a343c90c91a11ed22644311957724c94ef68e88f65237e4ef483254c998d239ec7b384d316be44147c0907d1c463bd4a6491391dc2297ca6a90771c1641faa6acd0f1a72535493d5577944245eab0cc825291d42ae7c8917312de31a2801c9af26523b848f98eef20a131a67c88e7b21f645caa2cc5c525320634955899f28b14b1672b948b1bca530462d8c0318a63e9cacb940f112e4b1496c92a0aa033beca8091daa7674eccae794871cae361ca458fe1204a4464a548ccf095e35f49218c5b18063e9c82195891bca565ca07861b20ca408c6f1838f181e31a462d94a92486300c8018c5b1806314c8555003a2e636e44b79003290e573c2e58d7d0dfa44ec00a90831d3e3eac6208e57208641946f195892046300c66784af2916379430d90fb2436511ca648f67129241f47c09139267208c477b8d1318320e449e4927aa0072ec4aae4c699d4a36d497885e9200240347e18dcd22e6338c63c8c692aba3c9ca5a933923ee3744a478815112e4ab496e9101200657cc8b087cf20ee44e4686958b1a7246aa6e8ce571eba20948b0907698d3316c60194a9133645ca6e6d48718b617a46da904312de5042a26cdb515b651327cecf9d2bf54d5e2f49000a317051c8c55461a90e333c2579049209e1bd476f8ed528c239eaa7cce110eee53e2aedc1951c160ca48cd4c7d9f4e33847748c5b1806055c0ee91a11d6a314cacb940f0f122d9c95a8c7d1fd1454eaaa8c5b1aba36d47948ff5201a0e8472b9043244e14b483255559cae522caaa8de4a2533b2c8f952d58bbe4b5271ed487299a395ca458ccf095e412482786f521a6379473d92d70f9e38f48949104a14316cc850526b832a395c82190051d26419294acfa719ca414475b8ef31a264ed405192951dd63e9c23291ab23424a7430a8389133e49ac6339380a41f395ca458de50c3641447d69139299a41dc2548d0d0c4a46827d6c0af161e3bbc8f94ff79e063fdaaa4ce0b194a446aa40cf6d1cae522c6f2861b197a41dc7058ca522363c9489c839120a14b6e72b948b1bca1e443889104a6a3383c79993509abb410c72b8b1320c9446e6db83291cc6446c9134ff790be3fdc6c1cd7f1b064a2aae9d00d24a54bf66868eef2342472c99480a2a60b4c1497e828110ee1d647ac509f832a3a4aa0acd871e463becaf1941498b7521c66784af2092413c37a90d318b653b484f886f1b16362494355479c1e3cec9a64d399516414262dd487199e12bc824904f0dea434c81895b51e7a42aca438ccf095e412482786f521a640c49a5923f1b16362474192f5279e005462d52b1a5da4e9a62dcdb923fd32f62ca90509b9f08d482085cb1cae410c7499064a157521c66784af2092413c37a90d320624d2c91f9597074a0a1c97752b7a90e333c2579049209e1bd48699031269648fcacb8aa1256d329e63292eea31734348c5509fa5e236d484f8b031e7a400284fce5720864192905d4872415453e9a495599f225512978d0431cae539e0f1906499530c248324d95a90e333c2579049209e1bd48699031269648fcacb86c30f8e4bba7c7d5cf2086395cac4948b1bca3ddca6095c921024ce483b8dbb1c1626dca668e729c134f3c74152a186be53729dcd3b925414d569da88a09f77395ca458de50c363db4a66913923e63b2e7779050a747521c6ad8ff3230643fa647d1ab1a1a41428b0ca9f2086395c7499064a417362c6c492d0aaab2324aaa4ca59ee2395ca458de50162487a8fbc94f2161333e8218cce9b1f0e44a4f4d91a90e36446c78c55221e386470a83f507fa12148fb53539bc6379cabe4e2ba8ea38aa809d0132b9d51d6ae78deb1f0e51d2828d5cf1bd6395c9d99589204534aea438d2b19fa434c7159050a56f2ec49774ccf9cae503c8cc5495a6923e4473d899b22e553b682f93491f2255129ead34b27a952e69489544ab6b324c7575051a0a21bd263bcd7906b63ee48ee8f150dbe226c9d7915d1b563a1285cc84d291642e2a13d4272b9d3d0e7c38e6b1d015286a5095ce98af521c8274f87909a34946948f871c3a388ca654e6b909a4304b178f871c3a388c82d4cd7a0ee563c7c3962ea65b521c85994a91c4148066938d3129ff395c8828de49be3521c4db8e0b1c3e3874574855f273240149858e731be2557aafbd36f290e353c2bd8d211f4e3ba4afb8bd5076e395cacb94ff266241dc2578d11235a412452b904f29b21bd475a90d3206249e2afbcd4f0d3215ec77495f723023b049008c9f290e28cc6948fa7265a3e9c66b8c7f14ae46b483b92792062434c73586f4a65b4cb468891a124ce58e47b693bf24ba314c62b8f43180601ec93c924b20623a54845947b22fd4cb6ae78d291f4e41dcaeb958f265a55f437a8dd921a6408c818913524f231dc9df8c5324b9) (q (ReplayFast.packedGroup 6 0x460c8b98d7b12de36e48a990b31fc2409488c93491f4e45c480f8ff1208656246f294c91d4a3cf49549487277242cc7f0902518b6300c8c1917329923a946dc934912922ec485552a9a67253041af92a1031a0edc97592a9266e030c6ca8c5b1806314c95b4d95a47a42ac77d8f672422005474f952920322c6c8768cbd1b2a395ca458de50c363d94a0090751e563d1489c87a71cc136568d291b906ae3d7445155759dfe04a4a3f54c9ab9e395c62d90432b121c9c16694c9290e4ee462d9533247a0b3472b948b1af625bc6dc8de50c3655d40579139287a3f0c00a85cb227555d6a4393b922e2395ca458de52982361c8598fe1204a44647d38c5b2a6648f47c992eb018626bc98d8a531dbe0b346bd896f1b7246fc3258cb72032470478d8f5d2aea3f3aa64d509267136769d5928aa2a7521c9dc90b318b6300c28d8ea52306454c6ce94c918b6300c6298d94a99345cc7e580f52479454ea4393b92166316c60191711f4e338428d8ea51b6a1c9c72b948b1fc240949a48de522a603d46015153a47a42aca80944b1b625724840915320ed4ee6a438ccf095e41248279243276644f49dc94871f4e338466784af2092490c6c38c5b1cae522c6f295972086186ca6094c9269239f41af94dd031a0edc95692af2662440495c94872b9e395ca458de529823e9c66784af2092361ca648e7d06be53744d79329269235f49218c5b209e1bd482195890c36065470592c518b6300c72b948b199e12bc6f2861b09a62d7c7c0907d1d623194a2c52c5a58a333c2578e0b032a36ec6be924318b6300c8218e572b12522c6f28d2f220a0ca48b095cf1c1606546dd8eb128b23d4c1188877204623ec4ff94c2a2c341f41a6887711f64104aed88ed20c94b167c092c520fa4584a438e0b1b76395ca458de52982333c2579049209e1bd430d831911f640348209531299a410c72b8a5f1f763a4c83254cda2725334aaa8e72a2c321dc3bb906520460e3c4768ef71d264584a5886bf1f863dccb009531277a44e295cd0772572435c0ae92811a5e343c88292d9241e0edc6878fa719c23ba462d8c031d6a0e246308cd8a41f468469c913920ca1a8490752819cae522c6f294c11f4e0d7ca6e83b726624bac0c68a6f19c2503c87b877f09524a047b990f91eda46846869050a1f3316c0ae90431cae483c83253b9ab9e410c72b958926724ee489095cf1cae410cac4933927723af483b8f6d1f4e338464f948b1bca186c89c95c91dc243e46ec90231a1a462ca168c7d0c36395ca458de522723bbcae483b70b8a400ca0d919f253628b49be4c7da6da29bc63e50f99cae410c8325265917245ca890c73d20c93af68218e5711da41929dcd5cf157a25247748d7d18b6300c75a8fa7199e12bc8218e572b12522c6f2861b27722af44a48fa719c235f46c38c9f18b6300c72b948b1bca410c30d8ebd22424d2488c8f9114de499472b8c9f1afa252489093491f22361c88c948b1bca420455e8fa719c2316c66784af2086186c7b784a9111e431486b906521f20bbc0ae8a99181e48640e882f31d223eac97d86df225e2e3c71a86a1244645cca9791391eca1594a308d3920064dc2932d265227216cc6e88e7b133645ccac0838f20c94ee683b8dbb1c16418c93591611ce6209c35f828325063efc7da88770d7a1ddc1a68f5920ca408c83e82ef02ba1d6ca588eb11dee486471f848f220a4314aff9139270a3b846ab8f4d031a4ee42e24dd18b6606c479593fc9b9b29bc6708f9326da39ec76881b127f94486a438abd1d7a395ca458de52102316c7d38ccf095e412482786f52086186c8129121290e409472b948b1bca42047d38ce11dd2316c6018eb518a6333c2579049209e1bd486990312b2e503c0ab814708ee29bc8628ffd256a356463e8e2307fa49a465e8c7920be37348b95121a2423dbc254888f218a435c83282ef02ba2a64607921905e63a4497d86df171e38d435092231ffa44e47b28d3b1a72400a890d4871cae522c6f290811f4e338466784af2092413c37a90d30c36499489c912118b651048068dd0a243417c76e8cbd22413af6ae790431cae5624a458de50c3633746878d0d1f023af48114dd18a522af48218e570b66432483252659cae522c6f290811dc234e4890d36d2242468296cd4871f4e33847f88ccf095e412482786f521a63db497891a120be0c0476e91929d7b1ddc79b8ebd10ed483ea4395cf18b6395ca458ccf095e412482786f521a6410cac48de50c36376460786472046494c686900d234232f469c905f288244e29deca5f23654b166be8eff069a3ce49829340a993521c72b948b1bca530466784af1afa490c64f8c5b2086186c7c894c9290e327c9628d8718b6300c7d38e57199e12bc824904f0dea434c63c85ed074a4ef462d899b18054ef69de8db51b76417c83b961922314ef62f68c5b18060e9463c8c9f258a3e9c72b948b1bca410c30d8e7b277a523c7ae882520ee38f489c920f181e4192907cc5b199e12bc5c690d702ba0bbc72b882520ee382c0d89043241e395ca458de529823e9c2f694dd25b2059c5378c5b0ab620c493290031e8a3db497b8dd0a41f45ec5fa904720c94ef6a4385ed18b6300c1d28c79193e4b1472b948b1bca53047d38ce11b0e314c66784af2092413c37a90d32b2e503c88c929f20be) (ReplayFast.packedGroup 6 0x460aa87d4872a1d45d6a439174a927521ca4955f3a90e57ca91ed487247951b6a43946ca8ab521ca2a501ba036573a968d48725a14bd6a4392f498ab521c62a5339a672573a827d487209d4946a439250a25b521c896528da90e4a32985d48726154be6a4392f89bdb521c6f6524ba90e492a811d0232b9d3be6a438ef8a50f521c94350b3a90e42ca8b8d48722e157768559544aa7f31fc6328fe91d924f228a7d025229d4bf670893aea56f573ca4392b72086395cac492fd267254fc66784af2bba54fc62d8c0317624ee2aeed43b1afa2524aee53b9a90e4ee462d92b72a7e355466784af2092413c37a90d320624d2c9488e74a773573c9dc8db72086395cac492fd267253440e5936318723a7c96a8c5aa56f573c8218e572b124bf499c93b918b625bca688db71f4e522c6f28d7b077a485411a8faf291a4d8c7858f0d0c1218749ca9104a5fb54fc62d8c0318a64bf480792b7276654fc9dc8c5b1cae3db465e9077194a5522ac5cfe11aa7409485852fd9cae4ecca9f93b918b64bf47b68cbd20ee3294aa452fdaa7e316c6018c53256e395c9d98c5b25fa573c0c98abb0146395ca4593b31af63e9ca9f8cdf277236dc62d8d53208656246f2940f0c36562c94a8c8f1f0243dc7ae8e11095244bc8d088651882343495f8fbf2046134caef52fda0ee1bf49d993b9194a316c4b78ebd22dd55264b786fd22dd4ade95b954926924094a438fa718b654fc8768ccf095e41249d98d7b2772413c37a8ffd1e7a328aaa4ce5729164ecc6bd8c5b12de3d049dc8db71bca39ec63488b909a654ec3049104a767521c9d98fa72a7e4ee462d8e572916333c2579049209e1bd46f2861b2a923e449a48efb204a4bf4006885f200a511c8828f81290236349dc953f2902395c0c9900f252a41dc0ca91489b1b43b479e8f9eaa9354fc62d8d551ce93e7e88b8ffca767521ca9f8c5b1aaa333c2579049209e1bd4869903126964ecca9f8c5b1762300a9d9d2911ce9534672b948b29a23792a9fd487277254fc66784af20923c849d98ca1209e1bd4869905f216154fea43953f001a42949d98ca1277236dc62d8ccf095e412482786f521a63cf46cb905f216154fe9dc93b3039636dc8b553b3a90e573c9dc8e57199e12bc824904f0dea434c8219589276642cca9f93b91b6e316c79087271f3e429479e935c9f3f521cae78ccf095e41249dc8c5b18063e9c72b948b209e1bd486990312696410cac48de50c360034abd95051f3e4ce4aa4948718b6333c2579049276642cc9dc957b1806413c37a90d32062584c7c88d59269240947908f011afa36246c58d8d2092413c37a94a7247e36dc6e492431d56314c7d3956313363e0c741953d10de3f0cacd8c392c063b643258c65267641a4ae38f5f025e4a8c8b59133218e41f430e928919ba38447078e0b251e378c72793471dee4304a1b909126714d1e86090229ebf36dca9e8fc3187237247808d7d10de566c92190692b8e0acc8df8f5f268e3d946db953d1f8630e480680071b923c046be886f2b363c846c68cdd1c22507478a8eff226641f4947836928663854a718f6d23d93d7e6db953d1f8630e443793471b6e54f47e18c3910de3e8c9428f211b12490cab18e111c1e507477f8d9b2266431c7af907d207e0da4848901aa67736dca9e8fc3187221bc9a38db72a7a3f0c61c8dc91e0235f4437959b1e423634ab190f51c2244cc99d8de3251d580e2f493e11ff95526a03929122e6338c63c894f2a923ddc65292db20ee44e44128d392c06523aaa4c00d2b1a4ee2a9fd05f1cee4d2488c8f912a7e4ce4aa49487199e12bc8248d7d24864ee46db8c5b18063e9c82786f51cae522c6f2861b1d56584c097896f2a3e316c4b793b91afa36dc006915d1e7a4842a8fd5e32a3e3ff47868ed11e4a192c4b69139015e46fc28288e726364aac8c7929912d2435c410921518824a8c9d4907d1ece134c77891b71f02322c60c9456aa3f521c0978c5b18063aac9dc8db71f4e333c2579049209e1bd472b948b1bca186ca8f90c722d644cc83b8f7725b63d3c7ff90c522723b64325877f09522eac057909d237d552673d8f2325fa003461c8e9f27f21f3ca438e57199e12bc82492fd001a4ee47918c391d3e4fe47b28d7d1df6217c9d48f670c36522c6f294471f02441492192a320fa316c82786f522723064aa48edb1ffa06c4a9455499dea4ee472b94d520ee3af4aa452fda90e573c77d93b91e4636dc7d38ccf095e412482786f51cae522c82195891bca186caf18feb2a9645ac7fe8f7725b6487c88290c50c3a44e46728d3909522eac9ca8edb25fa3c0c811553f9f2235f49dc8db718b6395ca458de51292577473d961312de0ef490a8c41046a4ea47d78f0d2a7e431aaeed3b91b6e395ca458de51e463becaee93a90c12217c88285f9218d580eb018c8ea13b42742824f9fa7723c846db8e5729163e7c6f253b3a772316c6018fe11d4a409488c93b3209a3fbc43790a513c600344cd948727723c847808db71b92316c72b948b1bca48f477d8feb2a962b6ca949105275638bc9454fefa90e3a949dc8c5b2af64ecc39394a91b6e3fbcb09923ca773521c62d8c031f4e395ca458de5277242cc8b88ce122a6512c1d295c91d4a3574a20900d07423e3a8a9cc5b1806318cae794871cae522c6c38c5b2772))) (q (q (ReplayFast.packedGroup 6 0x53b4ac39280a837081467e90510fd2347c68d8ed918db31b48e453d19a5640c493c8cfd1c5612bcaa19243200634ac81893d527a204dc83e941b2b6a4d2c91f8c9525de3fbc8eb8f251e5243e28ebd0251e6a31f467e8e2b095e412482786f520a21fa468f8d1b23ae31f47dd91c328aa21b28ebd0f918b648dc7fe8f3d069a475ca3d53d1a836400c695903127aa56d49a5923f19fa38ac2579049209e1bd482882b31d5e325409792ef227e3fbc7688edf1dc63b64812905f18fa3cf443f8c5b1ffa4f447dd9359230f42948069186a837400c695903127aa56d4aa19279246b3d949218d2b20624d2c91f8cfd1c5641443b68d1b1a3a32549778205101231bc91a917aa0071f3c79e8f2b20063bec8e755eb992a156c977844520b957be77d88b9239d400e79e8c7d19fa38ac25795431e560fc498889e320da40ec0e38d7d200655149218d0320a20cf46f594472546583c92b907d1ece41a48478f331ea657bca5050039df636246c58f2b2006300c94381c71e7a473a8c3c86d25b1400e7c893491df63cac69590031f224d248128d2b206235647958cfd1c5612bc824904f0dea3d2c87c8fbb230e550c9218cfd1c5612bca9793d9298641f479a95eaa30f3e9c7838ffd1e0a461a801d05f2b0e3cf48e789e3214a5104a2a50f99a5633f471584af2092409482f90f918b531f641c873d2941462e9ec94c320f943e665f8cfd20a23ba476e9590a41f39d414383a51d45581e67e90510fd2347c68d8cad2c0d3fde67e90510fd2347c68d8cb919664672783ced719fa41443f48d1f1a362c6c4b68e5ca30f36dc7dd8dc905ce4d9461c90df230e412c96c8f071be652847078ff69e0f3c1c79988a5294237d48c652d99a0633f46f591c322ae3cc40a89256a69b31ec4a790bca3af340c67e8deb10de4294806886d0a52470c8f6906923ae37ecb1894a11c624d32a5ec6a106d6455a940d28110de4294a5e886d1e623cccb1894a106d641e2940d58728f552f66818cfd1bd621bc852886d238641a416d9630ab0f2c4c60e94a0a98733f4828833d1a3a346400885ad24615556aca8ffcaa87356c7f990b32952550c741955522e2388475a8cfd20a23ba4ac88edf2aba3b5480c87f31dba3a9456d94c30f9e36d4ac390a513c63bec8ef5555aaaa3eec85994a91c423ad4a6194bcaaab42cc7f09025269252a47108e7b2aaa42cc7f09025269239eca548e211ab63fccaa18e832af62ec47525555933645ca782c7f305ce3c14af14fbb9a0642e46938d230f221c44a65545f8fe62b6c0ea945f27cd52f68598d5b1fe652a4aa18e83299a42cca548e2122e652f46de83a51d4952f685994a91df6356c7f995431d06431c0068c39214a3a7c79e8e752979533645c90359df635e46e190c7001a30e48ae8e9f206a4842a61ccfd20a23b4479295911dd245c28b0c6290a125282a2cccfd1bd655f4ac78dd920454b1666e8e0b24ce33bc83b52b9a5aa2f547c951539c1e219462082352082451c9668ae922a54406860962e9cfb02c40df94ca9b2b35d46b89288a66f18246db9362a55327fc73954c9929235f4acf55b9ab7245ca80fcde71bc63e3e715944b9cd64192747ce8f1d623ab4a3951539e6e157c9d74fef989e4d247c8961ea13b58bc84c90e71f093a0639e88391e8652846f290651c3e389482d94991d01394686992d50332409482f90ed1ff9564e96a8bd52b253a9e76a825b1d4d54066be89492a0142a67918db71df636247968f010e4e2b6c8ed9117215239444378435214a4eec1d5800d2516431caa58e2f275942a67a390a8991745c485995051d49373e6be93491f2255143f2896f1b9e3cf489d518f8af64dca6e7cebd1b9d4aae852800d26c93d8e66784af2092413c37a90d30bd21bf47b1529fa086395c6545547811e551a837d24320fa2f3c8374f999e42398c7cc944ea76702bc8d951a9a00a4e627d6cb0f235e4adcacb940f1f5a02bc25d9329235225a464f93b3253e2754a28531b871e56027d6cee71f5a4142a8fcbcf200a41b48038df923a14ac68ab86a120c950de75b8d1119ca46aca1b845b14364ac281fcccf095e3a9485992a32b315076776929ca123437c929543799ca34441c491a0a68f333c2579049209e1bd4869903126964d1c8b98eff25224f7c7918aab03624434b0781c71b5a445c6ce5347999e12bc824928f18b640949a48e4f9b7242aa947cdc30dfa3bfc4b7947e9ebf41649024cb1a34a32c48dd55c79b86431a834d1c31c6a47b299dc35b273146be66784af2092413c37a90d3206246ba914d2291b5648aab01cc6325dd45266dc9148aa7b333c2579049209e1bd48699031269652e27f8cff11dba32f474451059cae522c6f2836b05b64412ab1d31115713d8e82f8f62a29322e44b78d7924213636794944ea9033c947315537a50a3e8ca9b55df881a370473955fd99ca57f287bc3091b8214b4913514f999e12bc8248c5b229d34fe8f98d3f236944a639a9128991f3bbc22493b4a52b44f480c53b3a3821dfc85851a9ab2e503c09791a8a5ab421495b53b9999e12bc8248f251e52316c73b51a981424ad2890d0431cae4482ae7d1a92b9d5766a4395d8a823521ca085111a90e44428b2d48722c94f669ec95ceaa27521ca8953dfa90e4f7a62dd4871ff550eea43943a9fbf521c7ef5183a90e) (ReplayFast.packedGroup 6 0x4752ac3d5871806551291acd2b19fa41440cc8f6d25563a2482f4fbb9ce648a4703852d2941561e7748d03217254dcb158ee119fa414475a8c632b214aae184840d294131f663e92ab18fa340c85c95372c563b8466d8d2b206233f48288bd51ab232bc09d8dbb28b14aae62c8db51a0642e4a9b962b1dc2336c67e8d2b20a206649558d03217254dcb158ee11dd233f48288eb518c65642955cc03200653b474480d91b76516263eccfd1c5612bc8248c5b27be31f481295591aaa36e473a4c7d9b6a39da8e4d3cb19b132be6579370aa6f54dc63191c8aab34d24aac5537a3923b0c64290032a6e33f471584af2092413c37a8fef204a31b47fe51619b12362c9434c6d99fa41443f48d1f1a3631ac63650039a5640c49a5923f19fa38ac2579049287154de8e48c851a5640c49a5923f19fa38ac25790492a6e400c8b08c7ca007400c95595371a5640c48e48eaf192a32149a5923f19fa38ac2579165248641f475892ef1fde412482786f52b0e53b4761905117aa3ddc7dd913f19ce32bca745003a00648d478f91c322ae3cccaf54c7d98c650e69779111287132be657936cab0f54dc91a8f1f23923b0c6818d2b206233f48288bd51bd6561c63e886f214a461c89b8f771f764f64757913f06be4dc467791e128b131f6ac3947aa3c323244ad9630a3cf362c843cf831d054aae80192351e3e47247598d0319fa37ac79a92ab238641a48f68347150a49541bf90871c66479aa9bd1c918c6300a801d003246a3c7c8e48eb3000e40eca9b8f3d23bd54de8e4953710da4294003900319fa38ac2578d2b0fe64594921907d1d6251b48b091e118fa001c8e48cfd1c5612bca9b90030fe64594921907d1d6251b4027917b1a5640c47578f4526222ae491a8ec320a21db45ea8d1b1a3a33ac63790591ed2156c04b915528fa435c89f8c0b1f76478a63ed459000e472467e8e2b095e54dc80187f322ca490c83e8eb128da013c8bd8d2b20623abc7a29311157248d4828876d1a36347463790591ed2156c04b947d21ae227c4ed91e2a3c351eca765161a3923b0c67e8d2b20a206647b691612b0e5164a768ceb1d1154de8e48eb3246a001c81d90031e3e195c79a9537009e4782a9bcfa3250a54dc84395998bb247aa801d0032392300cacc8eb328aa35f45af938aa5573cd491a8f1f23da51e4af5c9732941400e63191c8ab3333f471584af2b3148d68e48cfd1c5612bc91a959919fa0eac9ec8069246a3d948e48c851a5640c49a5923f1c5612bc828876d1a363474801917b20fa3ac4af59278a007472492190b32952318c7105599ab323aac7568c0320fa490c8b255999a5640c467e8e2b095e4f54aae8eb12b3242ca91ad1c9246a318c6015235830647246428d2b20624a6c7558eaf246a45928e4cd872392300c80192ab18fa3ca49114c7da55631f48e48c031d6a33f471584af2092550ca20928127be5184b0d5441aa864aac63e91c9200639ec9a4944121f151866018ff51b7e4bde4cd9172aa8733f471584af2a86490c80191c925564bdc7bb90a5226e4f64a30907d254621bab0dd2ab200647249118c02a8c3300c67e8e2b095e412482794c31f4e518462d913d204a5574b0d872726923e4473d961312de55aab0dcbb11ced5186695903119fa41445ea955b2542501a89bcd0319fa37ac1b582db24a94bde97b90032392300c955922318fa340c85c8d271a463cc47998f8129423e144f791370d424724806838f28c14bde63e8d0319fa37ac97b886f214a506c4369255238a1a849a894a0a5ef400c8e48c032556488c63e9543248633f471584af25ee3fd4aab8dab29421ddcb0d85b30d9a462a97bd2ab18fa4724601900319fa38ac25790491f4e510487c9349223239ec95c8c5b176239daa30c20324a5488e75a8cfd1c5612bc82490f9269239ec9408c5b176239daa0dc4d325f94aae8e48fbb2556506c852800d2b194aae7dd8f252392300c8018d2b25563eec79291c91806400c69590312696488c8ae91c920064f42911c00d17620e9494895c722e54aae82f93491f2239ec95582351f5e571c4cd9172a557400c695905f269239ec7c891c91b6e300c4cd91730b9635e46af52d99af2328a9e8cc031a5640c49a58bb1074a4a448b98d791b86172c6af541b9e4a561c6de8ff4a3933a44801929b2392506c75a928127a23c7c63e913f1f764b64b0e51c9a8363ad49408cfd1c5612bc824904f0dea34ac81890510fd2347c68d902518b63ff47928fbb1db23abc325919d23923cf45d88f4f1e9253b47f28dbd25553a469a48f912a894a6e69590312696467e9489544a3af1e0c97e561d9b6e587296ccf1f1872437c82592d8a50333f48288ee91dbe564289fccfd1c5612bc82493df2a894f46a0d9543248633f471584af20a20cf468e8d191eca1b3483e8c6521d1506e69590312b6a400c9a5923f19fa38ac257904927aa3abc64a92ef1fde4094a0d8a5318b634ac9e88fbb2b1a515400653d1954253b2a0dcd2b206256d49a5923f1d5e32549778fef204a33f471584af2092413c37a900327aa506c7fe93d128fa44fc76f8ee318b653b47dd8dbd2b0e3c7c79e93590b66461a89fcd031a5640c4ada934b247e3abc64a92ef1fde409467e8e2b095e412482786f520064f54a0d8ffd1e3e4f44a3e9051056637ac89f8f651542)) (q (ReplayFast.packedGroup 6 0x3b6c7fe8be527c1389eac38dbd24863c8c68190b92a6e58ac67e8e2b095e297c713907ca9fb340c85c95372c5633f482884371a36346477280d923954ece68190b92a6e58ac67e9051086e346c68c8ee7276542f663d90bca447340c85c8d2b2062488cada94fd20063fbc8128cfd1c5612bc824904f0dea54dcb158c6d1db63ff487f8e7d29d931b6ac392231a5633f471584af2092413c37a90ff29da40c4ada94fd20063fbc8128f3d18da4f847fe4e7dab0e39f45f293e0a1ff34ac81892232b6a53f414390029c4f48dc5f28e272c6953f6ac392231a0642e4a9b962b19fa38ac2579049209e1bd469594fd1dca3b6ca768f3d2ab240949f08ffc9fe72d7c9c54d5b9ab63fcc8c190fea9fb53f47ae948b1a06561c85394592b8237149118d2b074a53b491b8cad214e516495595871b8a39f4791900d1e7a4d62656c3a11f7553f69118d2b20623abca7e8cb3195a31e475a8cfd20a222a48c28ccb18c65642853d2231a5640c475794fd196632b47a28c791cfa561c67e9051115233c48c28f3d074a2094a76947d1b7a48dc4d095e7214e41d2a7ed2231a5640c4757955918f23ad473e958719fa414479e83a518c653b4ac88dbd246e335466595e7086a4294806902f001a0e84a7e9459298620947b0947ca9870034ac38dbd1cfa3c8c6818cfd20a228cc6f594c31eee46b47b78ff7129e44cca3e85f924a93fdeac38dbd204a33f471584af2092413c37a905111524614a478f3f1fee3ff47ff82f916d9530e81295871cfa3c8c67e8e2b095e412482786f520a21fa468f8d1b26ca3d3c8ce8ffea9fb561ca458d032b8206547dd4e7da4464a6c6959031244656d443f899b20053d86ac38f231a0633f46f58db72c12431c2fc9256a447300c9118f61248631e4ac38d271a46340c85c8d2b206233f471584af20a222a46f58c6313360e9473d94072692417c7908dbd22ea48dc0068ff52b1a44cc4378e7d2c6251642fc93d9129e2094a478fa7298653f27b0c99b2479488e6018f3d18c631949118efb2b0e3c8c6e48d03217254dcb158cfd20a20cf468e8d191ec243a452f92311eca51f47b394012c1e071c1f88da91b5a3ebc88b90c7226636742fc93aca447300c1d295871ea2322c67e8e2b095e490c90d907cab0f33f471584af2092561c9ef961f18c6340c85c8cfd1c5612bc824904f2b0e44f4a9b962b24463b6c80c8ee72aba316c7728e771da231f489f8adb0fe607548ed8efb214a278c7bf522399fa38ac25790492b0e4f7c62d961f209e44f491191e31e8e340c85c95372c56346c67e9051086e34649118f6d236a472c4ec947d1c5612bc824958718b640949a493df2c3e44fc8b8924318fa3194ad18cfd1c5612bc828833d1ece04a4847907cab4742ac1d295a2a3c7557491b8bb11ced568e73b923783c600c4a50522399fa38ac2579049209e561c89e92232aba48dca2c93df2c3e41448b89243067a347468c95a31eca2aac83e8c6521d1568e0ca9587227e06c467e8e2b095e412462d8efb1aaa4f7c63e95a3036233f46f58d031e4e58d48ba900d13c657cc6b691deab4739dc73a9583002a3a7c84195a32801488e67e8e2b095e4124ac38c5b27be587c9118bb11ced48de67e8e2b095e4124ac393df18b6587c827913d246e33f468190b92b0e54dcb158d1b20a210dc68c913f23c646d48e589d928fa3ddca975237aaba2ec473b92239a0633f471584af2092561c89f93df2c3e37ac2f4899b22e635e4a895187a14e50028f1d58719fa38ac25790491a0642e462d8c7d2a6e58ac82884371bd6346c68c80d9081239dc8d98adb1e4e3d948ba89e32801561e68190b92a6e58ac695903119fa41445ea8ee12b0e478cac38f912692340c85c95372c563b847748c7d1a4e348c6959031269633f4828918728fa488c6648ce72b22417c9559237136e4a4479391e11f76451ca635223ab0e3e449a48d03217254dcb158ee124464aac91a90f9190a318c801522398fa561c8c3947d1a0642e4a9b962b1dc23ba46959031269633f48288bd52446561c7c8934919fa38ac25790491a0642e488895372c563b8463e8d2b20624d2c91f9051086e066468d8d192c0631f4ac3918728fa52a48598d03217254dcb158ee119fa38ac257905117aa26845e7913722c23acca5490b324863e449a490251a0642e4a9b962b1dc233f471584af2092413c37a8d2b206241443b68bd51a3634746ac8caf22aa581c6568f7705ea41747fe8fbb22f63c740279511074145869b88f771f761afc54f91612106300c0d891d11d620e3c83794a0ac07472cb018f77230e51f479391e1136e3eeab01d05f21f23a246429602a4474a4491192372b223ad460191610d7e56fc9b88f77179e3eea911d5871f224d24695905f21f232147558aa12005478ea2c813b19de32bc6ac55bf9a5640c4b1252379f224d248128cfd1c5612bc824904f0dea34ac81890510fd2347c68d8eab180635648b0923710de56fa8f0c3a10d7e40347fa9160a26f561c7c893491a0642e4a9b962b1dc23ba463e8cfd20a2564487c8eb52c6a300c8b0886ea30f52a485992431f224d2468190b92a6e58ac7708d2b20624d2c67e8e2b095e414421b8bd51a3634642b991cb23663db47b280af14be4a4483e918719ce417cb1a8be5032a0d34af55187995e3562af5d00d0a52) (ReplayFast.packedGroup 6 0x386470a8fff1b6e4634887842922d548de0698c5b27124c1aa77ceef0722407c25792431c3a388ca7f8e131c2e4bfca6f955320fa51b47a98efd155653ba7e2ce151c2647b473780bb26a634447e2500399be387471194ff17aa066476e936d01a6464a7e2ce1d1c4653fc5198e151c263dd473791ed1eee2014ab88f6d2b9e3f149a954fd9b6a3c9c70c8e1505f20b9c8c6910f085245aaa65ce191c2a1fcc8fc4e0d9c4638744fc8e0c9a33388c70e8735106e3462857cd7d271956667098e172b3242ba9d9ceef293d517e859919d1da23b8476d8ee522e24064a2f8ea4a1d3388c70e90e8abd3407c2579049209e1bd470c8e151ffa3ffcaf4519da9525512a50d01f095e412482786f521a653b2a90cefd2a4242ba9e8d0a527a1563642f958ca7a321b48e25439a09e1bd48699031269648fc60195b528714aae80f84af20924f7cb0f4f8d980636249e78d8b1f194cee99d8d7f239d4cee8ae8ef91ae235cc90855c39c2a384ca5988052b8630e2706c2511a314e2670e8e2329c654749c450e9961e306468c4ddd9bba00348748f0f266e4954706933aab3f36dc790917521d30034ad7547d9c3e389468ccf851f013476201872d259158ae1ed92fcaa6f4b545ea906b1c9a355c7c24ffba09e1bd29bdce1b1c463e22923c509284d514e70587e51ce5558eab19156a4eb347c5ea8ee91f4e3444677918126e2499c12893c324e93a3e7478de4a93352646f2505ba0b6379287acd1f21ea514c2a29194a1eb388c3eb90f50c36491c84c542d9a3e50b2a70cd1f29c14e269c48de4ab9357246f2521fa43e3792ab7cde5129e2094ab754299a3e50a2a55cde51da252aaa8bd5171bc957d6afa8de4a54f4a9c6f2560bac163792870cde51a3e43829f9cd1f27e553c668f94f0a9c7538c6f25531aa623792831d0631bc942068408de4991b347c646937aa9f753ec6f256159a3e58526a0cd1f1a815306a608de4aae755cc6f25571aae23792ae8cd1f2ba13e2668f8f88a1a343446f24f819f023792937cd1f24dd33fe68f8cfe9a5b347c69652739a3e49ca835cd1f20d543168628de4a78f347c9e352719a3e49c281acd1f24e94fd69fa8de4a27344e46f24e4d9a3e3932783cefb251551667988e110abe4e62693cffd1ced587678c961ca77b3bc49de55879dc233b49b854518efe51444ea91c09a0735f49444d93861a46329beca2d08d6039c9c08d9326f946a68d49226a7c74d9c8188d58a4cb35649329406a7ef37949fb93e3218258ba97bcc0326923e4497b8e7aa5373c046de924c9f771bf46e191fe9a57172c8a152239a3e514a68dcde518fe3ad46288bd50c363e0468b94d8a17336d4a694de59a3e21346f24cfdab9e509c6f09630aab34a4c8bd54ffa9fe347e68f9559204a33f471584af2092413c37a90b91ffa346c0069455180630e474f90051a3e488c695903126963cf45d88fbb22e64a4477d9528aab34d24aac929b18062ec473d548b836254a285cd0b91a360034a2a8c031a3e522c68195871a4e5164ae092231ea233f471584af209234ac8188f071762356481a94872162501c8128f231ff540d6a038f3d206a45ca85ccd1b001a5154601885f1a0642e48128fe12166490ca4595871a4e5164ae08dc52a6e58ac67e8e2b095e414419e8d1d1a323e9c6be92a320fa55340088eb1246251f48748f67136e3d94acf4d1b9a3e561c68d8f23255645749e89454a55733f468195871a363c34a458d2728b257046f58d7d266e4e2c26992549a37522c68195871a4e5164ae08dc5218d347ea458d032b0e349ca2c95c11b8a34ac68f905f1e42346c69394592556561c7908dc5214a3fd4a2a4d1b801a431a68fcd872916340cac38d2728b257046e2922319fa38ac2579049209e1bd482887e91a3e346c9a491191f2245cca50929b1cf646749a492231f2245cc8028fbaa33b0034ae3958d26c63c6473b8f4f1ffa192c8ce529bab0e488c9a48f9122e65564a458d031a4e5164ae08f2329995286ac3922326923e448b995592916340c69394592b8242e4a9b962b1da23b9ca668e7a9f77522c68195871a4e5164ae08dc50a763eec47689ff2941349e79e8d27253635e4ac38dc3276651f40878e849a4f4a6c6bc93b328fa349cac38dc31a0633f46f58c41046a3ebc8638f0d27520d6c99b96309a4725bc9084d27ab0e340c85c8d271a46137ca65529ba76651f494d92232b0e34ac818934b22e653f47c88c032692417c5d892911e7a3c8ca5a529b9a06561c6de8f21276651f467e8deb2536400c006923722ea4d643fc94fca007561c6de8f211a0642e46938d232b1a44cca65c5f929954a6e21a90a5001a561c6de8f211a0633f46f5958d226617e496654fd9b16488c6c48d2b20624d2c91f8e08a767340c85c95371a5653ec9d994fd253654dc68190b929f653f4695900318da53b445c896f2b0e370c6818cfd1bd635eca9d92110c122194620944725994a6e73d934920be488c695903126964a448b9929b2af6561a636d587244631b480189cf2b0e54dc68190b929f658ac67e8e2b095e412482786f520a210dc68d8d191fc242cc71391b31db64f847fe4c6da04a3f9e8268fe6a00754dc68190b929f653f491195872c5633f471584af2092413c37a8d2b20a210dc68d8d1922e63e44a5493492166409482f8e272366)))) (q (q (q (ReplayFast.packedGroup 6 0x56849a48f912a8a407c2579049209e1bd470e8e2329fe10dc70a945f2b9e43a49d98e7d23e63b6c77294cb2b424d247c895451b9a4d4c80f84af2092413c6e094d32032541489e54cb9d4a39dc89e8ffd0fe60ff474b530fa61e56849a48f912a8a06c4a00530f9b9a4d4c80f84af2092413c37a89e307e242949878faf299644f46e2916b229a3ffc73b54cbab424d247c8954520323a940ea94caab8b4294ae2545fab424d247c89545293e407c257945f248654846e69353179e3bbc4d095a126923e44b0f901f095e41248278e1d1c4653fc21b833d17aa3ac497f82311f4e43949d28dbb1ece34f486a8f811f0a355c69f913d1db63b949225521a43641f2a2fcefb1dde387471194ff086e517c8f98f772a5d39f67ba8e1d1c4653fc21b8ee1271247ca922d01929a63a926e6cdcd248a38747118e7d29c65484ad093491f22587c7a3949929fe349c7d390e122e636e4aee8e1d1c4653fc51995fd1a1a527aaeecf851f02542c7b395dca48b2684ae74dcd9c3a388c73e94e31a3256849a48f912c3e3d1c80f84af2092413ca7f8bd51b0e446477d95451b9a45cc45c92452b424d247c88dcd22e635e4aa288b91df639f47b88e231c3a25241de93fd23de3ee47918bb321354916ae78d271f4e36e48a490ab254200547b38e9f2a1657bca948f811e463e1489e877f0952491480c4d279c3a388ca7f949f089245a26e6d5a126923e446c39545223238747118e7d29c63464a90961f203e12bc824904f0dea53fc51994991e820e949798fa721c253f4ae78dcd1e4642a47828d269b9b3e9cad093491f22551480f84af2092387471194ff17aa06c46e694b518b63c9c73b4ea19e46571a979ccf11a224bca73ece7d0f9e3cf4ad08f2b1df64d247c89545239e278c8ae9149241d39f673e95cf1d4236d485a4ea19ba2528273ec7cf1e565484ad093491f22387471194991cfa387471195730f9e3caca9095a126923e44a7f8a331a221c8c8d58cdb19e242d48b98ea1294139f67d390e122e636e485a8db92942172c6bd912f002a3a7caf74ea1abde3a848a455219c3a388ca4f8a8b29c61f3c70e8e23293e2a2ca718f2b1eda385470991ed10da001c81d93f8ab43388c70e95a126a65484a7191eb203e12bc824904f0dea434c73e94ef20be40947f090b317ca3c9c70e8e231f4e490ca7f949f25fe41f477e8aab2b32163c81d9400a3d72a2ca4f54efab424d4c70e8e232a42538c73e8fa7204a3f8485994ff033233ac77280d91d1253bca4f55219cfa3e9cad093531a22407c2579049204a3f848599243209e1bd48698e1d1c4653fc5198f2b0f9e548480f84af209240943e78f2b2b424d4c7118e1d1c1a55cc62d95cf1b6e570aa90d5211b6a42d2a90d05f19d6429cae78c6d235630cca4f943320fa19d479e9520a14f33ac6888e1d1c4653fc519872318da46aaad0ce1d1c46385470995a11e7a407c2579049204a3f8485992431cfa3e9c82786f521a6429c82f923720fa2aac77e8e131c2e0d348f5858f20762a14836819523a641d46b69454ab43538c79587cf08da47b4436800720764fe2853cf75203e12bc73e8dbb204a3f8485981951f4e490c70e8e2329fe0cf47938be50d1a4d648068529214e300cad0907d2a9a573c4d093fca14f36ec5f28f270d1a4d6480683a12b96429421a90a713424ff2853c3a9001a278c95d8e231c3a50549125237a7c23f5e1c8949ea7c3387471194ff25fe527a73ed01f095e4124812904f0dea388c70e8e131cfa3c047938be527c23f5c7fe91f9216a538c87f8c5b1b9253f49a9868d26b221bc77d8d9c9cfb407c2579049204a413c37a90d31c46387470a8e1320be3cf473e901f095e412482786f51e9a48dc8538fff07fa1a0c8f38d792a75479e80f84af2092413c37a90d3206256d49a5923f241e44446c4900323cd429e91b901f095e412462d8e151c3a388c66f8f4929fe066476e91931b1e538c3e78e131e3a3db48f6886d07fa515273ece511eda363ca718f2b0f9e47b4003903b27f221b2a7ecedb29fa39f4686949e9cfb34646728e1d1c4653fc21b8a33293e3adc5458eef22d246848d591f32bfa0e247c28f811dd6542c9338cab18ce4df2a7ecd1919ca407c2579049209e1bd48699031269648fc70e8e2329fe28cc688949f15163bbcaa991ab0892074c7c650ff9c3a388ca7f8bd5271234ea8fcd01f095e412470e8e2329fe2f546de8dc118b64d4c7068d3a9faf36d45f28fd705f210d4887886f29a63c9c70c8e1523f236046c592869faf0be473c54d39e4e0754a698fd729954f8680f84af20922f94793904f0dea387471194ff17aa36fc85a93e11c3a388c80f84af20923f848598dbf216a538c5f28f271e02490c82786f529fe10dc87f8dc91c32384c0e38efb251543fe88690ff20fa26845fa95cf22f643a471394fd1ff943fe5f28f2728014f8662d93891a763ff46bd82f91a55389e76d88fd277942d65f28f271c2a384c3e78a6923da42d49ac4c6d8b2a527a801c3a5050e3de2907d20f22e548de66f901f095e412470e8e2329fe2f540cc92371e3a3d3480f84af2092413c37a8e191c2a384c3e790031e3a21b400392cf29965152801ce6f23da3ddc7b6900318b63ffc6db918d221e10a48b55237a9c63b94a4f8391232648dc78e8f4d203e12bc824904f0dea) (ReplayFast.packedGroup 6 0x413c37a90d32062387471194ff17aa474c85992431c1a172c6bd8c031e7a407c2579049209e1bd48698e1d1c4653fc5a2892b17aa3b7c5d88db920be25bc89790b1046a294c820951726a6382c236916f25c2466c7bb89db21ae3dbc9b995cf0d3e0d5c65c910e9c1b39eca03934920be3b74673896f195e3ddc706935308da45baa2bd1731f22460c948934924862ec482f872714d23ca47f290a510da47148f68f771eca1b342d9880920fa573c8bd85ad2c6e515c6ac519fa27a4f7c8e9917312de3f6ab0fd1d9203e12bc824904f0dea434c818934b2c3e5286a50919f21d32ec45509438ac3f388479e8d8927c336fc7948a691fb64d646b9928710dd47e67948e86a21f468c5968f8aa3a74764aae8bb11d4957a6a3195ce9aa747648598d532ab93b6676c95e8a7d74fac8ea4d699ad2474a8f5d5f5203e12bc824904f0dea434c8188e1d1c4653fc5ea8fa71f263abc6ac91731af63a1c78d8f2921fe3ff2ae2ce1d1c4653fc5ea8fa714de33849b68f77271238349a9846d2a9137367849358a49b36ec780868d0ff2493480088e322753886afa901f095e412482786f521a640c49a5923f1c1336246c58e089aa742cc8b88fe12572354a96cc96f2ad54136afa901f095e412482786f5269241347c894a11cee45cc7fe86fd25b14a3eafa93491f222d7caa2928f22e557a6790901f095e412482786f51ffa57a417c830d214a5062afad5f523b2388473d9349203e12bc824904f0dea434c81893d51b9a4d2c79e83a520be52e477f8f011b6a365c79695c4abeb4764710955d203e12bc824904f0dea434c81893d51c3a388ca7f8bd52bea47647108e7b2692407c2579049209e1bd4869903127aa3c841d2905eabeb44f467683a525ae57d42b294069c43266c43f94389b9b47646e69243216652a4aae899b1c4137368ec901f095e412482786f521a640c46e693d510fe50e680f84af209250e268cce1d1c4653fc21b8d1923d643c26e6d01f095e41f48ec9049209e1bd486990312696387471194ff14662f546e68f3d074a266c73d9349204a417c8878ffd23f23e9c6da94b9280e1c9c753913d1e42522421a90a5201a00344368529218e3ddc9f08e1d1c4653fc19e961ea7c34d4c67892f327c2527c4a78a8b21d2573a9f0cfa71c463874a7f92bb1942407c25791d9067a22a4a8d90d70c224d140ae912b27c220247e253e1a9c655349f095cf1eda17ec8e850e9900a538a753cced1d4d47e688783a5203e12bc824904f0dea434c8ec899b1cf64d2482f8f3d23b239ec9a49025203e12bc824904f0dea3ff48fc8e1d1c4653fc6e690d320624d2c5ea94b9280e43a489e8f21203e12bc824904f1b9a387471194ff17aa43a489e8f2d1e0231e47a088a91c32384c6cb886f214a4a2c0068d9926be18749448e0b26a653f4a7194b32b9e253cb0c50e99daa536ab0fd57117e25534ae7535fa14a00348b5510f874a407c2579049209e1bd486991d9133639ec9a4905f204a3734818934b2972501c0ea8f1b1e9a407c2579049209e387471194ff17aa386470a8e13217210d4852910f10da4634af48f4f227a33b42b295f526de29a47bb91c49b9b47644cd955cab4355c47f551d99c3a388c8ec94e31e5656849a48f912a8a37349a98e151c261f3c0d8846d23da21b4003906d20763bec8ef8d6d032a47428ecd5a126923e44aa2901f095e412482786f51c3a388ca7f843723b23f5c9af8efb2c3e3bec79691d91eda56849a48f912a8a37349a98f011e4e370456d95c526b1587e7528e772166490cb0f89a115562fd44c995cf20fa45ec8748e271f3d587ead090b126be47647eb93491f2255146e693532c3e407c2579049209e387471194ff086e0cf45ea924313422aac5fa95cf20fa45ec874954d1c4e3e9c6dd92a1227a49129afd35f23b23f5c75290b31afa4d7c8ec8f6d1eea56849a48f912a8a37349a9961f203e12bc70e8e2329fe0cf46f38de320ca490c0d88195243641f475894652b9e553452f8fa71b1e527c7528d09261e56b47918f672c1d51960d88d7d1df652d4a32894925be465a9afd5a126923e44aa28adb1b9a4d4c6e08f2723b23db49ac90a513c6418480683a107523dd47118e1d2b9652d491251d9a3b256849a48f912a8a2b6c6e693531b824d7c85289e31e4e517c7b29400a61f4c3c7ba901f095e41248278e1d1c4653fc5ea913d271239f28ecd45f1eca4764987ced11dc23b6c772930ea3b34764ad093491f2255140d8945f1eca37349a9901f095e412482786f521a640c49a5923f1c3a388ca7f819920c2278c8ae8e17293e55a47be91729c2f56849a48f912a8a517c7b281b120c23c8c7a8930f1d4a3b6c85992431c2e3bbca4f51d9a8be407c2579049209e4764a4f95a126923e44aa281b11b9a4d4cb0f901f095e412482786f521a640c49a5923f1c3a388ca7f8bd503323bbcab494df18ca45cc7d393a512de43b46898fcd1f02005477d8f851d3e522c6ab9294a3b33a9489e95a126923e4475290b31eea4e2492195451b9a4d4c7a3901f095e387471194ff17aa36ec8ec8caf19da42ac4a48b5f2b56573a73ecce1195e4766ad090b0a0c33c8ca004e17ab4237349a98dc528be3d949a48f912a8a387471194ff086e407c70a8e1707e22bd47d790611fd63ddc8e587ad22f62f7c4bf91d8a8bf)) (q (ReplayFast.packedGroup 6 0x385470e8e23203e53fc25782b32092413c37a90d320624d2c91f91d92bea467c7eb8f252b86573ca508f8d22e638846318f9123064a449a4924321d2409482f8dbd14d250fc852886d23da3d94404917b1ab204bc5108ed9237d5286a5093d11fae35e48fc53d1a942467c7eb8f7527a255c49a98f772b86573c79e91d9203e12bc824904f0dea35e482690e9214e31b473d8fa72692328c728504d9b0e467cae195cf23b2407c2579049209e1bd4869905f1d4a4d2488c90b31cf6490c8268137251e41f2826d5c32b9e47649a48e7b025e52846018c63233e387471194ff0566442482654a1a3b2407c2579049209e1bd48699031269652848cf8fd71b863c946e48f3d1c32384c7808a6926b221bc9458d7f27c14f468cf8dc31fae3c9470a8e13218e30e482591c50b6e39baae1d19f1fae3c94afa91d9203e12bc824904f0dea434c818934b2b86467c7eb88051e4a3cf49e88dc3291a00348ae8d791a465152ae1d29122e6370c2d995c2a7a343a48cf8fd71e4a57d480f84af2092413c37a90d31c2a384c8b98e211f224d2482f8a691b7a4f44a1f4fd79fae4d247c895f522e655144b78d87203e12bc824904f0dea387471194e31aa643a491b8e77233e527c78c8ffd1e1a3f5c7f7943926923e448e990b3248657d48b98dc318c6319479e94ff0566379c6f19065223251fc3258f672b06573caba907d06d256b2ac1cee7015e04bc8df549f9c3a388ca718d531fae3fbca1c93491f2257d48b98c631dce43a48cf94ff0566527c7eb93491f225514afa917312de387471194e31aa63fbca1c901f095e48dc8e990b32486467c6e18f3d021e560c11a8faf23d64d4caba8d1920f9527eae780af293e4d4c29d8fbd2232413409791229f7b467cafa93491f2245cc6e195451e7a3ef47cd9582a93f3f5c7f7943918ca387471194e329fe45a4a4f51eb97e2523291bd19f2bea3f9c7ebce1d1c46538c6a990e9233e407c2579049209e1bd4869905f1e423f5c91b896f0e4e55aa91bce1d1c46538c6a990e9203e12bc824904f0dea434c82f8fd7233e36f479e8d8b1b12315443291fe9faf387471194e3203e12bc824904f0dea434c818934b247e57d47c68c6529fe35f47eb919f1aa643a480f84af2092413c37a90d320be3c846de8f3d1c42365c80683a1214a00344378f011b92382c34681952512466c0ec916a9faf4d4c8b4949e9aa7467c6a982351f5e578c62091d92aba42cc92195f5203e12bc824904f0dea434c818934b252245cc73d93492a8a55ec951905f20fa3f5c72892371f4d354eafa91d9203e12bc824904f0dea434c818934b252245cc6bd919f1b863cf4908896f2a89467e79e95f523b2407c2579049209e1bd486990312696387471194ff17aa467c7d38d5319c247acb0f8e7b2522538c9c490ff269245cc7708caf204a41cc7fe8d9110ca519a6a9d01f095e467c7d38d53248640acafa91d9203e12bc824904f1c463874955919f1f4e476480f84af2092413c37a90d32062387471194ff17aa33848f5961f29c64e247708caf280d4aae89e93df255655748ce917323a625bc6bd8fdb0b96538c7ce8d190d1a4d4a815d07d2bea4764824904f1c463874709913d27be4aacaae919d22e6474c4b78d7b1b721c9c7ed85cb2ad60d34a71912f1f3a3c34768902b10ca310400a8f6d0d1a19d49608fa321064ecc9a995732b9d587e8cf95f523b2407c2579049209e1bd48699031269647ac94891731b7235ec73d93491e7a587c4b79211002a3f0ca8195c5280d47ae8cf90e91f4e4ae480f84af2092413c37a90d31caa40948f5905ea33f467c80f84af2092413c706919d227a4e2485992431c3a388ca7191d90dea434c818934b1c26443c948918f20fa0d34af4510f9c1a5512af4d45516be3bfc9a04cb597aa0acc5299373196a46fa8c7cee1203e12bc824904f0dea434c8188e1d1c4653fc5ea94f31f02463c7574e0da03e12bc824904f18063834af48c031c1a3874711919f29c63cf4afa901f095e412482786f521a653fc5ea93891dc2443c5d8905f1cee4d247f08f91216645cc9218d7b1b7225bc2e5912f10ca310400a823525823e8c841931327663db4912946320fa53cc7c0918f2161489670e8e23233e538c79e92251a4e45bc9a9510f9806476480f84af2092413c37a90d31c3a388ca7f8e7b2692417ca6f949eabd344f48e9518f9f0a294c8c753b39e7a387471194ff086e407c25790f1276641f405795e89c1b57d48ec901f095e412482786f521a640c49a58e0d1806319470e8e23233e538c79e901f095e412482786f521a640c488793df28ae36d4393900110de429480692851f460ea429483a12c4a467c80f84af20924f7c9c48c032306490c70e8e2329c63b9c6318f3d209e1bd4869903129fe2f54159951726e64d4c70581951ce64894a31907d06d246fc65a8d58a21f57d48b98dbf1af6300c70e8e23233e538c79e896f0b9644ec00a8fc32bf61a3469393529c1b4a447069172a767387471194ff086e4ecc8f94e0d9af6300c6328e1d1c46467ca7185cb28ae3e766df8f9d225d515e70e8e2329fe1a349a99169293d467eafa901f095e4124827961f1806467c79e95f523b2407c2579049209e1bd486990312696387471194ff168a38547098c0328ae35ec8fc8c031e7a476480f84af2092) (ReplayFast.packedGroup 6 0x48f483b8d39256e344438291ab1866402482852eba5d6395c75b9012a5d74b5465292011c223cbc72b923d20ee4adc6888ccf095e412482786f521a640c49a5923f235e565c97492eb2786432c9768c03265a4bbc6418c7b1d22490c7c69279204a36e47b18ed11dca3b6c770905f1ffa453c78092f128f60be41738c809ec7333c2579049209e1bd48698e91194a480475e8e57247a41dc69c8e89195e417c8a78f21243d329675e8e57247a41dc69c92b71a22186c862942d1f023bb46528f63207e3d8c30d942d1f023af472b923d20ee34e495b8d1112a630cca0e8b67235540fe81f927b199e12bc824904f0dea434c96a8eeb2196300c6da932d25e2490cacb93c325d64adc72b923d20ee344481890432b12029428f92ed24f241f475b8ec1195e408c8a794791e4218240069124a4f749ec9e49012a07f3d8c30d942d1f023bb475e8e57247a41dc69c92b71a221c1493e82432355432e95b8c7f1d6a395c91e90771a224b54acb93c325d93d8e7b18e131cae48f483b8cef19b632948628ccf095e4124821929d204a316c3048f2122ea00348924f639cae48f483b8cef19e2336c65290c5229e3c8497886091c121fe49ac90a5001a4492704cccf095e412482786f521a640c49a5923f1c114a767098e57247a41dc6788cdb20864d247c891731af60b3439395d90b9644ba652c61b285a3e046528eed218a3af472b923d20ee333c2579049209e1bd486992b71cee417ca7693491f224a7466d8cf119de3d8c8b98c5b1af6172c8ff860921963104aa78ffd207e39ec76d851f06d2535294ed2d50c3650b47c08eeb256e395c91e90771a22333c2579049209e1bd48698ca529da300c63f95971d6a4e8472b923d20ee34e477692b71a2231949e49012994b3bb47758ebd1cae48f483b8d39256e344466784af2092413c37a90d320624d2c91f92d5235e565c65f8ceb1dca329472b923d20ee33ac65f8eeb256e344496a959715764a740c94ca59d12464c9778c7f18c64e849948ecf23960d649e34ebd9cae48f483b861b0e6a20dc75e4d519cae48f483b861b0c4a119475ed42d1f0150fe6ae8f31287e506c4375449a6923a447c88d5f22e552ee798877f28a2468c7b28f6729754a76a24929ca47b48f41d090431cae3af40ca8e9320c948f691e920aa0c7437c79190c6a47b300c7d5900d199e12bc824904f0dea434c75e923d20c635446528f91269236ec9ab8bb120bd53066bd912e994b3eac91e819522e635ec6e3912e9aa3065466784af2092413c37a90d320624d2c94891731af6371c8975063a47a065460190df1f56403466784af2092413c37a90d32062410c72b95890362418c99c8d5122e63e449a490251b7653dc6ac8ca5199e12bc824904f0dea434c82f92d5256e186c77494c12a62339c1af8e4f29d250b468d4ca598b632947f54d519af6371c4b7913aa47b48f496a81951d7a4adc6018c7f1d6a403466784af2092413c37a90d32086395cac495970c3636ec6a883a5180535466a88c5b1dd2266c676956526ae417c9a48e7b1c7a44e4ae4958720c6346ca6c9339285a42c466784af2092395c95b8d1120ee36ec9a48f911806393c62d929f1b9e266c8b9529f9cf6480472b92b71a2241dc82195891a2a408c73b929f29ee53e44375063a0c654baab2cc031336333c2579049209e1bd486990310aca501c85894f720bd48f660183a5247a3af46528dc51c16065473983a11f5640346018ccf095e412482786f521a635f4a44912f20be4d247c8899b22e548f67098dc5194a3d447059043247a559475e81951eb639cc1d086bf200a437cad88d7d21b6134c99b9254aacb37146528ccf095e412482786f521a6490c86b8ebd032a0574ab283a1153e420cad88d652322264c2f48c88a47b322c91e4d519cee4d5e3939356ab6335f46e28ca5256e0f6cad84e4f86be4adc8d79597281e53047278b690cfe327c6a892b50efe15ec8d1933f26dd393ea608ee9256e31fc75a92d52b2e53649b7857b193e49a26a8c18d0286468c6a8936ea4d34adc63f8eb525aa46bcacb940f256a497c9e59268a3ef361c66784af2092316c9ef9025269244648fb812f1c9e45ca90fcdb71c36434c30d921f24d6457476594551f76430c80f90431cae5624a6893391806134ca168ccf095e4adc69c873523b233aca1687351a724adc6018d111ea2372466784af2086395cac494d11c5e4ce439191ab16ce4a64aa68bb1074a4d1c83e51d9a0be4d247c8917325e62d9c94c8fad2a9a39ec90d907ca03f4b6c89c526b89a635f46c38c9f1b6e50b466784af2086395cac491af256e565ca07861b001a4e2caf191072b5e3bec77f91391eee534483e8d392672297c2d6872324d640947fe8bab1db64ef425d9329256a25a4658526ba692446473d8cb11f5a15da861c4d31afa431c9c790c310bd487e6db8e57243e41dc863926b00193b2e97890431cae4294a279064a4d73af49354c719e7a47fc907538f9c2235f4269938ea73348047088db7001a4e6430d9201175631c29cccedb273234c47bb921f1a723b2c8e55399ab5e3c3c269939898e344e4883cf250e22431a7c5cf8b220e31d463892ee9c471c9c7118e13214a00344378fc31b7a3c847968f01218e44cc38892591afa566a711cf3d27cd387682d8e2a9c2b1e447314e139c26))) (q (q (ReplayFast.packedGroup 6 0x3d5c6888ccf095e4124827931726324c7498f9323264a397437284fe9cbb4c9c87e8dd51cba186c7758f81285a384475f8ebb19e63ba46a88e57247a41dc95b87231a7244e48908d5d1e523d5c68891af2b2e503c9738c9d217a1dfca8d8f3f196632e47aa91c71ebe186c7758f81285a38447748d511cae48f483b92b70e4634e489c91211aba3ca466784af2092413c5b3933106ea52ec96d8fe89ebf46b46a38f5f02860dd4956932f20f617cc7b385ad1d524164a2692db1b7a57fcb10544da2423d2c66784af2092413c89e914f2aba12bc824904f22e244f49218ea52032435c8bd872715222e6ca264e5d8e0a030c8d6806f1a9e351c6a68f551cba468c8e085ad240a3aa482c8c87196652ec85e92db1fd23002930c96924c252eca288e3325b63d9489e955d1afa583a865d0cb2742536438280c30caa1cbc441830724fa40d498b91ad2bee43f40378d471a9a327c7aa91a3238249a47af85ad240a08a465e86e50626482265ed3c71d9d3d7e3bf8d511a723d5c95b94511ebe45f27f4d13d229e5574a7b886f19e24adc6888c0318fe3ad496a95970c364ec47f48eeb288e3e02a9fceb51aa2395c91e9077256e1c8c68892d52b2e46ac3c48b6701464edca9f9012a2434adc72b923d20ee344466784af2092413c37a90d320624d2c91f90432b124b548d79597224232fc6758cbd201e4484840861b1a7244e488292ed2242186c90093a717623cf430d8d3922724414708855f2bfe226c319885f1e624e748258e9f1c36420466784af2092413c37a90d320624d2c737955d252244f49078dc329654e9e7c08d331cae48f483b8ceb1dd6432c95b8d11197a31949d39012a403186c69c9139224248047758f812012457479e8bb12a7a3cac1d593fcaa7b420466784af2092413c37a90d320624d2ca9e955d252244f47dd920ea4034adc72b923d20ee448465e8ceb1a22432c38291ab23423d746198a770a564adc30d8d392272441472b923d20ee448465e8d1125aa410c828906527064e9c9008ed31e7a38442af85b32bfe48e2976cc03229e36dc55e85b32991403e99c87231aa246ac3c48b6701461c149db900f25da3afc74492ef2a7e404a976d2b71cae48f483b8d11199e12bc824904f0dea434c818934b247e46bcacb8cbf19d632f486592ed18064bbc63d8e911d123fc470490251dc63b5c8a793cd2a793d7e08b8ea91ebd4796948920e9cdf3cac1d58e6f23ba41d48f28b8b106a367c6e950819cae48f483b8cbd19d632fc95b8d11199e12bc824904f0dea434c818934b247e4b548d795971dd242047f88edd25de31fc86594d90a561c149b691ab234253b653b8d4f2705448630d8d392272395c91e9077199e12bc824904f0dea434c8219589256e4484a768e7718063f848599243194a4ee477490812196431470d8f81229641f41a686cd24fa4ce455e8d6520ca040c3508203181e0e3c98a53b9999e12bc8248e771fc242cc921904f0dea434ca76861b1a7244e489093b918b6487c30d8d392272410c72b8e1521be41943508203181e3ec290fd21f29fd49f695b8e57247a41dc68887c924fa3bcc82850c59d6a4adc63f8e57247a41dc688959725aa3ba4a6c90810c3634e489c90432b124314a7f95f71c22462495b8c7f1d6a4b54acb8ee91a8a4efc9715189a67244142af8abd0b664622652cccf095e412473b904f0dea434c82f93491f2253b430d8d392272395c91e907719de329466784af209239dc7f090b32486413c37a861b1a7244e472b923d20ee33bc9dc921f18b5329665293b918b653fc11a8faf1c29329672b923d20ee336c6788ca4a013186c69c9139220a5162652d0db22e534e672b923d20ee333c2579049209e1bd486990432b1234e465292012012336c6788cef19d64e649968e57247a41dc8048cef194a480475e8d39256e344466784af2092410cac493a318064a748128c5b291217a4978886f201a53e4294902320ca3bbc647838f114244a495b93a31806395c91e90771a7234448219589194a480466784af20923d5c804929d204a4bc46778c5b291221bca7c9023191e19bc6278ceb19e23b9c87e5129a39644a46a38f651ff23d748e85399a9da417c73b93491fc2316c7c890b322e6490c6bd86fd21b6328c90f915d1ffa3c8c9cc8e7b11423eb49da9339204653446ee50db8b9653029d1ce57247a41dc8048cef194a480466784af2092413c37a93a3229e490c790921ea65b395c5b39013276b395c91e9077201233ac6778cf1194a48047088d39256e344466784af2092413c37a90d320624d2c91f90431dde323c83293b518064cb47c68f53187a453ca7692431af6172c9788f2120fa2c0ca2787832ad621bc06490daa01332949008ebd1cae48f483b8d39256e344466784af2092413c37a90d320624d2c91f91af2b2e410c80492e925d63b247748ebf26aa1e245b380a3255e4ca469f91cb1eca3dcc5d58d491a8e414483293b5191e3d4c6198915187a300c99692ef1f163a448a792431d1240946db8fff21ae41f482f8ffd1606184454486470f063ce49788f2123d20be46da8a850b1e11fc8529303259e3f9484a91f5217e358462a51e9a3d247347868529201a390a9aad00925d63afc7648ca51d7a395c91e90771a724adc68891ab234230cc6a3905126aa472a804cebd1cae) (ReplayFast.packedGroup 6 0x314c628924f28ea4fdcb17925f193a563c99a93cb206a344497991ad19b23db40378ee91c5641ec9b38c5b089216542f990311cb2266c96b8f3d0b5a1844a03911f1ca547de70f8f771cfd45f689c8d5d1d96384c7178e331c36387c7bb8c031f4e2c0463c8c97129e31948cc9185133641ac65c8cbb1f0a4dbc8be91c1022e47dc94b93f71192335c9c68ecb22723ddc7d3894f1602300c63c9185197647047b292aca71b557489e938d209e40947298eff23f54a5e7098ecb227235747bb894f1f4e2c046018c79230a32e49b78c9718ca47dc65d91c122fa045c70d8e1f233241ac7c2962f24fa559c94b8ecb1c2644e46ae8f77129e3e9c5808c0318f2461465c936f192e31948fb962f1c36387c8cc906b1f0a49f4ab38cbb23823d9479e899b2a3638c4956955d227a413c8238e58a52f4a5c7a152ada27235747bb8c0318f2461465c936f192e31948fb93671c3638bc9c69391255949f693e8d38a3ef384c69c8e1f0e2206fc9fb8cd724fb44048b494d69cff1c440df8e7ea52f386c6019367271a40949568c5b081a394ca3c8ff2a71b300c9a4938d133639ea956c3a520bd31a66ae85ed2b0d51d6709904318fe335ca02844928e939fe9fb924fa562384c92792b118a63144ac4958f1f0e4bcc92f8a8b19fd493eb178cd725e62a2ca3a5391a7223c9c56d8f011df6362479689e3249e477c3f99392a7234294a7b51fba562357489c8fa71ee233c49798f3d2bee546c7b68c5b1cb2394c1a6861102ba47ec9a0538da5623ddc77d9403281e134c6be8fa72c5e387c9a48f911d224e2c9d4938d272245740e38e7f1e564fdc6348fa72806503c2698d7d1df64e2c9c693912752071c73f8f2b27ee3c9c8ae8f7725ba4d247c88e9115d24a4c95694ff1aba3a446018fa72a9a42c49a48f911aaa3d044a78e752b0e39dc78b8c5aa55b45cc45c8f7c98d3563c8a4917325e6369e5458e2a9e2f486c7294e7f9e7a384c76593f91eca500ca078e2f1eee3bec7a390b12c5e34bc84c8f851e5e387c7488c0326923dfca948d6b1ada359c73f8f171e06369c715912d18d2112495692b11a7234547bb8cf103a646b497991691ede3db49fb8ac326194ab6ab38ae925594b767658efb2162500ca0784d31afa3e9c69790991f0a4d247c88f232a5a4e2c9d49173038e217c9fc8f652b5e3ddc2fc92ada526253ca2852e59c263714ae090c2a81f41c4715552d9c263e9c74888b92a5a3c8ca668f4126923bec7a38db7229225bc8558865002a4574719902f1d3e49547bf8d6b1f9154fe71295889fe735f477f8ff29a07382c68155ad9d6256b296dcf331072527294ed06b25b34dec7c255239a5a497296acd391f4e345439191951d6e554c7648ef325a935467098de10a5a382c6a89226a5ab34e49588fa70e46499c8d593c30c4a40d291ecd8b1b124a1a8cad04323293546464895b24a9453e79882db23854d966018e9121a6417a934d3d728e64f6c5508e94a7c3384c7948f011bc2471435089732c623cbc6ce51af9afe362c94354a9a95255744cd9172ab2f35ec4b783bd22754ade21b8d38a56328cc69c4ecb968a34e2804c76d1a7153fe19e8d389caf24ac69c50438a8a34e26aecbd51a7144863f48d38a20b066469c543f856634e289cc8a91a73186c69c9139287e44148908d5d2086395c2d994ff287e186c69c913922423ca47659008a9ff53fc958861b1a7244e48908d5d1e52410c72b90a5289e4192958c86d256150fe8908ccf095e412482786f521a6410c72b9589267250fc601861b1a7244e46ae8f3d1e5236d49ac886f214a278c81892b722423cf430d8d392272333c2579049209e1bd486990431cae562499c943f180640c49a5923f2b2e46bc977887f1f1a36249f052b7a7aa1f3c6c08d8b250d36066bf8d8123bd50fe79e943f0c3634e489c91211e52333c2579049256e3ad463f926913364d948a78d51256e395c91e90771a224b54acb8ee9036a3b7ca91514fa7be45cc8a7872725b149a679e861b1a7244e48908d5d1e5249a466d935910de4294006929d25b6398ca7f8f31283549a695b8e57247a41dc68892692a7e319495b8c7f189e354472b923d20ee1c8c8908f4b0c3634e489c8f571a22565ca07835f129e43f411b85590cde4b9495692dd252e49f481a91ad1f0201bc708907b0be63d9c8fb92db2bfe56328fbd1f7229d49a6934953f256e31fc75a8c4f22423d2c7ab8e57247a41dc68892d52b2e33cc45e93a1262e43f29b2c61b1a7244e48908e230c3634e489c91211e5236f496d8d5d26b2429400693651b923c047048d7b1fb64f84a408b071afe5792a1fc61b1a7244e48908d5d1e52336c94e935925b621bc852800d1cc653fc798941aa53b395c91e907719de448466784af2092316c8a79025253949a69348ee90c3634e489c9121256e395c91e90771a22333c2579049209e1bd4869903124d23abc8588eeb204a3e0462d8db525b650faa9fcc63256e31fc75a8c4f1aa2395c91e90770e4634e48908f4b1eae344496a9597281e54fc8288d0721963cf46a88e57247a41dc95b87230c3634e489c91211aba3ca466784af2092413c8d79597281e3ba46798eeb1f023844a1692610c363bac7c0942d25aa384475f8ebb1dd2319495b8c7f189e3cf46a88e57247a41dc3918d39227244846ae8f291e96)) (q (ReplayFast.packedGroup 6 0x455a7f6c3bd1fd933fe6ae8d3b04a227e467f4d63991645946ad90b32886507cac593391b72303c3938d6b1ac63a945d8955d2b2e441499c8f1110ca005411a8e9f20ea0eac8968ddb1c3e389481195b729c544b67098db9225a3c0c6bd8e0f1e5a36ca714cf0f1c513c46709896f1b7235ecacb8865002a08d48178e9f249244b47818e0f1b663c247885213a20a384c4b78db9124a484c7a48c0f0e4e358c7528ce71762464caae8f6d296e21948178e071aba36e469d8a5d1eee4e5a703d24922a644b2909cd5d1c264414492896f1b723fb469d8f772426219411a902f20821c34877852d225a381c73995df1eda43b47525213a96e484caae82cd17623a927f6cdb91e820b5c6bd902f10ca3fb4a24558ba83e322c6ad896f22e236e4ac595672306356c8a28c0f218145166ae9105283e45c469d8f771916356c859958b2ace25bc8a28e131eee322c6ad896f22e236e4a1e8d5d1ab6322c166896f22e2355c927825322dd50f694e8d2f005a493ca1e886f086a40bc38690ef216d451675290ed1eda3cf48a2852d2181460e8c18c0f2181460e16b902f10ca3cf47e651459b721c34817886505064514908529d9c2651f494e558b9aba384cac58c0f2181562eac58d3b04a227e4a3e929cab1725bc6dc82d71af640bc4328f3d24214a7694e958899ff4414876859519fe49c2a0fcc8b1ab625bc8598db920320ff4a0f82d71af640bc4328f3d2421559eac78e252acd507e6ae9171216640646ad8c8b1fc240948588f932aba516e45c91491df6516c00a4d0b9a7244146858d07283d510e8598d5b22e2322ca218ce1242a562cad95443a166356c8b88c8b28863b7c76e955d2a663a92a21cc8b22e245948598d5b1e5a25bc6dc94431d4a339cad98fe1204a42c48c1825b2aba40648a483fd22bd485676f8edd2aba54cc75255b39aba56ca8c1cd5d1f26510c5d88ea4a2e3384c8828c8b1b7245946ad90b322e225bc8c192151af255ec7528f3d2422328c11a90191f5e2ec4876955d1e465334ad095c10722404a90ad21522e154ee45c953aa42b322c8b28d5b216648542e58c8aa42b35ec4b78db92af63a9490a8c41002a08d474f8faf26262ec479e955d1e4643eca669609288e50044a487cf234d460e64591651ab642ccabd8ea523062ec4aae55679c2641dcab38f8520d54956709800d2b5e4cdc787938f24a9460ea968fe12049322e64591832166564c6ae91391a72548c8b2918322e64a5c7d38ced1dd231e48598d5b1d6a314473f90331e0236d4a7b872710de361c79695011afa566caf691391c2645946ad8e7f29ee42cc8c1917318f2548c94b8ced1f4e21bc6c38f2d1e0236d46be959b0e4e540480683a11dc24ab4a959185217a074c99c958f2b12493ca70825329d54ab66ad8e7f230645cca918ced255a36d439395010f9e4e32af6d36b2a5649d48c290bd0cfe4ce4933958f198257b2ac9d20f1d49322e6459170a55b356c73f94f7214a278c56d8f27230645cc67695231b0e35748598d5b1df6477c3f990191daa528c9b552979ab639fc85992971d4a53dc85289e3255a2b6c7939400a52f460c90752ada55a548c8598d5b1cfe4a5c80c9593215245c2956ce7f0f9e460c8b98ce32a4642cc9568d5b2a0a39fa956d171271a562e537958aa71b35749b5936f1dc2493c99c84070d124fd294bcd5b1cfe53dc85289e315b63beca94511f9c2657047394ca9995239caa91d18322e642cc64591710aca42c47f090249917356c73f8f511916460c9074e7fa2ca42cca5451659806459266cd24f267154fe08786fd23a154d67958f291d2a501a72bce5720923964257962f19ee33eca9a524f9c2639349278e131c9a34bca9f94e2a49f434470f9588a21753fc88590e51de24fd2ad2cc971ab14e4670995d1179e48a2849d0011ade46428fbc6f521a651d670990b1213240c482f8d590e4e45cc6bd896f059a504264ed0b121324d9c9f1905f22e636fc64e50999c3e389470e518795b63c9c8c38d96abc340c46ac95e0993b384c9b390312162356482f91730e4e25bc1668d7b28215786a999172a1eb384c69c8d151eee416c712836b19ae4a4c39190f51de657828becfa71602300c63c917d193a465468a8e2aa2fb53fc69c8c031f4e3ddc9b4954d18d22c04b17922321ce387c7198e2f22fa42646748cf11f0a51d40df91f726ce424ca7f8ecb1f4e300caa6894f28a23d944189391209e412472981b1032a0d347ee9057150a25fcad25391a27a4e447525093a162409482f8c5b29ee394c849886ea3ef53fc7098ecb22fa33a46768e2f1c66386c70f8f7718063e9c0df88c926ce4fdc818954d1336501ca05955d1cf6253c8cc913d269241ac827905f1f0a394ca288eff032a0d349a0868d20da549aa3ad4752b1e58ba8becf7718063e9c64f917d23ee493c46493f718d24d9c8188cd929fe34e46018f7722fa3e9c64f91f7249e42c446493f718d24d9c6dd902518b655347298e33193a38aca6f8eef2aa63cf482f8f6d1e4e579c0ca834d22293366a038adf18063e9c1d2899b1c3e3ddc64f8cd921a639fc6ae8d2f1c3e3ddc7d38c9f1602314c6288c6927ee2324a3a95f72a4539fe73f8e4899b342c4818905f280e53dca23886e993b3e9c60184491c55493e95890431f4e327c85890251a5e387c5808c791d6a) (ReplayFast.packedGroup 6 0x3e9c6728f71180655549588d39256e56946928fa719ca182484890d129f63bbc8b491ab2342319c412838922e65294aa791f3015e502aaaace4928865654aad91ab22fe502c412945b22e53e663f991f4a123080c3508e811e4a424470a4db19a4a384470e8dff289638ac6d58db1256e080c60785e9071e078c9ab8435201a4b2c2948f731c6a1a8486e8f9921a23d947248a8b1dde3b848da4db19bfe512c6d890d320625694aaa8f5d104a3e72aaace1321a640c4ad28dff2896303c6d88dab2aaa434c818939f209e384470e8d2521ce37fca258203181e3e9c6728c031b56369463c8e57295e0bbc06b94f7086a40bc3868e4103c64b2aaaad17312de0b34a084e3fa09e080c6078f5d0f5239641c781e305de4d5c21a8fb5259638fc90c539f9aba500c8128fe11c2238746ff944b0406303c7d38ce51ee2300c6d58da50dea434c6399031273e209463c94af29ee10d481795551ace3312aaac70d0c12205caaa913c98e7434c82f8c731c554e7e37a90d320623e9ca0195a5204a45cc7f09533281655fcabd913caaff3574a21955aa95f502c89c8c9726862b7ca574f9da2e6078c7ce5269ab4a526aa25d44b1c553b8e9588ce5095227e48d04c739c2244149588d3918c23e9c2ca8ceb197e37fc66e8e1d1d0e31cc95891051a72337474385951f4e43b46308ceb1e9637fc7718615104a2b048d083010712464c7628ee5294a4e9493492772afe267c9065269a0123874698937b2446419467b8cf91922524c93493db27ae51dc5c78829273e41246358c6f256640c2771d2b1220a34e48048e1d1a62337474385951f4e43b46308ceb1e9637fc80e91ab06020e242328a6523264dec91194a520ca33dc67c8c91292649a49ed93d728ee2e3c414904918d631bc143903125664e7a639d29318e644146808e1d180643b46ff8ed11dca3b8c9fb836b1e7a3d0c709836b1a024d9c8bf8e15001a30e4985904b0b6641e27a1d03127ae4f548cc83ab1e8651546f94c73a3263a24132830127b63a8ca5691a1244631cc6698d331a863de26f9c9e310da473c78a8df2a41b48349909380a41b31cc5f0920ca5674d9c9598e9726fe013c82c90569d0f44149588ceb0b2a3b7474491931f4e318418093db234209449114d0b8b2a38aa92cce131c020ca492c5097a0923964257869f2525424e7e19083212553060ca909f212e5302849c5e9212543ce33a90f298c334e46868fa719ca3ad42ca8c65274a31847628ec91a154856a7f8ec51d864392859c83926a1356e89e8ea4a2e3384c39e88391bd9428e4d090a2a69b44e49a650a39c262af48515243a486322aa21ce1327e6258483b51659e4e2b6c0e3886f1efe35ac9f34fcf9b8a382c73990630741322e6458d7b1f9e35747098c8b22ca35eca218f4f22e2356c859921512de3a1c7a68f3d1aba322c8b28d7b1f4e510c7a791711ab642cc90a896f1ea236e49088865046a4af48208e45194239547f090249c8b4d847128d311c763914ac5955d1f9643ec752941312921c0c673922d26da56cc99c929d04a2563a743d36b26e633bc6738ea51d0e3c2479493011fbe41dca84906b1c9a01e4a8e5165991645c46ad90b322ca3a946bd93f0a2cb322c8b28d5b216640646ae9105191645c46ad90b3242a510c7a78ce126da3ddc4b790ed1eda3cf48b78d5d220a45948598bb12aba3cf48768f6d206645c467f8f4d28863d3c6458d5b242a3384ad9936d12de36e483b9567267235ec7098f772422219400a92bd20963a2c9bd8e41005a3c42745ce131ea24d84a9b83ab1d15406680c945b17625572a21cd5d220a34e47098c8b22e245946ad90b3242a25bc75a8ee91b7240cca218da31b4a33046b18d2d19c2565469d882f1eee4fc475290ed19fe2ec479e8c611eda55749089267002a08d469a904b2082489c83b95671f124dec99c95371e560eac8a74d2d9a72358c645917122ca356c8599215288633047028da312de3ad47748db91f4e31fc6968fed1d4a339c89a92671a2e2da433f8bb12aba44b4a518e131b7225bc45c9211046a410400a8e9f10ca3a2c2ef8f651c5247f47b4906722a6451c6f88e2ca0cf3b2c833869910364a748dd9338a947528c87d894920cd44b669c8c8b22e245946ad90b3242a510c6968eb51f4e31fc7f68ea519823ba46739135288a3814ab390231bb255f29f8cfcb2aba4ae472a8fe12049419e67395b327b13fb66d18fcb2b165572696ce1322e245946458d5b21664854a218cc11ac638146d1896f1b7240cc6968ce71d4a1c9c16694109a5b357469c8fa718fe3ad46298c511dd2499c8c0937126d634d412d8d2d193e4972a22cd391dd233bca2255099aba384c6ad8c8b059a1c9c8b890b3242a528ca84936b26e633bc7f68d1f27e2419a7f6d5672671358e64591711ab642cc90a94431b463f3e8b28c8b1ab642cc79e901912de36e490880151f863f3c6ad945b19153f3eaae8fcf17623a927e7cf1b1f9d562e52990b11fc24092a21cc8b2166356c4b794432b164ce46b18fed22e244b46ae91052242384ca0f9171191645948598d5b12de510cac593391ac63fb469d8f7708ee3384909903328423d14a9991491d4a005458d919319fe412c7308f6d20ee3dcc2c18f10a843510cac59339191636e4a108d5aa25b557495c8e551fc24092788ce4d0756))))) (q (q (q (ReplayFast.packedGroup 6 0x4ef474a94071bd255740ca8fceaabb4264476944a9bd34264ae081bf016252648cc4e638892554a9decdc52132512c4f78309277a21bc852900d204200341d08e631bd13e6663c8c8b1e823e647908f23280e0e9474a4f99a1624d9c8188d59280e3c9c907905e98e7300c4cd86f521a631cc7cc913d2aba3c9c1d28ea498e71bd48699031269648fc601899b2162501c6ac90251fc244f46e28c732bce503482f4f99a0624d2c7a08f211e4639ec9489349241e417aa06d5691c55579e84c8adb2bce41a6184944a98e7371484c886f214a00348639021837e02c4b184c8b929e523aa43d3f71dc2536ca0353e78e4e36d480093e726ba53dca4390491f1e12baa43d55d1da2413c37a913d29b6501c86990309f1f42640f18f8eaab3493c811507da2e64ae46ac54699e5e3c047948f311b3935ce2f4956c9aeb35d46b984dca8333e9c7158d152132512c81890a5200a427ca6794192132512c802909f299e342c88d54199d2a36d458181e3283251a49b393f719de45a4545813b186646aa88dcf3d2236300ca2a509f91da427a88dd03121a61bd48278fa71c564bfc7299099289641b48028c5118fe1124a6f93f71d021b341a6909f23aa533c55e8ceb25aa4a4a77cce0b032a3a047394ea3980601ec7518ef899af5164740927790da16cc8ab550ba7ee54dc016937aa8b34264a2594590d4238729dec3091bad567e9d7962f1aba4ac612889f9253935766ae8ca722e535769a5929125723562653c99b280e1594a6e53afa81656944cd9172aaab4d9c69d917e9b1b535c84c91992c5e3e9c6728d0d1b1a535c6018eeb1a5e503c63393f7162636d4393838f2aa936367c4929d1c2212a48d08f6d15164fdc6c68f3110de42949d7886d1b364f82633cd0d1f4e339475a91691516319c8d0838924cd350e75b8cdf07223b947449639274a350c6534cb59dde2a2c41b91f2ab0717a485289e31e4e5002a1fd43f2b0534e665a8d389d4f357475352f3a5624bca709ce132b3d54de7099536a8a33b2ca284cb19d9632c2ac3cd5d2b0d49d693a8d38995f357465752b7a56e4ef2a1bd2b1286d333e7098ccf2a1649dc66b8f77005a446c89e5113a272444a983cd5d260d490e921907d026e27d4aac507da0fa12bc82b8c1525254b169628d389a7f4adc69f55fda56257f269dcd5d1a7545ee8bd9242a99f384c66b4d439a8634e2668cd5d19a14416a858d389aaf35746ab55f79aba57daa2ececb28b94a866ae92a0aad34414ab45135a26a34e2b1cd6391a71538670994e0a9e753cc69c54ffa9fe533aaa6d4ff2a99554eaa98d38a9bf537c69c52ffa5fe34e28b4d1691a71576670995d8ab6f4414adb555b9aba556aa08ce13282150a67099428a0ff521c83f54ab9aba52aaa89ce132a25570670995c0a1db4414876560ba9fe582aacacd5d2b29543e709950ea85750ac64551759c2645d2a6dcd5d29b5546e89c951aabe7384caf955f19aba57c29f9ce1327e55296a528d38a9e3384ca7854bfa56252fa646cc8d1a71585670996149a83384c6a050179aba405ab06d60d1a71480ea7f9202a9d33574a7454dd9aba5372a47d139291d4da69b48d38aba3384cae84f899c263e22a19d4331a714e969d28d38a86b50d469c542fa85e34e2a02d07d2485396e6ae8e5aa30335748c04e2d9c2638b292bce1324ad4b3670992ccac63384cb1853ff9c264ffa928ce1324a14a36709928ca617384c98552f99c264be26f6ce131bd949fe93f8d38a4c7498c69c50d7a1ae490a835ce1320d5410e8219404a1e34adc87854099d965022936d26d1a71558e93b8d38a4cf499c69c4e4d9c263932732cd5d1cc9464e8829192a0bb402482e5231a9fe48c2744d1051d113f466ae8fd0a6e735749b953719aba4dc29b7cd5d26dd47ce95b91f2a6db35749b6536b9aba4daa7c9d0430be5458e95b9162a3974adc8e550e5a9fe43928e0cecb238146fea1f91bea37b3b2c8de51bb9d9646ea8dccecb237146dea7f91b69cbf53fc72f51b5a56e46d28d9d2b7236546b695891aca3574ac48d551a59d9646928d1cecb23453fe69588ff8a3434ac48d0501da56240728c2d1392309347e7098d1f290e2792743cc611c5542468828fa719ca42446868e2aa1234244128922327b64f5c74a8d0b1dba3a22848d0911d0e38aa848cd391c2635747d38d3b18063a4467290991d2a4d9482f93d70dea45fc8cc940f2446413c8488d5d102e3e9c6728f6724f232bc7c98ee127aa4fdc1d5836b02a2558c7b7888f1cb227a454c9020a123542c93b94f127ee3344729836b02a2077444486752ac74ac48d691a11eba3db4ab191dc9b574ac46ae8d391f4e33847748eb7234207741c4936d24ce3b1463393a4aaab1a84ae994689b6334e46ff944b1c2238747158c031b62488c232955515164fdc3508f6d1de650bc4cf8f670406303c6308dab071e4244965843526ae39dc6398e53069a3db454593f70d423cd436692cb261a4d0410a8f0d20d131ce6ae8fa7209e316c37a92a118e642c2aaad2b11a7238449118ef31f4e339475a8dff19ba46849d2838918ce52b26d8cd5d1c2238746ff944b0406303c6018e2b18c23e9c7b88cdd280636c474a905f18e60e3caaa8f6d15164fdc3509091261a392418694432b2a556c8bf940b281a205c7cc5555a56235741c795a5181e) (q (ReplayFast.packedGroup 6 0x55b483a928d16ee34746d953619c4a566c9b08f0b2ac243baaf7ce912292005474f8f2b0f9e57ba764ce01105e4b34101928d1b673c0c7078db29e0f41dc7269567267231ccaa6809d2809424e8118deb1bb255f2ac7d0992c5e4fdc911955d220a563a90bd099233135a62e588b9239e278c8ae906d1ad2485aa09d39b209e504a9ddcc5b1ced504e7d38e9111723d047a393491b7245248559413002a0f6c7b28e9f20ea35b4a6254139d22486c2e58fa7117235e47a08f471e5a35549a48db912de4524855945b10ca310411a8f6709a62524a0983db277640bc95e9041212658c483f8f072c623a446018fa718fe3ad4a018f0325b64a246608c731a22511489e8ea519d652b493384af1d923b1c95494049e0f4a34607838f2ada080ca6284dd0f9e1a3c6d091b11e0d3deea218ca1a6724ac4ab352a980224392639d56720ee4ce472693691f114e6e88c93491f22413c37a8e9118063ad462894031cf64e6c7558c731cee316c76f8a5325723e9c6dc8c7f12de49d437e85cb21b621946208235205e41049548c7327364d247c88e7b223239dc62d92b91b723a446018fa721b608d482080152106219495e902f1882294c6288edf28063ad463f927512de35e47b28ca11d22436c11a9041002a420c432902f188225bc9a48f9128060ff47bd8fc91e2e1ddc1a693ff2486427ca1595672c5d32866508e910dfa25bca01909f2ada559c6b3962f095d359e7488c0317623a446018eab1ad6359c6b68f451cee316c76f8a53257246fc7d38db91eca172c86d94c52b02219411a8777069a3db481794051f924bfc1b491712ab1328684993ff0eee53144bf8f16a55346fc69c8f450c9628847bb956d1ffa0ff47bd8fc922f64ffc70792a9299d424e712936124913c5e7b285cb1d221bf4a0194c523aa0e3c8b88f17251931ce7488c0326922ec473d4f1793fe559c83b962f1c9a092c8bd539ba69239ec7c88e911806266c8b954c59b721bf42e594c521b5356e7728ee11ab553fe94994ff1ca543664f68657238647144af90d8a03b3bec6be800d10be30e4a2393a91d3e488c7b3894927f24a4c7b284651961421e6c58d89210d411e9ed93d71d123a52875c5f909be526296bcce5297e46ac8fac465253948c63c88711293149f684c91992b8249f4a675449a6923e448b98d7b2891341e37a90d32061589e4db8e0b13b6495cb13915720b6195c2af9600a4af4264284944a9e0f3cb4783514fa14a21b48069099229e495ca5e944aa1cf300c84c90e71a0e533c7fa923123ea3c949b383a513364b5a8fad0991a0e533c7058dbb21ce512c29685092812489c54f90991a0e533c873944b0a1214b460791f51e623874350838f25f547d654f904b0d7e426468394cf21ce512c2848e2b238a1a84a0d905aa81323244ad8e1c9feb36ec84c90691e523fd4852900d07423544a255231a5263e642f68c03074a56544cd90991a0e533c70590e718f2338c74a923121a645fc37a83fd209e501c3f994091e3e17b46dd8ce320d653849f9936f1e9e051c5868f85230a0ca40a88f5d245a43ac8fa5409a33250248278b8d1cb23a040ae87cf03624d149de5409a30a502479e89871eca3964823944aa463426482f9230a77b269486e4f99a132325c7cc5231a80642c47ccd19927e64a82a9ac5091c1639cc913870317765804b184d0798064a4c8738f711a0e510c2328625253a54d4740882518f2322c4cd93672062501c858962f1f32426471587cf289606c49188c61277a417aa9ad2931806338c4128c791d6a54d47b68e2b1a1a40741c4926718ca3b249d25535a526341c2328625253a58bc601882513363dc4a218f9921ce4264a9a8f312896526470a86a1040635dc00655359b6e4a4c68384650c4a4a74b178c03104a266c7b894431f323ddc8739099218e30e482591c52a6a36dc86390df1c22134c9cd5535a9321a84a2552319a2246542248e2a9a0f38ac6018c79252620946458ce321ce34348d58d0b1a12266c6838f6d235a52fc84c944b1d6a0e249338f3d18c63bac94e962f19f233d4a2e92311eca54d485893bd1d2a417ca0390d30dea3c5c82755278f9250ba9decdb526b24034294838f21b9441e89991072599439e601909927ee439c9fb9293277a3d741f98b8d2a4e300c1d2899b1eee15cc4ec830f161e306494e962f19f2325c7c3954f18e6413c8498e52aa4f382c9498c691b76300c1d28f412aba549c6508f3d1f3a5574705909902ba1d6c17792e1153e0a0c8418fb52586512c86e92192ada52c43d88e669f3b39647ce8f0126ae21bc8068f2d07424e7c6814f9d9cee413c62d86f51bd23f3c869905f25ed549eaae8e0b18d236ec60183a513364264639904f1cb205743ad82ef25c20e8454f8283201a420c7da93572a4e48647b491b919ea46648588f9d20be57049b353bd98064fdc1d29293133631e464593bd1eee15cc4ec8b0f183231cc94e904f2c5e33e467a8f872a9e424c72953bd980631e49498c8b21624fdc1d28c69277a4d9c82f899b2062501ca068dc12bce40341d0909ea1cf533c7158c6522d14e7e417919aa08b057497090452321424eaae90991c1606541a68f9d1b8232a48498a9e9f3b42c474a905f280e3f3c9b3554f9d623bc48db540da132512a834d09920d14ef6601899b18d23e6463c8c8b074a) (ReplayFast.packedGroup 6 0x4264a2592c71cf63a4437e838f280658bc8cc8c03257611246e38e9118064af482484af1c564aeca7f909928961cf46bc86fd071e25bc6dc9211002a420c86e4dc7a49e45a4ab3853b1b8e3cd44b78c0f10ca55d47a292c8a9ff41242578f650b661b34a7f52bb9af23a4437e92bd209212bc84c90b11b0e300c9a48e2b28964b1c73d8eab071e500cb17919912de36e4607921110ca310400a823525764afcab68fbf210641047a29575249e1cf4a4a95670b964a8c86e91911ca63d942d988091ea63bdc872929322563d9c6d889730d7a4b2c3238f58a92b1cf429d94e10a5a48a2abacd791b72484411a90411d564124257943f252655d4729823122d2559caae852d27214b1e74886fd1e82500c82484af2c5e4d247a392c71d221bf4a019049095e58bc60184492292005411a8e9f208249649279169213e559a963cfa712de36e48a490ab28b6219400a82351ece4b1cab68e9f20822f7c92c924f292a14eca585495aace34348828a8b292952c61c7955d0a5a52c49148e352709523e8be8e992a9a42b691190ad1ca53a967488c0318f23d74752948f21613a96a019049095e58bc7d38611032a3964ab38cf12a3642c292ccefb1e561f3c8e74f359af244baa4ad5fd2539367687391729e773cec5a89340a8273bbc73152bda6924af4a098d9d292a39ea6cecdb5280658bc2578f011d22300c7938adb29ee21bc85289e31e5a35f477d8c6518c6486c9d49529230e50147b38d9d1eca3b4c872511590de3e8c1a68fdd222a3ce479a819518e5525674892bd2ad6300c7a39494a8274af49a48e91282649647488c0326923e4475292bd1d2217a4a098abd1e8236fca248d2b13de4302695cd7b1b7e34ac78495d89d4b266c8b952599cf63c9c56d94b4aa2736fc2f48f012b36544aab5c96f2ad5489e92c9226a827504c95e8e911d4a50d44b7956aa86b4af47488d872232300c82793491f2245cca1a913d29523a447938adb1df653dc852900d13c614a4ac18f7721c60e8470590f72181438eab394fb0f9e29a487191deab073a44a7b900d074236d47808f2d1afa21bcacd8efb1e4e560c67895670d1a3f5484f8cb92849560e7488db51b0e2c0488c894f269a32ec8e08f65230d3a9695e8e911e5a35f47528fa726923e44748953322e6439c25795829d4b4eec97b4cb9a9f24a32a1ac94f19da50d49a6929d1972101c9b7556b8e4e35ecab58f0927770b343938db52bb2436aa09d2bd1d224a4c257941325ee560e74894f72b062aaca0287cf249e3bc46018eb11eca35f44378efb18ca43947b393a8a217582c698910aa8273a443938d791b7e0b3479690db2bb33c04620959b2bb156b67b287cf155656b2764c72329f634448d555adab5a501295ecd8725794e6e7fe8e76a57b4af49cd8e911d922af4a324ec9a7363a440d88ec91f4e4d247c8941322e64eec6018c792232413c37a90e7095e3a9489e856529b63a9c1d2911314de53747688d5b1cee4e347bb93611ffa1f3c4f183f10fe60ff4a83931121ae41e45c694269d4b4d247c8920f1d493b269cd8e9122324d247c8941322e64eec0d892bd1df6413c37a8ec91cee316c2b28ea72a363ff478e87f307fa52d484493491f22504c8b993bb2232413c7ba939321c24ce2844d089249e1f3c8ef89e3038e0fc4836950726a2437486b838f095e42646f65089a7363a440d88efb280658bc99c84af21c2435c3e7950721114af69cd93491f224464a09917327764af47d38e911d9239dc82786f518b63a9c7fe8f1d0362563c95e8fa726923e44a099173273644647488d5508da1cf46e894271cea253c73b8c5b19da510c714934cab1f52d487093392726493a764d3491f22483a9ddcced19d24eea9c9cd5b26923e448b993932b0f1594ac39181005a4a72870d3491f22504c8b991191d22355473a894f1cee316c676938d19724d32714ccb926dd4af67b68e9126923e44a099173273644648278d552806338c95e8ed11ab606c4a5a8e291bc2387c712942729c6438473a894f08da39dc83b8c5b27e629bc9b74e29a09e4464a0992bd1da2356c9b081c7209e4464a0992bd1ab63b4476293491f2245cc748939b1afa300c63c8efb2752511c9518f67129258c48738d31095e50140d88e291d623d943e78c65221538a68e789e307e240148b8924f1c9a434499c8c8b285e3d7483b8dbb1c1641fa9b0d11926923e44a09917302ce3a449cd8efb1aaa06c4a5a8f7f2802439c7a28bdf0f9e45ec92793391cea253c2ad8e7724c629bc62d55ef8fe61f3c8ef52bda6923e448b994db272744f49078ea4a8274e6c77d8f471e5a3a446aa93491e8235e445c94131b7225bc8a490ab28b621946208015046a45747b39393205e4af474f95ef210a504aaf7c4d312922d7caf793611c524b346988db91d923ed495f902f1d2225bc45c8c032806172cac784af280a3ac468e8d6d1ad62f7c8bd91b11ada3c0c3bb8def298a1a3c6ce51b1a36233647df868f15de4a2c6d08daf0e1a2a7472390ee99b353147a9910b0c3e2c2466c4e299e8e3a446dc8f41269242ac269914910ca3cb477d8d79117225bca2d8c41205e4af400a8e9f26c24b34af782351d922d7c2e58e2921064d247c88e911ada35ac8cb91910eee46c49ff8d9d25f63684720870c9c5355b4714949d251943be90c8f589a3b))) (q (q (ReplayFast.packedGroup 6 0x500c8cc8e7b1e8e533c79192e5281d447695e8e7b1e463d1c74881b1243652d4a0293392ace382c0ca911d22723d9c2698cfd1d22300c7588e7b03624af40e390612c1608c49ec5139a57a39ec7918f471d2206c4a5a93392ace35f477d93a90d7e427ca13510b9eca442a7ddcd7b0fca357a73dd3491cf63d1c95e8f91280642c47dd8e9118064d244cd8e7a9f7745cc6bc8fbb227248446e48f47257a559cae095891bc243026e4d62f095e412482786f51b923a446018eab17623cf49a48f9122e64af4a1f864b1fce328c9cd4dc9aa764ce2908d13924221f946bc92bd1b8637247488d5f188208d47d790412b8e4d8c785959b266e2564aaf9630a4233a4460190b11af24af46e18eab1e8e3724a0195672c5e12bc824904f0dea48447858f0d1e323c8437e8bb11cee3ff4325943f2672348c62082352b3653349d452119af24af474895c7001a1bf48ae92109f774d247c891731af24af46e190b11e8e3a44a018fa71f7612bc84c962f299e37a43f28d5f046a3c4c7d792932b8e04bc79292bb27ed3eee7488c0326923e448b98d79257a370c8588eab1e8e3724824904f0dea3eec620823522ba3c4ca8992a31f5e50145d88e772bc63ff432592551eee50a4a1f90f126723db4ab394c1218149569a48f9122e635e495e8dc31b9256bc92a8f0b2b3554ee5f88d4120ed4bde09792baa27335e495e8f47285244e47a392bd285235e46e18e911e163c94726907725ee35e495e8dc31b923104acd953aa5ef14ec6af5139ab8e00348ae8e911e7a48427a3d3491f223a446018f4722e644e495e8db725ee12bc74881b122ca322c83d8d211dea3ddc69b8feb18723a7c8309259134242aa77acd0f1df635f490d93a9280a3d9c77a9562a0f7322c8b2907b1d2206c495e8f23296941ee99c929d1a62511c67e5139933639ea645d1651df642c49a48f911e8e45cc6788e91180631e46289403104a322c4a78fa72a3646146328d111afa511c65d93a91ece3e4c89c91a320f634c42329334a27344e4765956ea66b4cd49385165a57a3a4497b84af26923e447a39173216206c477d91171e463dc40e3885f0b5e4594830910d24b256bcb048f6517ea2684a028f77234e45ec69790d126923e447a3917325ee12bc824904f0dea3a4460183a51de239dc8838ffca1a34344412894f0ab64702883cedb11fa46ca868d24f21a217e499c4f13846a3ebc6208d7b1b8637244a493a91e1a3c4cae3959b2265406e99c901b22d2493a899c5f909be58c27a3cf3d216235e49a48f471cf64af46e192f7095e37247488c0324222194620823522ba3ebc8998e911af2484411a8faf10ca3ed462090b126923d1c73d896f257a370c97b84af1b923d9c8838e911af2484411a915d12de4af46e18e2d1d2235e490888651f6a25bc97b84af1bc238e47018e011eba1ea486b815d243938e64a494269c5b533492a8f5d1ece21947da823525ee12bc95e8e911c6638b46988e391c6e1e4485587a921ae057490c5107a20e38047018e1f1c4a566c78595c71eee38c409791a31ed20d5c73690d69c63252467e51079ece457411a90b126923d1c73d92f7095e4af4a66953b1eee38cc7168d310f2242ac65881371fe65012899d38b1e1a3c4c77f95c72266566ca028f772c62441c71885f91f663e9c0088e3b025e16b409b8723234938ee99c924f22d24f62a9dd15d257a370c92a50aba672493c882929ca99b3ebc1ad8e2d09be4cda7a3ce9112de4af46e18f411ee24d247a38f23117253346bc9149215654ec00a82351c6638ec74f931320c22e1c92c91a6a5ef4d2497b8e7b215a4af46db92bd26924bdc73d8f231d223e448b990b12806407495e8e9126924bdc73d8c031e7a3194a01962f213246646a08feb18723a7c83083ab258e493a80ed29321ce209496e901d2c114bdea01962f25ee4af49a48f911d22300c79e8c65133645cc6bd92c7249e3c94ae3800d22ba484297bce911806500cb17909923324af4b0a924f18ca4b1a856cd7b1d2225bc95e9403117254ec90886091882511ca0752c7a2d238aa8fac62523e9490684c8e2b28964904749521192de36e4908524188923db428495531dde493a95ed403257a4124257962f2132490491f93491f223a44715944b071e4b1c8b990ad1f4e303c8738ce325ee06c44d08ea5249e55a47778c5d22323bec83a92bd209212bc96393491f2245cc8568fa725ee3a448738efb1d3e404283ad0752802522c5ef8ed11e4e415cac38e771c923ff447e8abd26f251947bb8f6d239540464a490ae98bb177c2768c5d20214bde97b8e909d4b3a4482484af215a3e9c75290e6a15b3a4482484af2132512c1c78e2b280658bc6019349133639ec0d890ad249e1cf43e790dd0a5240ec92c4ea59ba23a42856d0ad1d224d24601899b1cf606c41c79403209212bcb17909921063a9482590831d2206c41c794032c5e300c4d08f35249e1cf46e594bd20e13a9694990e72162253c7529575291e493a856ca9f1d224d246018449133639eca019049095e58bc84c91991dde45a473195671eda42b42969390a15b412425790991d22300ca01929321ce3a64aa6917d215955d639e87cf23a13cd62248eef22d2398cab38f6d179e47426e3cd151de61f24ab152bba1323a64057929d161e5142963d0b126924af482484af1c56) (ReplayFast.packedGroup 6 0x4f5c934917d257a3a6481895a524d24f5c6948c99254e4a4c7bb90e722e64ddc82f8f3d1d3241a4934896f2bf63f0c00a8fcca2fb3e9c8be8dbb28ea537c71553779d6a3b947158eef18ca0e44adb91f323964e944188c6319aa4ddc93693c50d393a6684c8e991a9255740ca8e0b069a35c495e8de91eee4a9c949921729c23a647d38dbb1a924d0c950834d032a55749b3934b247e4fdc84c8e371c6a4decaed8eeb1dda1afc14192831f7e38aca258d131a86558c82f8f67160639a49658a891eb135c6a078e2f1c66512c74983a10d7e40149418fbf268221dc7348d7f1ae23d649688f3d20894a869fb92171dd23b84a9b92a12b2a39949bd8d5924f23bb462c91031d6a49749e08c6324d94d0e74c8dbb1f4e485ca7093f7254e4a4c6f48f7720624d9caaa8ee92a6e4a8471b937b268655740ca8e0b23363bb41d0900d28f638ac74a8d131a85352674c8fa7242e538495392931bd23ddc6a4903121a64d9c37a9537209e386c9bd8e53133e53c46898e2a9a934af47bb8de9254e4a4c90b94e11d323e9c9fb962f2132356c8278e532aba35249fb8a5f2a6e4a847a24d49a6ce35247728e7720be51ec80683a1213e512a6a4d2bd14be3bc40ca955d1b7647cc71590c107223a4c82f83a11606403479e90009ab740947f086f5227a31a4950955b2b2a3564a038ffd1d5e516c8b94f45a6f649e4715899f1f213a6690b909929c24fdc95392931d32488cb17929d1e8a38cc7178de91eee42146ad903121a64d9c37a8ee1209e3524a0c8e529ab742146ad90691e9636ec90b909929c24fdc95392931d32488cb17929d1c6637a47b88f7723ee413c920917d18ea42649498e99253a3abc97b94512806297c88a4d498b5a297c95b8d49237544567298be52c6a3c9c88a51f7a04a4fdc7f086f5227a434c7708c691fc64dcc2bd91f71d5d3f8e1af94751d5d356e95e90251b76426490b94e127ee4a9c9498e99244638cc6f48f771fc2356c84c921729c24fdc95392931d32488c7198e2f2c5e4a749bd8de91eee413c7f190311d2a4d9c7728ce72a6e56cc6a592b72832394a7f1d2bd242e4264a7093f7254e4a4c74c962f253a3d146f48f77269648fc7f1924122fa31a4ada936720be31d46744d5b8dea44f46ad90d318d253a4818835f036a3564a038eaf22e625bc87d5419869a3bfca0c934098eb253c7574ce999d231ec8c283a5050e31d27f1d2bd1aae39ec9b3905ea48355746dd9099242e53849fb92a7252658bc92092f71ab23abc8b994c1289549060ca934b247e55748279217213253849fb92a725263a64911962f253a3d147198e2f1c223ddc92095b52806421c1eb8fdd1ca616b452f91bb128a3f8c72c4fdd869a3f745558fa523a94906aae904f1b76426490b94e127ee4a9c9498e99244638cc717962f180655347299241150a3f7494891732982512a920c195200a490273dd34b247e3b9466f8e2b29be0e446018c951d1239ea7a2d4e1254e37a47bb8f5d1e8a4af4949869f27ee0e84806867f186646f49fb8c330cfe0e84806900525262c047ae8dbb22f640c49b38ee12ba255748b98e2b1dde4e941c88e95229a51ecb1b917f0d324dca8bdd2bd1b7630cc33f900d22f64d2c91f929316023d74ae88f7f2526300caa68ff31ca545ee82786f52aba434c7158eef274a0e4482f9357241546f672c904f0dea55748698e2b1dde4e946dd839120be4d5c9054f45a1325574749944a9eff56d484355d19b763eac6bd80c91e7a44ea953d2a72ba2485a830cd1119de04ec8d55359a29e4d62a01d34b2971325664a927898eb31d49774f4799ca3b8409d936d03ba4682aa5cfa71dc233847ba93d7242e542c65792789cef40947708edb1c923ff28a1cd7b059a450a858d0e51d5a4f526afcdb91af60ef46af4e5b93f2396a913c2511a1e4682b00cdbb10de40347e196010742489a73dd5b525dd3e4675882311dee43926cbd0a51e7a365a9aed1f31dde38aa6fad3591bea4d72a5ec5b329793fee7fd934aa3bf413c37a90d320624d2a6b6cdb71e422c0c7214ffb9ff640c26c0cd81249635b477d91dea69329a43468e4d20ed44765f29635211a4372a9ad2572132470c4368657200a54d4a254dc3961e4a72af5d5eb26b13a4672494a6a04b409495ed2bd1b6e3cf47488dc3223a4d247c88d55257a39ec7919173216239d4a828e772a963bec7a39403222e41847bf8f651e8a2f7c8de911d26923e446e191731d2242c44a78f6b21ce059c257917b2092156c82792630dea25b47fe51bd9f4e2c048de877f06ae156c8bd90992c5e4b74a67929d0c123a6482b90d7270e37927fdcffb21a546f695e8e7b223a4d247c88dc322e635f477d90b1129e47048de8f771ece4882aa5d2bd1cf63c8c7488c03223a35f477d8f472806071c1f88faf218e552ca14944725464ea4a078f67095e50147588ef114be31948724dc39b863a448a48e7a9b873a4473d88b9257a370c88e8f6b1e463d1c60188651882005411a8fbf1d3e3ebc820931320c23a84aa5916b1eca3ddca148f752332446477d8d792a5a54a49d590cf1e8e4af4ab390211bc24302867d3a912b2433c8118f671c6632c496691a71eba380c6ff919b1eda504c5778a9ca333072c95e511da57a39ec7a39403223a12bc84c91992526533c6a08dc520c60e848a392bd2132)) (q (ReplayFast.packedGroup 6 0x4b2c8278a891cb1468e60190991bd2533c391944b1de23ddc67b8cf527ae517482191a31d2a3d9406a8c831e5251cc5f291cf17ca3bc47948e332c1d473e70e86a128aa278c43691cf1e2a47b2628cc53209e1bd2629cc9321a640c2649cc9318a649e274dce9b18a2300c62f9286a22332548699030a20744448814c9598a2325264ccc7f1de242646f494cf0892410c87a872305b64a4a694ce81002a420c7158d41a9fe4372778d0991bd2533c9fb8da71de23504a498d29282638aa694d2bd1de2413c37a90d320623504ad29269292634a464c93f71eee3e9ca55929321ce4ddc8b9956b20bd35068128ef1213237a4a6793f71b4e485cb178d41204a58bc778904f0dea434c818934b247e42646f494cf27ee369c7bb8d1125e64c1c62d927d1b6e3d4c88089531866535c8828ff92356504c94e8ceb26ca3e346a38f211f1e172c3fc91631eca57aa6a0cfa71a1e316c6a092932bc25832778d0991bd2533c9fb8da71eee3bc49068ef12c5e485c84c8de9299e4fdca1b8d41252658346868e2aa86f4fdc7789217213237a4a678da71a1e4d9c84c8de9299e578495e9031269648fcb179437213237a4a678ce5242e41ac6d38f7723564684afe8e2b21823dbc4478389253a3e1475b8eef22d2396477591051c6a52b46a18a8918ce32ac82f937d1f1e36d45818cb524a63b446eb520d9f4e344490690991bd2533c7d38d112c5e485c8248da71eee49f46a0910112a630cc94994d7220a3fe48d58eef25fe504c94e8f6f00de353466d8ceb1ca6300c6a38e592376472c54480af10623b4476d90572b0a45fc27a8e970c323e3cae98e429d2f3a544148e97009e500aac2d2bd2062417ca018b032b09483690692bd213237a4a67946f21d62c0ca2550eba57a42646f494cf28de336c7bb8da72c5e4c1c9b3903121d64d2c91f90991bd2533c6d38f7725e658bc88089531866535c8828ff928264a740378f8d1cb235ec06487f9282143ae8b48e2aa41b46ac61991691c554c1e6888cef260e41848d082431a9e441494e560da13237a4a678ce51b4e3ddc7ab91ab2bfa38ac412929d220a58344cf80e7241a32d2af0cd0d1c55375e8068dd6a86f42646f494cf1b4e3ddc68895fd1c564a747778eeb286e4412687d5371e8e343c9bd4ef1a13237a4a6793f71de24a4caf090eb228640c49b38da71e8e34347155143a57a3bc494993f72bc243ac84c8de9299e4f5c93495a522864a149fb93d7228642646f494cf1eee3ba46338e2aa50b4d9c69291732ad63a1c82f4e57986645a47154d25a57a2af46928d29253a42641d28e5720be05747c785e91b6a1c9c800886f201a4a147d185292be6518c8518f651d1e394aa43d56b22e5450e84c8de9299e369ca098e2aa957409495e90991bd2533c87593f71eee3f8437a913d21a634ec8188ffd27ae49a4ad28e7b20be52ac0ea914322e6266ca438db52a01450e1de91429cf739ec74355e1a13237a4a678da71eee3e9c97990eb192e57847a58ebf19de4fbc64e949a9d7f42646f494cf1b4e3ddc7d38d11235630cc8b48e2aabc34af484c8de9299e369c7bb8fa71a2251bc8d58c3322d238aaa62d4c522e53bc667a8cf7213237a4a6793f71b4e3ddc7788e532bc24fdc75f8f77213237a4a678da71de2394c7b58f87209236fc87690991bd2533c6728ebf1eee369c7788e531f0e412471590651dde34348f991cb2356468405788310c5e3dcc3d488251ede0c0482b93711cb220a484b86ad26ce578c834800d1d2a3e3c98650eda2fe55549ae90ed1eca02bc4189057202e3a541a694771f1e42646f494cf19ca369c7bb91ab20ca3d742c98d6d211a473280bd2692b4a502c87391731172405c88689e322ba45226dfd2bd1ed634a464c90991bd2533c9fb8da71eee40c49eb92692b4a4ddc873917320be36fc7158eef23e63d940579187281557867d392f30e463b9c83091bb199a33ac7b280af208657847a993671ad233d47bb8cf7213237a4a678fa70e4646ec0578da71dce336c824883120ae3d947c78f87213238ac83294130b264474a394d699d2a49a4ad2940b1dfe45cc7918d68a8ef42646f494cf1a1a38aa773cd110e4646aa75fd0491d7e20c482b8e2b1db63b9c7708f77213237a4a678da71de232447ab8d0d289651dc67294a5241951de7d3941327ae51cca3b90311052013c27a8e9726cd3afe7738ee11d7e3ddc84c8de9299e369c7788cf5192e324467b8f5728ba46e43918825092605c49998e2b22d2319c9c055e1a57a325c818905f24d25784a0554a5904a46aa906cd0d22d23afc67291ab23421c8c1c48c67241a5292778ccf519f23bc452f91b71d8647ca6f4cf771bd24a9c74c940927ee553c6f4917d26ce4a9c9498ee1208a3384ad980d31eee556caaa8c691d32557464b90991c56512c84f83a120764034a3d90972a51553e71590252526557467a8cf92132512c6dd954f1dde434c9b386f51dc2413c7298a5f1cbe34248f9554fa0624f5c93495a52a9e394c62d8c69298245caaa7ca5f2a9d41a61a692692b4a502c77f9173202e2aac6b455299d2a49a4a0592651dfe54a284bc391232541168be90d30dea413c9538e9919f633d484c8fa71c1606541a68e2b28963e4c84f920b07413e4e6018c7f2aba34542248f931e7a411484b517d9d32325c95392932062) (ReplayFast.packedGroup 6 0x48f29acd3591a4a3d1c9b34d25a06249a469293d6ab2b413ca4986f521a640c493495a521465652a43d2172c5e521c835914f27ee3bc489e8da72bfa4a747c28837143a43046c6923ca29f3e3c79b8f29229d343e9fb8da71a1d56568b9899b28153d1e84c900d0742572ca678db51e6e4d649fb8da71e8e3434715556b90de55ac91e513da04a4fdc6d38ce5242e58bca438d0f2bfa316c94e8e59106e223c8d04f379ada42649498db51e6e3e9c7c7913d209e56549b390312a66485cb17906b28f635ec6cb87f90b9610d48068fc307420054ae5913b299e03243418ce5290e39643d494bea8f735b4aca9367206254cc90b906b2c5e44f48278f8f1e6e3e9c6da9293213251ec601872726ae439c2f48435201a45cc29483a12b96533c67291f5290e52fc7ae87a91cb205748e891911eca3d4c1a68e53289638ac7c894331c7e48a435a82011f0a3dcc9f18b8524fd51ee6b6959526ce40c49a5923f1c92314c8888f8f1b6a421ca3d8ead086a3cdc7d38ce31ada56549b390312a66485c835962f227a413c7c79293213240341d095cb299e2094a43962b297d51ee9a5923f10fe266c97754879a1a38aaa5fd1f525ae46b4a5f8da7111e3e149fb90c11cb21a8491455959f1e3cdc7d392932b2a521c818917f28f621bc91e9099227a3e3c79b8fa725265654a43903122fe51ec80683a12b96533c6ad843505f2413c6b690e70bd255ac8b98fa72ab633849ee87f3268a39643d4888f235a34347155487a5263cdc7d38f991d5e35648739486aa673cdc7d392692ad63672ae5cde92b95356e7bb95cb288544f68128f371f4e4a4c6b68fe10dea44f48698f9920623abc81292931ada3f8489e8d5b242e1bd479b8fa721a640c47cc90e71ab25464a9991729ab740946ad93f70dea434c8188d6d1fc244f479b8fa7252649a46ce95331fea55fca054d5ba04a1bd4869903125263cdc7d38d6d1fc244f42b98d5a9e6f3e3c79792931ada426479b90a5201a21b41d095cb299e3a6c8278ca926ce40c4ade94fb23ea3ca48e2962f1c5653fc9eb55bd9ada32a49b390311d36413c84c8f2f1e6e40341d095cb299e4a4c6da95bd214a21b421a902f10de3e8c8428e2b1b8e512c5818ff92132512c8278f2f1b4e34249fb8ef31e52471491194ff1e62300c8d793e09ff33fe497f8f6f1ca635d41a68eff250e3ca436691c4a50f4fdca098c0327ae4a1c9118d850f06520a654ce9b209e42647978f37201a0e84ae594cf252636d4ade90a510da21bc6548e2b19de3b9c6e38da728964fdc79491c51eca53fca2e8c03235e488c79893e09d37409484c8f2f1e6e40341d095cb299e4a4c6da95bd10de3a6c8428d6d1fc21bd489e90d3195238ac677903123ee3b9c75b8dc718f617b468494452bee3bcc9e5927099533cdc80683a11e5e36d49499099288615cc9f98e0b19524fdc3819600a3ef47dc81286f521a640c46b68fe1227a4a4c6da8f37201a0e84ade90851e5e3d2c84c8f4128a63f8ca6794431c5633bca938ee72bee342494e8ef32c5d47de37a90d3206235b49498db51e6e21bc7978f4b22e6569471592172c5e371c7c4929d09a63844aff91f69e6f36d484c8f3d20022c0ca254d979b6a42643fc90011606512a779d04318fe4f5aadecf2f21323d7439195bd299d367693495a51b39549e77995269adb3c846de8d6d1b2e48c400690c69adb4264a258d6d247a21ba97ecf3725f93e5e79294810d423e5a771d2b119ca3b8c8d092d7253a0774668942f0e8a4dba914c64715124b2a8a7c5b3229d4d667c78f290b664d62b15cb032181471684c944b22ae470c3508f311c393ab6b1a935728054396a3683a0a163337c77281f1212d3bde77b8f91216146a63668f6529fe394c9ea8ef7235230f475690e49f2f3e5c8e255199f324fccaad94069d233e448d4d2571bd23d9c67a899f2446384479891a8a7bb4f749488f991d2158a684c944b1d023cbc70581952c5238747989519032a21b432b900520da58ac9148df9239954668ab8dfb1bee48a435f8a9f2c565462850cf332141513e12894f29e5f38ac95e9231213237a4a6790f525263cbc84c944b1de22c4c794944f10de42947179025213237a4a678f771a221c8c7e891ab19de4bfc6e38ef11932398c90b92231da658547198c5b1ca60d3477f93409c5f300c91e4f2fa8de42646f494cf1eee3f4477350f59de20b6c1b58e1ca4633bc4b0a9231242d3f4681292bd2132512c6f494cf1de23db46848fd1199a336c67790f51e5e1c447088e2f18b651bc7808f29289e21bc8068d950a52360c9438c03071e17a46a04fd1a04a342484c8de9299e16547b68f771b8e1c8ca258d111de246b47b78fd12346409495e8fd11eee42646f494cf0e4634448d68d090b2a3db46e3944b1de231fc64c90f52c5e1c4494e8c5b26ce01bc72c905f0c2253fc794944f10de403429490c92479468e60191a3242e58bc9119615253a3cbc7088c5b1c9201bc72c936515123c04794944f160636d44378435259636544b992871afe51a27e8cf77213237a4a6787231a2246b468485951eda371c75b8ee92c723f4463f8c99288a58bc94e84a92bee4efc6a24fd19eee42646f494cf0e4634448d68f6f28963bc48d1962f253a353c03795b31fa23b4476a927920623a54869917f289e2c0c37a8973086a)))) (q (q (q (ReplayFast.packedGroup 6 0x427c54f904b22ae37ec79e8d509ea7533c6858d0d18c24bbc9eb8f3d2c5e3d4c7ae92d6ac534d2c91f8f650f9e3e449ea8aa125dd3bce8128e2b2132512c72d923126ce40c462d946d25263bcca6796291b7614b43e791a89de74af479b905f19d6342c81887231dce47d4b1793d718ca3bca918d2311e4a471442f95aea38b471474092312132512c7158f971e620ac482d9481040600346bb923c9f2f3a0484c944b24623e5ca0d8e1ca1b3217c792961d290243628e2d0991d0248c479291c50cae512c436906d1e7a43741c7923ca8db4af472d8f3728da417c9b38db7257a396c79b946d20be4d9c91885b3157a5322a36cf3d157a3a04a3685b32132512c71590f518ca589ca678d0b18c2554c76992391d46040c836931128b13a8e86e838f247951b671590f51e7a16cc84c8e81157a589ca678f5328da3a8c0039459a8b2455ab13ce8121ea4264a2585b31c16589ca8f94589ea73a046758d0b1a1a3a247628ed1274a47147a993ea9cb7396c2d98e5b21324edca6792571c1637a4a258e2b2c4e51646fb9005200d396e84c93b7299e495c0ca8e5b28963a4c90583a09cb742649db94cf1cb640c486986f5209e4a4c79e8c032132512c715838f1aa23d943668e531b7614b47484d51a132512c92b90dd020641b46dd90411aa1396e84c93b7299e495c6f48e5b1df225bc79e916e9df34a4c77c93f3242e569472d8c0322e6367463c8fa7160231948ca8d151c553be672d929321324edca6792571bd23be49498c971f324154b178fa7281e4a746e38e2a9df33be466d85ed036a356493295b899b742649db94cf24ae4dc466d8ced1ab254d4a254ef9a57a42649db94cf24ae37a479b8edd1daa417c8bf8dbb07fa3be4a258a9f0a5a0e3c4b992faaa6b53048b94e5ba52649a490b962f27e6396c7d38eaf20aa503c94e8dc71c55503e7d3921727e642649db94cf1bd234c42bd9451281e4dcc7b28f311b763b44a9a4e5b9f323aba9dbcf37276e3e9c72d8d0b1d2a3d449498f991d5e4edc7d38f711ea24a4cabf8f991cb64264a258f371a163a547b690e719ae35ec2e5931b0f9e501a66bd2931f3235648b94f519cb64264a258f371a163a547b693b71f4e16cc87a8f51256258bc93493d719ae0e3c836953e9ea34af487a8f371cb6342c82f90d30dea16cc7158d0d2132512c8278e951eda4edc7d38f5128de555478f8973105241e44368007042a41b481d92291cb2223c8d680cd2676300c1c7953ea6774d2c91f8c93210e36e499d9227280554fea9f90dd0362567a913d2b91d5d4cee1eb933a9cb738ac79b93b71cb63a54913962f27ae49a47408fa71ee24264686944b1b560e3c7bb94432526335c2d9915d20da43746af81b12b3d489e9db8fa71e6e4ac491384a91c564a746868dab1a5e3b8c8489292a44f4af47a88f3728de4ac48d08d0d1c55396e95e8fa71ea23cdca378edd23263a1c72d8301208e489c84e53b79d024af46888f511e6e51bc7749085276e58e471592bd1cc63cdc6858e95276e42147a8946f1d6e3d5c93c92bd210a4edc6858e631d6e3d5c90b8e6b1f1e1bd479b8e952bee16ccb17905f209e34447978f5128de3b4476a8edf238a45fc9ea8657042a20a44b98fa3245243cc72c8e5314ee513c8d6806f253949e66579278ac7346848d58a57186629dc7158eb7226a554cb1c93b11d8a04149b68d4f27053d5e95e8f371d2a324c64a8d111ea251bc7748f5718fe51149d093cb262e472463f8c4f195e3b7c87e81d30aca38a48c251c9993e497aafbd2bd2c5e324c64a8d111ea23cdca378f711dd24a4c7158eb72a4e4a74afb905505a249e492f8c7f2391398e79b8d0b1d2a3e3c37a904f1cc63cdc74a93d718fe56949349099289638ac1c784492086074c79e91731a5236e4acb4e63a5261c8c7798d091c554ede79b92b12c5e4edc68584591d2a3bcc6848e2aa76f4ac4b178f37276e3b1476e8e951c56398c9eb53b7a57a3e3c37a8f7128864a4c2d992b12c5e4edc8819049095e326cb1753b793f2413c8428d111ea23cdca378ee92132411c75a8c7f288a4e849db93cb263a4c9c13f81cd298a3cdc8238c4f1baa3cdc8238c97192233e467b9293157a41247978f751eae42641d28bb11e7a015c9b5944b1c564dd497f8e6316ba026c72990291da6417433a8fdd20ae502c88d858524ed53168c98e9524d25694a258e2b071e4bfc2248e5320860d340e994c49f1f4af48428f2f1ea23cdca378f712222314c869903120be4d2c65f8d0b1dba48fc79e8e8925de2ec463f944527620414a76944325624a4cb1792692b4a502c9078f2b075636e4acb91c520960052a76cd11234246aca76936c9e6f3cdc84c8f8f290e3e9c7978dc11ada453c9fb94871f4e369c7159061186645a26e0d4cf1b8245447ec8f3d1f1e42648008b03289535b681294871ada36d462d8f3d229e4fdc7d38f37157a3e3c84c944b1c562c0c800900d0a520e84ae594cf1b4e45a497f8f531ca6128c8ea514fa90e3e9c7978f37157a3e3c84c8f290b66453c8e2944b10da41b479e935b1bfa4742a43cdb52132521c7c7944b16063cf48005487a10a35b484c886f201a0e84ae594cf290e55ac806852910de3cdc84c95952ad6426480683a12b96533c6da8f371ada4d644378d6d27de3d1c2f4923ca6b345cc9ac886f0bd2) (ReplayFast.packedGroup 6 0x3fea8efd04923bd396e72d95ac9e0f396c783508798a2421a93ad10324e94af672892bc98af412462b53dfa0924f7a812d04918b64092a1dce5b28754f2e88193caa787440c9e153b1a2064ec2a02ce5b28094fee82493faa477440c628923a9f0731447c1504fa092413a82fd05f2579435e72d90d6a5df440c62892ee9ffb3ff4812525fa206314492f4fff9ffe4092a71cc512206266ca715157a0924af482786f521a6417aa71c87f25dd389683b95d72af95626a1393391bc2562270fce1f1c4a538aa01d049209e1bd4a0190d32061575e8358e252bae3e12933d4290b2a499a8e1d1c322ae3cc479996310d424c2a933d3f72c2a404a688cceb1a22499a79bd61520254fde726901298a341246285103a20641268248e5b895e396c9fb8f3721324bfca678da71cf6339477892691d2a3b946759047282638aa778d2bd19ca39ec72d93f721324bfca678da71de23cdcb17929325e651bc72b905f1d2a434c649934b0dea48fc6be9455209e421c2e591311fe6500c8788e52a8df4af484c92ff299e396c9fb8ce51b4e4a4c6888f3728de46ac61991691c55395e84c92ff299e33946888e5b27ee369c6758e572355339673d8e5b27ee426497f94cf1b4e3cdc7d38ce5242e49a474a8ee51d0e411a90bd2bd21324bfca678fa719ca39ec72d93f71b4e3bc479b92172c5e3bac687929323423254649934b247e327c91e92ef10be464c82f944b26ce535cb0e91691a1a45fcafe91ab1db64d7494e937d2209464e77281f123254686b1792931f4e339472d93f71b4e3cdc74a944b1dca464ca6b83011a1a468273dce5b27ee426497f94cf1b4e300c73d94131c5539ee6be8c0321324bfca678e5b27ee3cdc7d38eeb1d0e39ec74a8c970b961bf46dc912f10ca310400a823525823e8c8418faf2afe36e472d8ef12b8e4d8c99b8f0b1e1a18749ca9498aaff4d9c09d957f2aaa516ca054c97a1324bfca678c031f4e3bac64b8f371d0e3a546ac8e5b1de245cc6ce952f1336502a949ce5b27ee20dc39a929caaff426497f94cf1cb64fdc09d8c031cf6434c37a904f1b4e55fc94990f128c6394a775cfa71cb64fdc6d3962f2896535c68695fd253a3bac41b8c66a8974264a254e7ba57a396c9fb8f37206239ec82f52ffa5fe4264a258ce12aba0e3c86f81032082427a86fcf3d21b94bfe90583a12132427ca254ce199c234047154ce1a57a3d94aae81951cb64fdc79b9099289638ac7778ce11f4e4bfc82f8e9521a6427c37a83a1209e437c8249057257a3cdc97f905f21a61bd482790491d2a33847d38e2b1eca396c9fb9369242a4af46708fa71cb64fdc9b48f3725fe417c86986f5209e4264a25909f0d7e3a547158ef1069a475c7b581951c1633d467d8f9324d1475e8eb9222a42b394c2d6954d187a48549eb8ef72c5e2fd46e192b72539415e94985fb1342128c82b8e53187a3a3c77b92172c5e147c768929d28e21f0c9b381e12365475e79c91d6a5ff33847d38e5b27ee38ac7778f651dca0e44a6f91f325fe33dc8128ce11f4e396c9fb8e2b1dde0e44aa9895325fe3b947b291f31a7e46d4a6f8d152aba382c7f090990bf6128c7299405209e524c82b86f5242e58bc47e906b253a3ff47c2802d199e3c6462d4cf7a526370cb178cf719f2524c9ed90491ca631bc555871528e6415c42e90092465338695e8f652aba065472d8ef11e6e338495e8e2b2132512c7b2955d1cb63bc49fb8f371ed6427c29683a10506437c9188d051cb64fdc7158eef2132512c772839119be425c8f991b51a7e3d2460c8f73253a4b2cb17838f24d1341682f8d051b76557493494c11b39341690b962f1a0a3b8476d8e489a0b370c86986f5209e41247b292311cb64fdc7778ef123e646cc68295631cb63bc49fb8d5717563922ab1d29d2ac6267c7298aab0e2a546482b936711fa3a02670d2930bf626842518ce12c5e3a3c729904f0dea434c818905f24d256946aa95491ce9338695e90992896382c72d8ef11e6e56247688ce1213256248358e5b27ee38ac777944b1c163bc41c890b11a7e47cc94e8f851a6a2eec9d2900718ca4392670d05f19c200348028e73245637145dd953726cd338695e90992b123b4472d93f72896382c7788f3720be3a5486986f5209e4124729905728e24d9c67095372a1632bc5dd937b200e53cc1d0954b1d5e3eac6af8d5ca8e34264ac48ed128e2396c9fb8e2b1dde3bc46e28d091b8a396c7788f19218d34268bf88fd236a46cc6848ef71a6e488c6f88f0f218d3b4695e8e0b1cb63bc49fb8f371da23b84772905f26ce371488f83a121be431a724d3671d0358748bf4dc39cb64fdc60c8dc2a463396c9fb8eef1de23cdc8188e951dca0e44adb91f322fe15ccb0e9366a56f4adc3e190569cb7409495e8e5b24624d9c818934b247e3a047248c5322223cdc82f8c5b28da4a4c84c944b1c563bcc7d38cdf1ea63ddc6f494cf1a1634346308e5123564bbc79e897310521ea45508e5927aa2a2491487cf27793d4e81292bd1e6e396c918936720be3bcc7d38cdf1c564264a258e4918a644448188c5b28da4a4c7a986cd1ca658a47b38cf5133e58bc911929d1c2257fc35f909f299e342c68691f5095246827a9d2bd1de63e9c7158e5b24624d9c818934b247e392462991111e6e417ca36929321323d4c84c944b1d02)) (q (ReplayFast.packedGroup 6 0x3fca9a4d33926924dcc12d857b1ffa4b6478d94f322ea3fcca024ceda522501c8b98ea70aca33b47fe951b2172435c8ad886f086a4034308815d2b3614a4af990a11dc2539c7268a690b6642cc8c892510cf64b0aa73d0251e5a3c046be959b20ee539ca22919119821ff494450a1a04a15946018fa718fe3ad48509275288641dcab39349267142866768caea69340947bb95c1269239348508f28a2b736d46be8e0b22b61a340ca90011c0a21bc21a900d24a20e84a7c95db259942168428c03209e1bd4a5393df252245cc3e38c6518c63cf48698d87204a300c9fd903120be329ca0393e729b621bc8068ec51dc24a8c1d094051ab6323490153df9806413c37a907d21a640c283ed025133641f2774cee9204b40949ef8db728aa1cfc00689e31e7a50526dbd02527be36dc91e8c4119be3cf48ff4cdf99be4a6c6ec923b1f2937666c58d89204a3a0c94d9403120a4f3a91dc905154248ea66fd0252536413c37a94a7176252e2812d0252536376466f52db9b161f3c79590b325b620e40e383af1b0243726eccdb71806376469b8eb11bb231c41c78db71eea1cf4a1490c09d633ac48f28c029bb331c46ec8c031b6e33acb0a8f3d18c631947d78f23243652d4a02901b2a9a431a7d7cc0318e258546328bb119d637646db904f0dea529c8f292911f5e3c4c7bb901b1dce0364933554daa9a499c764561598e20e3c6db873d2c2a430686081b10f9e418c29490dca183300c7d791e4ac2b3dd46758f772c2a20149338ee72b1131c66db8c0318e234dc8608e25032a3f3c0ca8e0b21822d7c77f8e1f1e4a0fa423686cd2679387e70f94df2046347ca3c4fcfa80a3cf48f28f23296a4ce4aa68e1f285211b47e74eb18362486ca028eb10022431ca14954d2a75431e7918efb1afa431c861885f18724ea474f8f672216500269bcdb71806436c7d78c41285254ec9518d36a8f351e479d51e5a09e1bd4a538bb123c931c68428c0318fe36dc82786f5294e33ac8608c711bd631945d885951ba2440c96a4dd1a6723c4c6e892909bd743046f58f3298e34304675904f0dea529c70f80d91d923cf45d893391e264a4479194b49e673ccc8114f13a41e3c4c6384faf9e5a35f46db90db1f5e310411a8f0b2b35337e66f8c0f1afa3e9c601904f0dea4a6c65f8f4b18c255246328de11eee50a4a9d8ee5072256dc77793a523e6472c6318cd519ba297c7b9926d280a3ae45af834d257a3ffc9828f191b2537866018cdf18c231946f08d7d1b6e3ebca1d8efb1e4606c483190c70742217c61c909f27523a7c83b8f671cb65002a1dcd8728764a6a7d7cdb721b6310411a8faf2b8e4cdc787941b2c6155266c3929b21260654476926f2a9131867d38c03209e1bd494d8f4b18c23cdc9fb80d9257a578c6c38c03209e1bd494d8f4b1f4e318479b93f701b24af478c8f3d1b6e003461c915d1d3e436ca1d8efb2c2d3cde79b8cdf0e7a3c946f08db7218e361c94d800d10be30e48ae904b21b6470c3e7943a99bf43046be929b1f4e337c601904f0dea32fc7a58e0f1c4a382c0ca8ddb1b0e383c712819525360fa423696331f9e50ea6edce1f1dca376c680839118ca56dc7779097274a3d246318cd524da3ae495e8fff1e3252447bb953b23e6472c52f8f73280a46345af834d260a0c32a48d491224e380497c4ddb9b0e065494d90231bb6347caa4d5491b35383e8608fa71806413c37a929b1e9631846f590231c1e1ddc7998e1f01b24af479e8f209e671ddc7078f2521663ccc41c885f21b24d3c70a87112599366e7e7943a9e433c846c38d7d1b6e4a6c8ae930521b6366c88b943a9e430034af1529ba536455c9ef8f21247a21bc6da924b1e7a37d2925cd891b1648f44379455001a4bd4925920b1b7a36d47908e4309fa45aa9efd3df2a893c2e7d78f0b2b8d4a6e812929b2a0a373494d55059f4e3cb4a828d7d2af6388c7808db71806413c37a85e9291221bc852900d2b3614a41d09133251a37640f1838f213e43747b28f071e72434c8184f39a09e1bd4a538f3919e23aac9278c6520361c8ca7d812f287e32dc8e0524fa49e4fdc99c952729f604bca2893f499e34a448b98cf103a6319480d94fb269a253c65d91c09e733564a03899b22e54a368608e1f251a4ce401895471a6d3c1e83b95671e0e31cc72693392a9a501477f834d1e724d02961cd8725863ed41778647268a48a473688351ccd387e70f8e4d20c937366e68de12266078c2f4838f2912403429490dd214a108421a886f2a0a1c9c711950f254625642b7922f24a6140c6b95133a91221bc8998e12a537413c37a90d320bd36f67968d7d1b7a36cc94d8dff24a13736796948910de3c046de8d7d2b364a3470792890c3a543a68fcdeb11da27fc68f5093aace424a702cf011c0a38048cd83a1201a3734969515b8d1a2c0c8ad909eab8300b40f092d8aa7754ec99c95892b82559a96cd2d920d5376e6ed8dd92afa49beae090129a6f5534a024d11997e31fc6884d339a6634dc90153b199ce3b7465f944527624f0c082926f0b2a53b2b19c46d2a914dc676f963326e14606677906b2302555c9b8563394a63abaaabc25125b13ca6aeb8a690bd24fcc7949557071e58cc806852921ba16cc6504f2994d217a4794928d284e21bc1d785b326b635bc86e547d93f20944a3e5049a092) (ReplayFast.packedGroup 5 0x36ec796952f2b12101cad985730d124fd4a458d871b12409465f8ee91dba3cac705904f0dea434c81883a5241e318c9e98d5924e6065423687cf04b64f1c7678ed3198d49667958f3d24b21f3c9884f2da3ca522a6d9d0251b663cb4ae08e4d27e6575c7bb96331eee300ca538f3d2b763cac77d8d7d1806496474681c7262250149d48f651ece3e449ec4db399ce3b74812904f0dea434c8188d3b195e3ff4a2dd48b180635645d8920f28b6501aa53d1e529153cb67968dbb1eee382c6be8c03209e1bd48699031294e1f947dd8235208248b4700882f0a5a36cc6f654a7a91640947bb904f0dea529c83e920f1ab24a44af8835f2a5e5622addcefb1e560eac98895bb28014c464f181c707e24c448b891c2a8032684a004ce7a916339c8124edda9163b748124cbf997e522ea4591572916413c37a93bb21a6417a8abd157204a3c9ca018edf247a1afc620920b1b72341c95c8a531f4e45646ad918125b24094aeb906b1b72382c3f29373204a3ddcae0945304a639329b9d3730af63e14194919b081a0c2492852d99ef6559c9b993390af64b6469794f31b8e31cca029023183a551a6adcd8b1b123ba48128f2d1b7248f46208f272806456435f886f25ea35e482786f521a640c4ac485cb1ab64dc46618cc9199a33bc962924d20ed45666bc83bd1e7a3a12793d23d10de51544f1873f1e4e45644e782f9282d4eee7968d792775522ea4591571b1636d474191df18ae48fca7194b89b6b362c6c49025209e1bd46da923d10de3a0c8ef90d3247e40c49e78eaf1d4e3ff417c8f3d1cf1341e8278d071d5d315e6c48c571f061bd4a53923ea0233bec8085085aa5e5622a45d02529163e9c8428efb1806413c37a90d320be36d439394f71e4e2b6ca8090a522b6403475a8cef1e0e1f3c5349635214a278c845911d17ca3c9c6c58d809d6b327c8128ee91f0e278c6018fa718fe3ad49d7925f2796511489a8f072ace4b6c811500da04a3cb480683a11e0235f47d38c7f1d6a562483b87231ab6511466093c3202657942248dc71a62410c81a53afa04a06c477d904f0dea4ebaa45d085209e1bd4869905f1b6a1c9ca7b8adb2a0242944f1915b29163dee7bd9024a917409477d904f0dea34eca458ffca75f4ebc7708ed51c9a57bc7fe53afa04a32bcae092591c99421679690251806318c79e90851afa3e9c63f904f0dea529c75a90d32062417c9d78f011b6a1c9c67690250e4e36d4601904f0dea434c8188fa718fe3ad476f899b22e63564529927522b641dcab390252bae294c76f904f0dea4d2481295d714a63b7c82786f527e64dcc69c825b026e3ff4a028f1b22ea))) (q (q (ReplayFast.packedGroup 4 0x4774a2a86dea47b48f435f4d8ba47a310297acc9f1b12362c97a4e83993e362c741523d993e48f2a2ad455193f3b748128c9f1dd2339ca458c032a5e3cb47c391e5195e497c9e58edd19ce409482786f523ca32bc86990311a76516c7fe53cb9f4e4f2c63f8d11226a424a8f2d0251e5a54bc6be8c0328863dec8f283bd204a522cae08e4d1eee3e1c79e8bb10a36318c63285b318ee569c7c48d33280947968128f2d2b823934a978f7b1806522c8f289491afa3bec85783ab1e564e2c74f93f89e5b522c812952f180641dc79693b1204a3b74673904f0dea3cb465790d3206234eca2d8ffca7633e9c63f93b09e5b4094a9790771e5a1bf42e58f7728fa510c4fc813b04a256249fa89490b66402c63b91dd1f021b7c1548ab91f0a4c2c825917129793cb66738edd204a522c601952f209e1bd486990311e5a35648128f77288642126acccaf1ab2483aa97cedd29164094673904f0dea434c818952f195e35649078edd19ce4094a45952f26da3d3c601904f0dea32bc8698db31b76382c818896f0fca3eec4328c41046a40bc82092491762501c83f9447259954be8128c031eee54bc6dd87e521b636ec7058865188208d4820922d1c020ca429692cd1bda134c97e552faa5e575cae08e4d2916300c92c91e4aa5f3b748128ce71eee) (ReplayFast.packedGroup 3 0x3b7495c95f129b6500ca2a8c5725ea4ce49588f7d2acd41266838edd1eee412491e923f2806362468395f1247a500c824923f29b6421c76e94551eee35e4aeb95c124b239326c4cfa725ea3decaa890d71efa3624774951a9efb3cf47be4d799b7235e4ac48f3d021e3a12683cc9f1a0d500e64f940298af315c74152f5a5ea4042ae0d5c1204948f65d8948aa10f327c84352b1a5624092a29d23d28a53b768128edd19ce32baa6dcedd29b64092a8dcce72a3557c6a4595f12049554691e95509b1336247c18e829efb362c7be52b9a5724092774c5652049515643a90249d13522c6738edd1d113a166c58e84a3bb)) (q (ReplayFast.packedGroup 2 0xef479e8e849ef73dec9239452a0934ae46dc90491a0e3b747bb91df247e4bbc7448f6d28a641dcac4944320495626ac489f920495626ac4813b20495626ac4825120495626ac493f5077a25242d991dca5734ae47d390491a0e3b747bb8c571dd2546c86b923b2915435e86b94032aa24bd47bd52b99a0e) (ReplayFast.packedGroup 0 0x341c76e8f77257236e482495c127e64092ae0d5c11c9a3dec95c8db91afa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080052000000000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080052000000000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,157,160,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b78,b80,b81,b87,b93,b100,b102]) rfl
