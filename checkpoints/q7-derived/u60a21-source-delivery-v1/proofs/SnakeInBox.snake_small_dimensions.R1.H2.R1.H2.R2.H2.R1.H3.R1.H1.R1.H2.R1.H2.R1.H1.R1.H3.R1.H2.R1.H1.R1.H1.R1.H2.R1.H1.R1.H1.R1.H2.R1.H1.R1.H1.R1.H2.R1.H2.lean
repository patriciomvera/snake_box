import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 12645390409731)) (leaf 136905372803273)) (.fork (.fork (leaf 49796268086) (leaf 53332287299657)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4227401)) (leaf 56171187)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 56515293)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4538781)) (leaf 54303183)) (.fork (.fork (leaf 623) (leaf 16516641038191779955)) (leaf 54335955))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4243717)) (leaf 461765157637)) (.fork (leaf 4407711) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4440499)) (leaf 80814775779332)) (.fork (.fork (leaf 4424177) (leaf 1109271653573455062323789299776)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 42817151055) (leaf 78624276406403)) (leaf 4407743)) (.fork (.fork (leaf 128106594902153) (leaf 140204577906811)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 57596769)) (leaf 54876693)) (.fork (.fork (leaf 4571529) (leaf 47380054034)) (leaf 172))) (.fork (.fork (.fork (leaf 55941783) (leaf 4211019)) (leaf 129207851311203)) (.fork (leaf 83022322917507) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 141304358985967)) (leaf 123710025162959)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 15971647750865510403)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 16084238292916330507)) (leaf 43432789811215)) (.fork (.fork (leaf 443643552467) (leaf 106115288703129)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 475188568873)) (leaf 53778831)) (.fork (.fork (leaf 461496689413) (leaf 643)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4456857) (leaf 53286355050)) (leaf 53332287299617)) (.fork (leaf 100617059360903) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 95115071168557)) (leaf 139103053652125)) (.fork (.fork (leaf 4538767) (leaf 117110136348821)) (leaf 55433817))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 119311441764563)) (leaf 87421443301511)) (.fork (leaf 129207986053219) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1158785629216065251710269030484)) (leaf 55253571)) (.fork (.fork (leaf 99515801968661) (leaf 110512261243017)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 454113813233)) (leaf 599)) (.fork (leaf 95111849844781) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1010224359954776731096469012504)) (leaf 4424149)) (.fork (.fork (leaf 112706183635021) (leaf 445120127705)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 52828443) (leaf 931005867666333557035696324664)) (leaf 53331750412361)) (.fork (.fork (leaf 4374789) (leaf 127005338427527)) (leaf 43432789794823)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 460154348287)) (leaf 141304358985975)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 123710025113807)) (leaf 4522391))) (.fork (.fork (.fork (leaf 57285435) (leaf 443375084243)) (leaf 931005867666333555936184696888)) (.fork (leaf 18143888236565) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 47782756376)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384737)) (leaf 4301323))) (.fork (.fork (.fork (leaf 470893077275) (leaf 881482221023039860632889884708)) (leaf 72022507970563)) (.fork (leaf 99509359501333) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4292929)) (leaf 95111849811981)) (.fork (.fork (leaf 4473267) (leaf 130304812884013)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 38790127635) (leaf 4325753)) (leaf 139105067163771)) (.fork (leaf 55073325) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1183547452611514839356069363806)) (leaf 123709622493385)) (.fork (.fork (leaf 66527500754985) (leaf 123708011454617)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 475054334761) (leaf 441898509007)) (leaf 123705863954577)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 138003542139035)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1084492905179650891422031331382)) (leaf 68725718556749)) (.fork (.fork (leaf 58203051) (leaf 57629541)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4292897)) (leaf 579)) (.fork (leaf 655) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 452637237995)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 4292909) (leaf 112707257475149)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 58384681) (leaf 40266702889)) (leaf 122608365592731)) (.fork (leaf 70927023825015) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 67627683438643)) (leaf 4522397)) (.fork (.fork (leaf 44) (leaf 4571567)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 58384741) (leaf 67627817787491)) (leaf 4227333)) (.fork (leaf 593) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4587991)) (leaf 665)) (.fork (.fork (leaf 134702591025205) (leaf 673482905652448238364382052364)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 140200686117023)) (leaf 87420906365063)) (.fork (.fork (leaf 53330676293663) (leaf 4407695)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141304358969585)) (leaf 99517413531813)) (.fork (.fork (leaf 53330676293661) (leaf 106115557138605)) (leaf 4342019))) (.fork (.fork (.fork (leaf 435992208065) (leaf 16408554645524209763)) (leaf 1188499817268446144018875940960)) (.fork (leaf 141303956250817) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 17044242358287)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 67626206978075) (leaf 4358443)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4325665) (leaf 88521223397525)) (leaf 4276521)) (.fork (leaf 4588017) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4407683)) (leaf 48934106603603)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 737863646672391243276268879882)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4407775) (leaf 46574649350)) (leaf 4456953)) (.fork (leaf 30238247673863) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 132506789404873)) (leaf 68727329169461)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 649)) (leaf 4456945))) (.fork (.fork (.fork (leaf 54139323) (leaf 101717107974297)) (leaf 140202833862815)) (.fork (.fork (leaf 58022805) (leaf 53975463)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 118210990497927)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 113811198697607) (leaf 53762445)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4325695) (leaf 66524279136309)) (leaf 53942691)) (.fork (leaf 70927023611969) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 65428391780451)) (leaf 66526426767385)) (.fork (.fork (leaf 58384665) (leaf 121510330736797)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 54696447) (leaf 50064736314)) (leaf 436126442177)) (.fork (leaf 58384693) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 42280214599)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 137997233119323) (leaf 66528305913909)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4374827) (leaf 92919001325703)) (leaf 112713566560333)) (.fork (leaf 4473315) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1242968575345848894931856703606)) (leaf 455456154355)) (.fork (.fork (leaf 66526426882073) (leaf 53332287348821)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 4276485) (leaf 478275953455)) (leaf 4440573)) (.fork (.fork (leaf 56187573) (leaf 70926889590881)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 54155709)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 4210971) (leaf 4268551)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 76424849481731)) (leaf 136905372803301)) (.fork (leaf 56482521) (leaf 56627600613383))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 58384719)) (leaf 24740152582149)) (.fork (.fork (leaf 4374801) (leaf 4587987)) (leaf 4268551))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1049828770395719859609753681960)) (leaf 4358525)) (.fork (leaf 464449839883) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 132506252353741)) (leaf 57731273482279)) (.fork (.fork (leaf 4530727) (leaf 135805726941411)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4440523) (leaf 4358445)) (leaf 4596271)) (.fork (leaf 58384761) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66528440148023)) (leaf 132507057627309)) (.fork (.fork (leaf 31339772813353) (leaf 4563499)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57809787)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 47832447000599)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53614971)) (leaf 132507192058031)) (.fork (.fork (leaf 4473239) (leaf 4506057)) (leaf 55024167))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 67626072694811)) (leaf 56892171)) (.fork (leaf 473577759523) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4407687)) (leaf 139100905971885)) (.fork (.fork (leaf 4473317) (leaf 53332287234073)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 51809779796) (leaf 35736342749209)) (leaf 123709622509769)) (.fork (leaf 437334549187) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 70926620958809)) (leaf 4588031)) (.fork (.fork (leaf 70926889607261) (leaf 1129071441495734758279226654792)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 141304224686305)) (leaf 132506789159081)) (.fork (leaf 48934106505241) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 141304224751857)) (leaf 101716973658265)) (.fork (.fork (leaf 4538769) (leaf 4424089)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4522393)) (leaf 69823350956063)) (.fork (.fork (leaf 139103322218653) (leaf 1105924)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4342021)) (leaf 70926621122649)) (.fork (.fork (leaf 92918464454791) (leaf 1010224360840251973481320742936)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4522495)) (leaf 140200686117039)) (.fork (leaf 4506031) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 99513654517813)) (leaf 4424161)) (.fork (.fork (leaf 57465681) (leaf 990414902064898750246649167888)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4506059)) (leaf 4260161)) (.fork (.fork (leaf 123709890896077) (leaf 4555257)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 68725987057749)) (leaf 132505178546321)) (.fork (.fork (leaf 55528894341157) (leaf 125909316690019)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 14844950634499)) (leaf 55056939)) (.fork (leaf 88521223397517) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 66527500509225)) (leaf 437603017411)) (.fork (.fork (leaf 35738356211743) (leaf 4538775)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 4227425) (leaf 55974555)) (leaf 639)) (.fork (.fork (leaf 136905775308983) (leaf 657)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4465183)) (leaf 4506061)) (.fork (.fork (leaf 106115691372719) (leaf 140202699514015)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 55630449)) (leaf 4456927)) (.fork (leaf 53332287348809) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 70926889607277)) (leaf 114912724033613)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 5021876)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4227393) (leaf 124807791796355)) (leaf 629)) (.fork (leaf 123709085556881) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 56629748359175)) (leaf 53332690001951)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 713101823203226734181224775704)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 625)) (leaf 91819355463811)) (.fork (leaf 4555201) (leaf 1044890913106860332580175134758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 5014111)) (leaf 52883652708)) (.fork (.fork (leaf 57056031) (leaf 127005338443943)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 4489629) (leaf 4456951)) (leaf 107211175518211)) (.fork (.fork (leaf 141304358969569) (leaf 53332287348761)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 679)) (leaf 4407703)) (.fork (.fork (leaf 123709622509781) (leaf 124806046703747)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 140204444672215)) (leaf 4399639)) (.fork (leaf 138004481728715) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 132506252353681)) (leaf 4424165)) (.fork (.fork (leaf 120407060602907) (leaf 97318390292525)) (leaf 4407803))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 451026428647)) (leaf 4522491)) (.fork (leaf 4432411) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 54712833)) (leaf 70926889607285)) (.fork (.fork (leaf 99509896388629) (leaf 1158785629363652716749034913876)) (leaf 4424117))) (.fork (.fork (.fork (leaf 4571523) (leaf 72019286745091)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4497955) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 29140078338053)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 577)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4538837) (leaf 1238016210762704572061983604852)) (leaf 53332555767885)) (.fork (.fork (leaf 66527500738601) (leaf 112705378295877)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 66524816023605)) (leaf 52229017165851)) (.fork (.fork (leaf 4276505) (leaf 4465183)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 476933612333) (leaf 123705863954585)) (leaf 4596271)) (.fork (leaf 53959077) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69825498701903)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 51407077454) (leaf 57219891)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4489723) (leaf 109411541508227)) (leaf 141304224555201)) (.fork (leaf 631) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1025081454921766890906921844766)) (leaf 4309253)) (.fork (.fork (leaf 95115071037453) (leaf 99517815234611)) (leaf 681))) (.fork (.fork (.fork (leaf 4571561) (leaf 106115691323567)) (leaf 70926889394241)) (.fork (leaf 121506572230797) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 120406925860891)) (leaf 473846227747)) (.fork (.fork (leaf 138003407790235) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4456865))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1188499817268455151218130681952)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4571549) (leaf 732911281978543932467369508872)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85218258280459)) (leaf 4301323)) (.fork (.fork (leaf 21441483431939) (leaf 46173003905)) (leaf 4325657))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 56154801)) (leaf 445254361817)) (.fork (leaf 123709622509721) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 112705109844037)) (leaf 138004481663099)) (.fork (.fork (leaf 123709622493337) (leaf 1247920940039705221737177874552)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4506097) (leaf 47830836387863)) (leaf 4391289)) (.fork (leaf 57613155) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 56695539)) (leaf 58384717)) (.fork (.fork (leaf 106113677861009) (leaf 836910939368709853920291733522)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 53926305) (leaf 4227369)) (leaf 250)) (.fork (leaf 48856629288) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 22 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4473271)) (leaf 57449295)) (.fork (.fork (leaf 4440533) (leaf 827006209981051255601953849414)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 43891023967)) (leaf 439079592649)) (.fork (.fork (leaf 53332690018391) (leaf 103916265447477)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 48934106505287)) (leaf 57645927)) (.fork (.fork (leaf 44535388905489) (leaf 69827109511223)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4587983) (leaf 970595771292620742025836265480)) (leaf 473443525411)) (.fork (leaf 132506789388457) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 128108474425541)) (leaf 35737416605737)) (.fork (.fork (leaf 130303739125805) (leaf 53025075)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 85222151577731)) (leaf 67627683438675)) (.fork (leaf 4588027) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53385567)) (leaf 35736342749201)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1228113899115955198962762645616)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424185) (leaf 53328528744465)) (leaf 4424093)) (.fork (leaf 55204413) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 476665144109)) (leaf 635)) (.fork (.fork (leaf 56122029) (leaf 70927023808609)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 140204578824415)) (leaf 69827243532351)) (.fork (.fork (leaf 45636067449) (leaf 136904835899561)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 70926621139033)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4473321) (leaf 693292363247137775041065943048)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4325659) (leaf 1257824460501553204927940493436)) (leaf 4210959)) (.fork (leaf 132505178595533) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4243797)) (leaf 615)) (.fork (.fork (leaf 7194383321030331514884) (leaf 125908377215173)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 841863304062557166928214507588)) (leaf 47833655336967)) (.fork (leaf 4522431) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 72019286777859)) (leaf 134705812644067)) (.fork (.fork (leaf 140203907735727) (leaf 455321920243)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 43435608825863)) (leaf 4571537)) (.fork (leaf 4555177) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 139104933028021)) (leaf 56531679)) (.fork (.fork (leaf 53565813) (leaf 112706183602251)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 455724622579) (leaf 762606125262424593148619816980)) (leaf 464315605771)) (.fork (.fork (leaf 641) (leaf 4407779)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4555249)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 464584073995)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 107212249784323)) (leaf 1109271653573455062324326301760)) (.fork (leaf 583) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53328528793617)) (leaf 5014110)) (.fork (.fork (leaf 42334217707533) (leaf 4473303)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4588005) (leaf 4440477)) (leaf 138004616012003)) (.fork (leaf 68727597867061) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 136904298930391)) (leaf 70926620958785)) (.fork (.fork (leaf 50601672770) (leaf 132507057823917)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4571585) (leaf 136903762043093)) (leaf 56138415)) (.fork (leaf 85214231748619) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1064700371882249584611865968686)) (leaf 101715094462601)) (.fork (.fork (leaf 4506083) (leaf 4555241)) (leaf 671))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 138004750229731)) (leaf 45501833335)) (.fork (.fork (leaf 53332689936415) (leaf 4260113)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 467671458581)) (leaf 4407759)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 812149115899509319876720754696)) (leaf 4506063))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66526963769429)) (leaf 673482905652376172523805573128)) (.fork (leaf 57416523) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 38521659407)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 88521357598865) (leaf 46734412161093)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 708149458509379421723259224078)) (leaf 46843117578)) (.fork (.fork (leaf 439213826761) (leaf 841863304062557166928214392852)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 132504104607917)) (leaf 4210987)) (.fork (.fork (leaf 53795217) (leaf 4374849)) (leaf 4325717))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 87421577420827)) (leaf 990414901474535384244131266576)) (.fork (leaf 4538827) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4260121)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 44964896879) (leaf 136904835915945)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 460020114175) (leaf 132506789388489)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 871577492225609516479219892256)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4571565)) (leaf 29140078370853)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 66524279119897)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 56367819) (leaf 118209782145159)) (leaf 653)) (.fork (leaf 58399683) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4473299)) (leaf 434515632827)) (.fork (.fork (leaf 54663675) (leaf 4440501)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4358523)) (leaf 454248047345)) (.fork (leaf 4358441) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4391293)) (leaf 134702322458677)) (.fork (.fork (leaf 127008828317795) (leaf 437468783299)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 42334217674757)) (leaf 123709890928845)) (.fork (leaf 4243835) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 56335047)) (leaf 66527500755017)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53331750395921)) (leaf 4440493))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53331750363153)) (leaf 58006419)) (.fork (.fork (leaf 66526426865689) (leaf 7129)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4292961)) (leaf 54494462076)) (.fork (.fork (leaf 141304224751841) (leaf 140204310323383)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4407727) (leaf 1143928535577249675704961974350)) (leaf 58383297)) (.fork (leaf 4260169) (leaf 4538847))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54893079)) (leaf 56631493189671)) (.fork (.fork (leaf 130307497500845) (leaf 72018481422339)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 990405230067978467210733617168)) (leaf 130304007577645)) (.fork (leaf 136904298930329) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 127008962797667)) (leaf 4440531)) (.fork (.fork (leaf 575) (leaf 141304224768237)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 58384671)) (leaf 95115071070253)) (.fork (leaf 935920755438411884356153589818) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4538761)) (leaf 80823433846787)) (.fork (.fork (leaf 118208171532423) (leaf 4571571)) (leaf 4358451))) (.fork (.fork (.fork (leaf 4506029) (leaf 30239321546759)) (leaf 106114751766673)) (.fork (.fork (leaf 127007083520135) (leaf 109410601984131)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 42951385169)) (leaf 99509627953173)) (.fork (.fork (leaf 141304358985951) (leaf 99509896421429)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4489713)) (leaf 99513654485013)) (.fork (leaf 112711552868493) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 134702322327605)) (leaf 68726792233005)) (.fork (.fork (leaf 4243837) (leaf 88521357615247)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 139103322218709)) (leaf 4456879)) (.fork (leaf 52212482138) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53332555735117)) (leaf 57088803)) (.fork (.fork (leaf 140204578660475) (leaf 141303419248833)) (leaf 4342113))) (.fork (.fork (.fork (leaf 122) (leaf 21442020302851)) (leaf 53332287332425)) (.fork (leaf 138003407855771) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 950815326183454880137596502112)) (leaf 141302345244833)) (.fork (.fork (leaf 40132468775) (leaf 140200686117047)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 601) (leaf 124801482776643)) (leaf 443509318355)) (.fork (.fork (leaf 112707257344069) (leaf 54499815)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 136905775325399)) (leaf 58186665)) (.fork (.fork (leaf 105014032031895) (leaf 4366867)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 136904835670185)) (leaf 985462536780692576485103419406)) (.fork (leaf 4292913) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1134023806189564056888371396682)) (leaf 72019286728707)) (.fork (.fork (leaf 4325683) (leaf 137996964618331)) (leaf 54680061))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 466060649233)) (leaf 114912724066449)) (.fork (leaf 88521223381137) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4424137)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 136905641205941) (leaf 137997098901595)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4538849)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4424129) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 55810695)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4424109) (leaf 85221748859011)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 70925010280481)) (leaf 114912455172233)) (.fork (.fork (leaf 4235779) (leaf 473711993635)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 66527500738633)) (leaf 123705863938193)) (.fork (.fork (leaf 444985893593) (leaf 4440525)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 54352341) (leaf 140202833862863)) (leaf 134705544077493)) (.fork (leaf 16079734143533146123) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 50467438656)) (leaf 141304358772929)) (.fork (.fork (leaf 72022507954179) (leaf 4505991)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4260137) (leaf 4588003)) (leaf 53330676293649)) (.fork (leaf 130303739076653) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 92919001391241)) (leaf 52822711)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4292941)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4342099) (leaf 53221707)) (leaf 112707257376845)) (.fork (leaf 4506001) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 125906229502117)) (leaf 135801968320663)) (.fork (.fork (leaf 136905372803241) (leaf 140204578889967)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 48934106603545)) (leaf 4587989)) (.fork (.fork (leaf 4325729) (leaf 85218258296859)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1143923699357457876775989264462)) (leaf 645)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4555261)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4325761) (leaf 4489645)) (leaf 55958169)) (.fork (leaf 1188499817268455153417153937504) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 226)) (leaf 4522421)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 68727732084829)) (leaf 4211047))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 26)) (leaf 51944013910)) (.fork (leaf 29138736029701) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 137997233135739)) (leaf 44535388905541)) (.fork (.fork (leaf 34636696870935) (leaf 118207768879239)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 114912724066501)) (leaf 4555235)) (.fork (leaf 130) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 827006209981051255601953849358)) (leaf 86322065793051)) (.fork (.fork (leaf 140202833862871) (leaf 34636696870927)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 39058595863)) (leaf 120407194820635)) (.fork (.fork (leaf 55761537) (leaf 4489665)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 1138976170883411369896697168012)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 140203907735783)) (leaf 4309291))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 119311307448473)) (leaf 30238650343447)) (.fork (leaf 99517816021045) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 432904823479)) (leaf 124801482793059)) (.fork (.fork (leaf 453979579121) (leaf 141304358904033)) (leaf 56351433))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 112705378295821)) (leaf 4342043)) (.fork (leaf 121509793800269) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 141303956250849)) (leaf 123710025179351)) (.fork (.fork (leaf 117111747322053) (leaf 4309321)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62126769446957)) (leaf 119309428007063)) (.fork (leaf 4432411) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 26941055115281)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 55220799) (leaf 461630923525)) (leaf 54122937))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 673482904471784551806394269704)) (leaf 123710025179297)) (.fork (.fork (leaf 53008689) (leaf 1188490447982663666200514658400)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 48933972287513)) (leaf 53331750395977)) (.fork (.fork (leaf 53205321) (leaf 56302275)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1163730740281207899548793618518)) (leaf 124802288115811)) (.fork (leaf 4227417) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4505987)) (leaf 54532587)) (.fork (.fork (leaf 132503030849709) (leaf 55040553)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 53598585) (leaf 140203773255855)) (leaf 4588001)) (.fork (.fork (leaf 69827109511271) (leaf 4473257)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 123709622395033)) (leaf 137997233119347)) (.fork (.fork (leaf 4587981) (leaf 54843921)) (leaf 4538835))) (.fork (.fork (.fork (leaf 43756789853) (leaf 127008827564131)) (leaf 4391251)) (.fork (leaf 56908557) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 20 4 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 54628696190)) (leaf 121509793341517)) (.fork (.fork (leaf 44535523156041) (leaf 457335431929)) (leaf 53582199))) (.fork (.fork (.fork (leaf 673) (leaf 4260111)) (leaf 35737953542169)) (.fork (.fork (leaf 124805644050563) (leaf 4587999)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 693292364427837482149534138376)) (leaf 66528440279095)) (.fork (.fork (leaf 70927023349823) (leaf 4456841)) (leaf 4538755))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 43431850270727)) (leaf 111610833232003)) (.fork (leaf 140204578824383) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 124808731320451)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4276601) (leaf 34638307581975)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4563499) (leaf 65427989127267)) (leaf 110512261111943)) (.fork (leaf 137997098901619) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 135805324288227)) (leaf 139103322218701)) (.fork (.fork (leaf 4292907) (leaf 112713163448397)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 450892194535) (leaf 767577834835439091427274276902)) (leaf 18144022437905)) (.fork (leaf 55530505150469) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 54319569)) (leaf 100615985488007)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 58219437)) (leaf 4473301))) (.fork (.fork (.fork (leaf 467537224469) (leaf 127004935774343)) (leaf 4555181)) (.fork (.fork (leaf 4407767) (leaf 1262776220732490710621275799678)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 96216999387271)) (leaf 457066963705)) (.fork (.fork (leaf 4227457) (leaf 58039191)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 57990033)) (leaf 85214231765019)) (.fork (leaf 4538777) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4211027)) (leaf 55401045)) (.fork (.fork (leaf 56548065) (leaf 97318389293101)) (leaf 4309293))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4473337)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4456905) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4309289)) (leaf 124808194449539)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 70927023824991)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4440571)) (leaf 4325755)) (.fork (leaf 4424105) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4538829)) (leaf 4391241)) (.fork (.fork (leaf 17043571204103) (leaf 99509359386645)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1030033819615609698665949691936)) (leaf 136904298930377)) (.fork (.fork (leaf 53823291506) (leaf 56924943)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 119310501748873)) (leaf 4587977)) (.fork (.fork (leaf 132506789404841) (leaf 18144022454287)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 97318390276241)) (leaf 52231030431771)) (.fork (leaf 56628540153895) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 123709890863261)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 47834058006599) (leaf 1064700371882249584611597336622)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 52642485)) (leaf 752720740753933180650568089616)) (.fork (leaf 110511187435657) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4489647)) (leaf 66526426865737)) (.fork (.fork (leaf 4522451) (leaf 89619258433539)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 851768033450251791294591041560)) (leaf 85218258313243)) (.fork (leaf 57039645) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 812149115899473287231209766920)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 109411004637315) (leaf 123709622460577)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 123709085573325)) (leaf 70926621139049)) (.fork (.fork (leaf 57105189) (leaf 931005867666333557036501762104)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1208304440340565946931072008296)) (leaf 105015105904807)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 443777786579)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 45099130993)) (leaf 114912858317001)) (.fork (leaf 76425118900227) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 140203907735759)) (leaf 4227373)) (.fork (.fork (leaf 107211712913411) (leaf 1049843277800703140339202981928)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1109252612881106658073752371264)) (leaf 58384685)) (.fork (leaf 132503030833297) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456895)) (leaf 98)) (.fork (.fork (leaf 57662313) (leaf 58384705)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 123709085556937)) (leaf 841863303177095435342177665044)) (.fork (leaf 46734143692805) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 43354087511)) (leaf 106114751783085)) (.fork (.fork (leaf 69827243728991) (leaf 139104664461493)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4522401) (leaf 95118293082253)) (leaf 4530727)) (.fork (.fork (leaf 4489725) (leaf 585)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 455858856691)) (leaf 4407731)) (.fork (.fork (leaf 100617059377319) (leaf 123705863938201)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 438945358537)) (leaf 861672762837928402911926845468)) (.fork (leaf 136901614297269) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 116008879808643)) (leaf 4538839)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 35736342732825)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4358521) (leaf 55237185)) (leaf 822024830477183337389646970892)) (.fork (leaf 1158785629363652716749034520660) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 713101823203226734181090525200)) (leaf 121509793849421)) (.fork (.fork (leaf 58384725) (leaf 57432909)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 130306155323469)) (leaf 467402990357)) (.fork (leaf 101716973494325) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 96218744414351)) (leaf 35737953558581)) (.fork (.fork (leaf 136901614280873) (leaf 4342041)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 85214097530899)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 113809185431687) (leaf 4342031)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4571553)) (leaf 4505993)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 119311441272983)) (leaf 4522419))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4522453)) (leaf 101717107974313)) (.fork (leaf 931005867408065628105368862776) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140204578791547)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 65427854876743)) (leaf 4506085))) (.fork (.fork (.fork (leaf 56679153) (leaf 139105067032699)) (leaf 131407277777123)) (.fork (leaf 4325697) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4555259)) (leaf 98416693764227)) (.fork (.fork (leaf 464852542219) (leaf 633)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4555237)) (leaf 452368769771)) (.fork (leaf 140204713140347) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 123708011454621)) (leaf 4309265)) (.fork (.fork (leaf 4227361) (leaf 56875785)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4473305)) (leaf 45631544647683)) (.fork (.fork (leaf 31339638497305) (leaf 4456849)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 123708011454623)) (leaf 129208120270947)) (.fork (.fork (leaf 647) (leaf 29139004465157)) (leaf 58384727))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 16516702610843853027)) (leaf 42336097181701)) (.fork (leaf 101716972740661) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 112706183602245)) (leaf 96217938911367)) (.fork (.fork (leaf 4571573) (leaf 86322064891931)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 55450203) (leaf 57072417)) (leaf 4473241)) (.fork (leaf 1228113899115946189564484649072) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4374811)) (leaf 57730333810761)) (.fork (.fork (leaf 99516339658901) (leaf 87421711769627)) (leaf 4243715))) (.fork (.fork (.fork (leaf 4391269) (leaf 16084304263614980227)) (leaf 136901614280857)) (.fork (leaf 48933703852101) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33146a8c8831a9f2f5c20a4d4d969e2d545ac8b5b0fb1352668d8b1318062ffc15881b50f02348a6a5cb8b1a962e2462f8c631a921ac26a5cc61158135266a28797050e2aa43138ae29a8f28d435082e49a8b29b46a28b49169627242a1809709d5351668c8977022221ec04b89c916a2150a6a1cd3b1a8616a45548627126234a45718287012e318c2a14d439a7624c45c38d4198be1ac269dc71b047a34fe476828714da34f469f8b4b16a234ea69fcd3f060e1fec4768379050e2b0404b8c2b0a8534fe08884eb12ee34645a489c9184630942a18ac10dba0de43fd4d3d969a2d4c69dcb051a32272469cc87b12ed34de194840d095934d65a78b550fb2077a699c4a1076a04a440b8b0b0c9603b4523810512d134c65a78b55160a34644e4806d12ee21ec697c4630a8534ae5328d2a9a5b1b64695c81508f934a66948b8518c22b02694cc5f0d61349e2498bfb104d34965fe8c011a47124c67a88269a430cdc5fe89a119ee124a68fca971a3b285c68dcb13074534663b886449a2f1e142e64d15874e1732689c91d0b99344650d85cc9a1f1a2c2e64d0d85661732685c8210b99342624885cc9a0f010c2e64d0595a61732681c7410b99340613785cc99ff173422681f299fb173417981f299f7173442f81f299f317344af81f299ef17342e881f299eb17341ef81f299e718ec3604cf184a61b02677c7d30d8133b621c86c099d7018c3604ce995fa1b02673c85b0ece1732672c85b072a1732671c85b12061732670c85b0afa173266fcad910b53376473885a99b7157c42d4cd98d9a216a66bc86d10b5335626e885a99a7040442d4cd18f5e216a667c85b0b82133a666c85b03c6133a665c85b0d6a133a664c85b05c6133a663c85b097e133a662c85b01d6133a661c85b158a133a660c85b06c2133a65fc85b11a6133a65ec5cd041a03d265dc5cd07e603d265cc5cd003603d265bc5cd166203d265ac85b10ce0f6a659c85b09ae0f6a658c85b01fa0f6a657c85b12ca0f6a656ca890d8132ae1a786c09953230c3604ca78a661b02652c1530d81328e4db86c0994318bc3604c9f848e1b0264ec7c90d81326e21786c09933015c3604c97881e1b0264ac6c100820bc2649c6c115a20bc2648c6c106d60bc2647c6c10aa60bc2646c6c102e60bc2645c6c104da0bc2644c6c10fd20bc2643c6c114aa0bc2642c3db0182216a641c3db152a216a640c3db0df6216a63fc3db064e216a63ec57101e931ee0c780f498f30a2c07a4c77813603d263aca7301e931ce1fa80f498e31e9c07a4c6f878a03d2636c94901e931ae07a853b12b531a607a89c312b5319e07a863d12b5319607a825512b5318e07a843b12b5318607a806512b5317e07a8aff12b5317607a886f07b5316e07a84df07b5316607a810307b5315e07a896d07b531563ca86c098a70ecc3604c51925e1b02627c3db0b4e03d2626c3db039603d2625c3db145603d2624c3db0d2e03d2623c10f07b531164ba83da988717941ed4c41841e0f6a61fc01d07b530f659983da98771e941ed4c3987820f6a61bc94107b530d61ed815b000130ce1ed89bd000130c61ed8637000130be1ed824f000130b61ed87cd000130ae1ed8433000130a61ed805f0001309e1ed8af7000130961ed87610001308e1ed838f0001308628e81f2983f18640f94c1d845e07ca60dc04503e5306656b81f2982f1d140f94c1586e207ca609ca5b03e5304617c81f2981f21940f94c0d89aa07ca605c1f316821732604c1f30f6a1732603c3d303e530160f98a4b0b99300e0f982e90b9930060f984c70b992ffe0f98acb0b992ff60f983670b992fee0f988db0b992fe60f988f1099d2fde0f9856d099d2fd60f989f1099d2fce23982f097e302a41784bef8dda0bc25f6c453099d2fae04284ce97d3297c2674be790d2133a5f2c4d9099d2f8e07f84ce97c3259c2674bdf899e271c42d4bdd899e190c42d4bdb899e242c42d4bd9899e161c42d4bd7899e11ec42d4bd583e605544ad4bd383e626e44ad4bd183e618c44ad4bcf83e609244ad4bcd899e1acc0004bcb93f60bc25e4c67505e12f1e40382f0978b11b41784bc385e202043604bc185e2295c3604bbf8d8a0bc25dec2f105ea1b025ddc2f110c21b025dcc2f109a21b025dbc2f10ba61b025dac2f103f21b025d9c2f107c21b025d8c2f1000e1b025d7c2f101de1b025d6c4a305e12eae2db895a9753075c4ad4ba79476256a5d2c6a912b52e8e16d895a974321244ad4b9f896a256a5cec0e312b52e6e55b895a97331d8c4ad4b978722256a5cac95b101a03d25c9c95b014e03d25c8c95b14fe03d25c7c6eb12b52e364ad888d01e92e2e4ad811f01e92e264ad85f701e92e1e4ad83fd01e92e164ad802b01e92e0e4ad8b1b01e92e064ad891f01e92dfe4ad859701e92df64ad853f00012dee4ad816100012de64ad89c500012dde4ad864100012dd60c082f096e7278c1784b7184fa0bc25b7c45905e12db6000808d12b52dae00086d312b52da64f9800096cf0a340004b65900200025b1c0010a2a0f6a5b0c00113320f6a5afc0010c220f6a5aec22900012d6e000803f07b52d66000873f07b52d5e00088dd07b52d56000855107b52d4e00089d507b52d46000865307b52d3e000826b07b52d36000844b07b52d2e000807d07b52d260008a5307b5) (ReplayFast.packedGroup 6 0xc84774cee90d013bfe3c4843d1dfb19ec2804efb9d6e1caa77ccd511296011a77bc2bb010d34762068d1d01913bd651c88bc9de719ec503850102f21e2477782bb05f6021a778c5b50ed13bbe56a8ddb0e853bb642988d49dd72aa42d4850b14223ba603a896902d221c42e284c09dcf13040b480749dcb0fec0c94ee399f233fc2498d379342346c69b862c9d273a4c1554ee198ba32d465d81fa9dbf045c51f4edd83260fec1204edb948e3b6640b80ed0c962c2a76bc8830b71348612281511a4212b276ac22b192d3b4e0448af91d7a1fba768cb4f1986331417e81df0c3a1fc474f4ecf81160fb4766c6b91d972b1c131877909023942764cb0513913b1e720850b102e2c2c32580ed148e04143f882350c3a1984270887107a2171442984c111aa05a4223807503561a04547832100761e5c2508aa9028e189c69489eb1a5e2b0457182871d02351417e8b4f16093b160bc8087140e125c761c98d12493b062da81f49d7f35d47088d9f17cb2c345f2864c9d7b22941ab4ebb9cca1eaa75cce1d0b7e19744074eb787aa26ca75ac52f02993a0e6298e829d6739dc3144eb19b8e07ba757cc5718b631746ee88e11d5b1fcc0b381349d570a94754c969040221c44aa4e9f9d3e2d244e484eb1a86142c40b8b0b0c9603b4523810512d13a9e60484509d4b37246628cc307961eac1aa8ab51192184c6dc8c49189a325a751c5cb18760bb2750c1a517360a8a74fcd1912ee04446a1850b102e2c2c32580ed148e04144b44e9d9a762b0274dcaa90b52142c74cc81712d22c2c082864b148e03b274bcc230a853a561558e939616192c0768a471d2304144b44e7f912e0a143428c531b920eb439c8e7f03dd397e72f8b469d1f389c17d89bb1b8605da746cd6b16e635d42df8d689cff0f7473f81e49d1739e44d94e8987ca059c4e54e879c6e27e43558aec9a7b37b44ac4d2f96ae34bc69e4d298e9a10943138aa90f2e34a2742c68512b13a0e39c81e49d0330a46178d449cff28e41024e7d98a633cc2738365117539ee711812b15da1aac13a4e7987aa2d1a73bc8a5155539d60a6852f0c9139ce109897d156a1f742c44e718f6239be1fd84829cdb28e41f24e6b8b6a1772734c7391175399e1ab8e65914a08b2731c7dd13962ad451c897d07ca084c6e986ae9cc31cac72fc3d5002139761f5852f0015396e5a38e5987aa2cea72bcc33185e2b045ab8d3d0a86118c69489eb0f2e394c3a64e5595c62b02729caa90c4d34ee57182869ca3181c7288991039a34ea728cd5903be0a1c727cc27185a35126a8c66f1aa134864d08cf719f63484721882717f630047264d218f3a144c1588687065210346904e4d89260cdc68d8e4b86521032724ce43104d391e1588329081a12b4216862d156226845958cf71c8b144c34384929c872c4c3c04d1b9a3606d268ecd1d018539064988d3a9a7f26bc69f4e3f8ee2283271ec0b9151938ee37a831c9c7322542814e37824e263a71ac603044538ce20480369c632c943c74e2f876224b2716c5a3038d38ae51486949c530afc4174e278936034a712caa10e29388e19e88b29c4314940a04e1f883a012a70ecadf0e91386e1ba88e89c3315940c14e1793ca198a70ac2810fe9384e22e80929c23042c4b84e0f8bc2082a706c3f1002d382e59787a09c130ef449d4e078b620742702ca350d41380e16988429c0316ac6954dff839e34aa6feca2f1a5537ee34d8d2a9bf30b2c6954df7907a34aa6facd2b08f21b026f9cd2b016a1b02656ccad1a5537c62ff8d2a9bdf087c6954ded880a34aa6f5c0331a5537a65908d2a9bcf1e2c6954de5875e34aa6f1c9291a5537862cf8d2a9bbf070c6954ddd860234aa6edcd2b10e634b26eccd2b09c634b26ebcd2b020e34b26eacd2b041234b26e9cd2b07de34b26e8cd2b002634b26e7cd2b165a34b26e6cd2b0f3e34b26e5cd2b077634b26e4cd2b10361b026e3cd2b09121b026e2ca611a55370e3678d2a9b830bfc6954dbf8ee226b26dec7710c4936ee3b884229b731dc429c83da9b6f10a46964db580a234b26d9cae91a5936c63a88d2c9b5f0df46964dad9a5a00e41784dab9a5a1e441784da9954634b26d3c7171a59369619f8d2c9b4722d46964da18a4e34b26cfc1431a5936764d48d2c9b3718846964d99847234b26cbc41f1a59365669587a31a59364e69583bf1a59364649e8d2c9b1f34b42d98d2a9b1b34b40e98d2a9b1734b451b8d2a9b1334b43518d2a9b0f34b416a8d2a9b0b34b44228d2a9b0734ac2598d2c9b0334b406f8d2a9aff34b45598d2a9afb34b43928d2a9af734b41a88d2a9af334b457a8d2a9aef34b416282f09aeb34b441a82f0975b2eb46964d739a5a0b846954d71897a34b26b7cabf1a5935b63978d2c9ad70d6c6964d698ee2085a6b3cd2b1a5a1bd425985b3063a20e43be4d658e1e166c2fe8813054226340bc89251376125c0434d339a66051a6b1c8af17b60bf26b0c4510925357e0088d5d87aa15fa68fcd1f1a362c4c01e860f06520cdc15881b50f0234926accd3b0b5224c4554862715c634a26adcccd13421cb42dc8d570c5a12b46ad8d1b1626347c66182b1036a35243c083731a4a12ec19b83c70c1e0b3c0a881911ab1356e194840d17b20cda6acc6e31a9d355e661866f1aa1355615f882f196232d44c34d538cde)) (q (ReplayFast.packedGroup 6 0x27342a4832b091a0a64468825f00de2e745cc8b8ea02719442a450119c2619927fdcffb13d5403e6a98bd91f4940364668b009db7352c4b48edb0251402e409898ca0132eb413250079b56367c03784ed1a81347668e8336a00b37cc6e08c5510ee084a7e2cfc51a813b0e06688131d853fbe396843d0cf614043c4882b19fa2d545af82fd027a077c3308e9f0fe218740668925131a204c5808abd06e6352c7f78968a00738846588cb30645400628f8d830e113f467088fd09cd333b47344fff970e350409488171616192c0768a47020a25a27fec04d0ad206246978ffb884a2b026abc66f09e60f1c073825703460c640188693134a22bc41582fd0f12355c7fcc5010b7219ec396843c9fef0444275897713922d2468c4ff59c8e3d4e7d28e489aa330d46628d4d1a9e0bf41e3813d10561e24280867b087a1cb425d85b906e633fc6a84d259a4a3d4a7f9c7fd087d3fc630e827a9a472f747088d75161a05ac54c89810f5a35a46c789509a93144c5e78bd317fe300c6a48d230dfa0bbc0648db303ed3fbe43883210b8a3b9e77386809fdb387457c8c3d0c71350655487971a812f967088bad17c93fae7088bad0462369c1324f3f9b921b2c0444f9d9f3a3cfc6ab4fe9995a385c4a74fe7996632bc67986db1175392e6028d491c960cda7f2c2350cc13f8e6148e9f03bd3f866568e17029e29027efc0791b0a2442693ccfd19f2346e1588d1b1c86349a76dc1051db53f7676689689fb73b943d84fd98a5e0faa7ebc2dd10053f566418c81184e318c62f8803051e1ddc701858a9fa7397c4ac4fd191d634f27e7c4cb1baa29327e6ce171b562e7c5d586469f973844475834b1f793efe70b8dab1f7d3f2645386c9026d3f1e00582d9029a3f0a7e2cc551be62e44706887d0bce011c42888771b82084a7e1ce3719da0b740518aec9f8338dc67682dd14f62bb27dfc9791b42191a7decdc712b2397c6a34fbb9f5e39846a34fb99c1604da74ace9504593ede4f0886a9f6b0ac437e4fb3837e245c5274fb1995a1abc0b1894e9f5f32bc65882509d13273c7444fad9bea139c679899c9f570d5459e8cd09f5306ac5474fa79c2e32b44a7840b0b793bfe1ea89569ac70dcc783825703460c640188693134a358c4158d5b1dfd3e9667a8cfb1a6f124c69b83369f472d3c5a58f229f4310fc3fe835e9d6f3adc4ab4f9f87f60e027cecbd9066d3e6e64d81a71ef53e6670b8cad0b0a028c16e85bd15da3e5e75a800a9c83142c72086b09d5b3ab46ee4f959aba2cea7c9c9bb1b860f5c3dc800307ba0d5455a82d9147203e4116890501ca3bbc05882511c4a06ec7704ee3805a1b2c57c4f4197ae3d02744ce17195a15d42738e889eb33d645fd8e469ebf06fc7af4cff99fe26843168ee309593c262608f0907993e461fd80ce9dc733f47714f8f9b8626ec3774ee39dc62fec5fe8827066e390c78ac40d05620ca2771cf151dc53e364dd8ef29f1736dc5a14f878b263e1a75ecebd15553e26289848b1f0f1a1c48c8d269dd72f645eb8eea9f0b204c0914f83865600246034f8192fe16e27bfce171462253a7bdccad1ef53df66718ce70ce13dee70b862b129d3d4603b8f509eb33d4c256842d0c5a2ac44d08f59066d3de63658f649a9f33146908d4e9eef389c5a14f758b6a07f27b9c56310d53d4664c8dc70d5617e47a880529ee3355c2dc4f6f9c7220627b6c67b112209d2788cf1113413a262c48e890d5d3dae4b488710b893da606484931a361bf27b3c07108162c1a7b2cdf90f0e3b4a7b1c7f31bb93d86737871c9ebf0ccc0304f5d8c2e0f5406b4f5b9aa616e27accb2b19f63d5e28988271eab24642454f538b260ac4194840d066d3d062798d210cde10546608f409e73391c33784f3078e1cb425d85b906e625fc79c87fe9e5f389c7974ecd8bbe3b32765c1e71d95347e68f801e9ca30aac7284f079e0e0b7a690cd210dc53d4674582ec9a47164c6914f339e66265a7a7cab116560cda775ccc3199a10544d08337022e2cac3ff8ab10f8d3a4e11a866109c20f4442988d5088e16347498eeb06421fc4313861d05fa3a0469d8e569e773cec57c4f4d85fa3d2e30e87f09e9337d46798dff133a3a3c1978f4787aa185a7a2c9051e8714bc0014c199c621e3460c82209e830cdc4d08f3f881a3c4279ecf2b1de53cee25b8ec1149d3ce667c8cff09260cdc4d086870f8e144c5958ab09e6f2ad41168e8e9e6b249424b4f0d9e1a1fba799c8271e63246440e4f2f97ea2fdc0024f2d9b863804058836f15b63cae7128ee09d273a4c7284f2987aa1caa78acc0119f233f467f8493104e3c544d04d258b26122c34389191a493c9e2898d2389161a1c48c8d229e4b0b643814ed39b923b4a791ce1f0fa13c6652e8f189e430f5453e4e479c8e0cda78fce47066d3c7619087969dc73b8c19b4f1b8b02140278ccdc91c02248c7694e95914a1f7277bc7891ded3a6e7288e9b1a7e3a544284f1785b22ae278ace430c5a1a1c25685130f393c4e3e387fe9e2312b43164e919d22291a787cdf513393c3645286289d2b34f474a83cc9a7b371c69e4f0b87f60c5a784c16900ea2842696ce131a5934ae55e8b009a5b117c3fb8d2d02ae34aa783cb371a3f0c3c690c1911a42347c1674f058a5a2142779c0cd124a3bcc4c64f038f1220aa780c4a1076a) (q (ReplayFast.packedGroup 6 0x1a0440b81470d620c845858ffd1cae192c57180ed0c4e14b44aa9007207e385c8158a411bd21c4c6f588510402032408985bb0142400281fc9691b5a38b44358309207a1cc481f8bb71d4e36dc5348178a07f198443888171616192c076895500de40746d08d9710a208041578fd0a07b0c245e48443175640da803cbc1194a32ac65483cd0e62401c43550398dae40e48158de91bd6214406481130142101a81cc6d7186a3f8c066823513c21fc4024849710d636ac18485050886101c01a87db179238ac5008e23203a1cc4043874b1f7540ae70b86ae9f8b3f142fa8b1920553f1624986871c86209c50e83a9205721ac0648ca91bd61aba81ad035207630d47f187f100921c3c2cd85fd01661dac632903106e60d6466689a11a360ca47ce894b008e16e455e8b011026263449280cd046a278433082a1147e3bac37e85131a0219541aa8411079637cc7408287186630bc8158c351fc608d44f086611dd6144c2458df318be3a041438c33185e390c48c868704d2294424987230bea2c644b4886b019221c46548deb2066171435784c11c1a036c390816903be01d47808ec70d02051c35883211ffa395c3988ae3142614b4428811b1ada08845d28708a057209c5fd8a1d0752124c4b480c910d61a1c4388deb206632a42c985c50d5e14d452884c11c1a036c390816903be01d47808681028e0c847fe8e570e622b8c509852d1832046c4285035986a3f8c3f880490e1e166c2fe80b30ed63194818837306b233344d08d1b06523e744a580470b722af45808813131a249406682a1147e3bac2898d010caa0d54208871d206a40ac61a82350cc23bac2898c5f1d0230cc6178bfb092625a4343859314a2077c7808ec7028e1ac47fe86d7206e1cc46288e68a057209c7218d610d0e2fcc2494e69996632bc7345033996a32bc0bc8dc51bf6155a6b0c48b196a32bc72189190d0e1eec2498dad1d4e36546db81791b8a155a81dce3d186a3f8c3f880490e1e166c2fe80b30ed63194818837306b233344d08d1b06523e744a580470b722af45808813131a249406682350cc2125c1508a3f1dd61bf42898d010caa0d5420888cb0bda37cc62f8b911d020a1c6198c2f207638f461a8fe30fe20124387859b0bfa02cc3b58c6520620dcc1ac8ccd1342346c1948f9d1296011c2dc8abd1602204c4c68925092e03341508a3f1dd61bf4289848b1a0219541aa88cb0f62317c7168c7118e629a40bc8d61046a198477585131d020a1c61a8c33185e2fec24989690d0e21c42c985c514a213040b481df00ea3c047638681028e1ac41908ffd0dae395c571852d1c5a38f433690331c56180420384871426044c043873110a222dc6558d469ac3209c72189190d0e1eec2498dad1b6e2fcc6b0503ba06a40ec61a8fe30fe20124387859b0bfa02cc3b58c6520620dcc1ac8a3f199a268468d83291dd6144c72186870926077c7ce85b9157a2c04409898d124a033411a866112d221c42e284c102d201d434083211d020a1c72b8ae30c4e3c042968c2f1866051c7fe8dad091624643dd8acf1c7a27844a586fd1a0219541aa871d0bda32cc6578c5519da22ec5f9873920563584398886b1b0a3f145e4806ea077209c5fd849312d21a1c43885930b8a2944260816903be01d47808ec70d02051c35883211ffa1b5c72b8ae30a5a40dc3988c51207638340899038a07738f465a8caf006a101c7118e2b20663bbc0bc503984263704428503790fa284c01a5035986a3f8c3f880490e1e166c2fe80b30ed63194818837306b233344d08d1b06523e744a580470b722af45808813131a249406682350cc20a8451f8eeb0a26340432a8355082217b46f98c5f17223a0465a8caf186630bc39188f30a6a124c0bc86871dde37142c98e431c562944413896903be3c0476381470d623ff436b8b231c1a21f41098c510e6140ce71e8cb1195e40cc2f98983010e03240578638a06732c46578601080e121c5098113010e0944398837710a140c662f8c3517fe124c7f187f100921c3c2cd85fd01661dac6018969104e40c47218a3f0d0e144c775503198ca318c63088cd06b22c041b988131712077c4c686b1124a0334763502f9c4e32d465781591bf62382816c8970d0a3f4a7a0cbd91e813f4e7088dc71c0a3f4c4a9502b9c7a36b41c48af30192011c6d787231d4d40a66558e371c0a1aac05e805320421ada78fc6d107a1403e5de8bb702e201ec6ba8be51b0635a27facc0518062ffc7fa4f059c26279a694ce3d10153c36705829ea02f2f746ba8d85202d3cfe0b68f3f1e1a0dfa5f0ce3b0b222f843be4e9b98522c145a782fd0c3a1fc47058c2703be3a4c74d89e907993fe60948ff9076a12840a38d2913d6309c6168c311a8a34bc560828715c61c847824ff983be142c2d48aa91a7e1c844284d51986a353417e8d51027a2ffc601882b1ff2354c80788271c862f6478f4ff99ff21e22813cc8118fe086c6f785ca9d97041476550259c76363c6c18b0e9dc338944b08ee0a047314c6768cab0e7207941bf90219dea081280fc8111ba62a126abcbdb1aad407640b8b0b0c9603b452381050cc22784438886b0b8a367c784501b95c619a280cc3571fd9405e4a88d8303fe35a42ca83109cab2d2c5ab8b61170e2c146a08d450c4e0a1c6308e54a02b2a643f58bbe9733) (ReplayFast.packedGroup 6 0x35867138bcf17a60f3c6b885ce9ffb32b46f4902a9c8738dc1bf4f25975a36945864fad82f2281c4c64e7d981232cc6578e7d1f5a3c942524d2d8a5e1a0a73dce27148613dc5a150059c2e01bc15386469cab38cc447502f9b8640ba6a0cd2f0c4e30d46a0832103bd3b1e70988b09e0332ac39c8c531a8d354e70985229d0b371c70882851d093d2e03d8d6b1e95396672c89569a9f353c1e3872d097616e41b98cff1aa5395e1ea882c9a870a4c18a8d1a9847156c4c687d510253d2e6ba8b73001a35a274bc113023604da764cc6118c6351c7dd87b116a336e41fd88c89e7f32a44918e3719e22f746fe81971e7d3fde36e830709d63fdc5a88b4b1d913fde74b8ff69f53214c46a84471f513b3e01883191a4f068c7a0c2571e0f3c1c07383c71e820ca469384f31d9e19ba766cecd12d134661e384ba9ab32f5c6ac8cc10706027468c85ef082935666ac87571341356653a8d589d3f1dac69dc0b31ac717f47eec59b0e1e2d865b084571fb9355e0bf8d4b9a96355c7fa8d629d9f3fd41b94d4b99fe355a6acc3f71a331ab468c815f0ed602cc2fe859b0e1e35646138b6108ae081c52380ed0c962c2c40b81291a953466632837302be1dac05985fd0b361c3c02487f11a323b3c19d81c1043a2a1c29e83989d9f2b747674d5983be2d8422b8207148e03b43258b0b102e142c6ac82871a7625a4766841908ad2d8602487f10832346269acd350fe218746198b6105f934d669a8c251d3d34d661881de9a33346469a8b4f160a3a7a68ccfe305f934963ce8d250a2534ee74082fd169e2c1469d8d44985f30bc7a58d18985f30bc69d82fc9a3334646118e9e9a3330b40ef4d399a72346281dcb4d16a601b27c3cd31028e12841da83211a6934c66988b61969e2d545ac84409a772d3c5aa806c9fff3bac7ff86269dd73bac69d8b61169640c2775cb571ff62b02818cb051a893f8e61a8fe29ff73fec81880f513fe0f6a818d03112b6248407a5031800228841ed4ffb9ff640c4000868f07b540c64ad83ab01e93fee07a819f07b53a364118a9913023a32698cb5916b63fec6984d3596b22d6c69a4f9d9c760baa697ce81050e30cc617874d15c627ac6978ac09a3733344d08d1b06523e742dc8c351fc61fc4024870f0b3617f4059876b1d020a1c6328d010caa0d54818837306b228fc77585130dfa2af4580806710260a844c68925019a125c11a86611f0e40ec6a1896910e21714260816900ea1a040ef83211cae2b8c780852d046a19844b488710b8a13040b480750d0230d40ef832118be30bc6198ec70d6239547bf8a11102e2c2c32580ed12aa20fc1ec8411079637cc8028e7b193638f45c28e1704d232d4657902b1482374c6ea8de71bd21c4c6f58e15079a214410080c90b7634b412e8d6b114e38ac18988e102f1401611a866112d221c42e284c102d201d47bf8a11102e2c2c32580ed12aa20fc70b88cb079617b438c8df315e632a48158a411b26379c6f48deb10a203241e6883f1be62e446588caf18520a9410090051b7e36ec6288e1d0a5621dc1098dc502f236cc18985910efa38cc41c86390af2156a802cdf3172232c46578c5510ee084c6e281791b660c4c2c88e33104a021c4e787ce9a8740ec61a8fe30fe20124387859b0bfa02cc3b58c6520620dcc1ac8a3f1dd6144c7c383d9159e09a43f38ccd1342346c1948f9d0b722af45808813131a2494066823513c2198409182a100ce1bf4680865506aa07b4120844508220f5c2f68a0518be30a47fb8d431d020a1c6198c2f10d6401461a8fe3046a278443586611dd6144c62f8c291fee350c7408287186630bc7218687092625a443885c5098205a40ef80750a163c047638681028e1ac41908ffd1cae2b8c2968d611c7a00a481a4d6190ee3bac2898e430d0e124c65a8caf17e6358460984b102f240cc77780c91c56368c5f05005904e25a443885c5098205a40ef80750a163c047638681028e1ac41908ffd1cae2b8c296900512d230d47f189e110d638f40de9034a00b40146d180c911f6368c80e80c8a00b14146d58b910fb625e44288e0d200934b65d6873d02e224cc224850f1a593dfe6148ff71a8630d428581de9cf737cc6c98e7b0eb603246d38d9d1b520f34100885119420a947bf4e7b9b2620fc70b8df3205627d40ee5035819221dc819901d206a38dc7068aaf095621443988bc916e23efc5d38c9f141233b473d5035a06a38ac1a988fd10a2156c4bc8d6d129a0cc281ace310eea16245488e2310aa09d4398852109da2f245b88a08a03b198443888171616192c07689551b26367c80e8da11b2e371c652821b0b96214410083531b822abc7e7841b08ed3e1e7c3848aa07737cc6668c651a0219541aa83cb134230d47f187f100921c3c2cd85fd01661dac818837306b228fc77585131a361bf41948f9d0b722af45808813131a2494066823513c2252c023903b206a31c47e28c731c5a1984150848b07ae317c6148ff71a863a041438c33185e2d8c81f8c351fc6033411a89e10cc230a47fb8d431d020a1c6198c2f16c6164c7218acf14a2209c4b488710b8a13040b481df00ea142c7808ec71d261a040a386b106423ff472b8ae30c4e14b48039038a07f1a1c2498bfb104e25a448c887104d22b3c52887bb0b8a13040b481df00ea142c7808ec71d26)))) (q (q (ReplayFast.packedGroup 6 0x3c760ef8f1d0d61390672081de9f533ea40ef51bf83be0c841da4d5983be142c2d44f31866e124c06488271e62356409885ac9ab323046ac4f159e2a0cda766c33707720d32690c415008e220c4a54d19882a0dcc6908d189fbb10540238d210f513b5e76b84149dbf3b7c20a4d3b86e6156c69d8abd00cd347e1b980471a3e12ea7a0c37309e63462695cd2b06e53a7e74f835906e5358e6b182a102f13c6e0bc8f411e35349e69386f104e93e1613a8f851fb93b3e17e80871d9e289c09e4ff185fa21ac7f88ecc9e070bf4781813ca37b1ac40948796a37700ec35851b98926032434388a09e673ccc2494f558192209c7aa88a09f6b3ed40644f079e0e18fc2ad51b78faa156a79ac0871e6a2d82789cf13134146d64d08055013946ce02384f30f51352e023897f12953dce6a58f72977f1ff432b8bbe9ad31ff427a8d68a3631ff457d51af8ffa235a8d6c651023235a28d5c65104cd46a63288764a34f194415a4d0182ce237c6804cd182ce176c6684f6382ce3d8a64bc1670a2e325a8d2c1671689468e0b38a02a343059c3ac519f8a5e080c668519d8a5e04cc64b4b5f8a5e29ac5af4db98a5e211c6dc519b8a5e25128ccc52f0709465e297873aa32b14bc3ef51938a5e127a8c8c52f0949463e1ea83e919a137761ea808f1bb946361ea80e11b71462e1ea829ca3130f5449f518787aa218a8c2c3d505712e3e07488ff171d460e07483111ad146060748ac2a2ff03a439b517d81d20962603ca8b12c6301a8bdca8b13b22efa753ca8b0ab23a9a8bcca8b02dd45de5458732a2eb2a2c1b151738bb209fc6ee51718bb2228c64b50bf8bb21f1485f516f8bb207546dc516d8bb2227a8b5c5d9058145a62ec8af09f3f0fec0128f9ea2cf0fec32a8d00a2cb0fec1c090bea2c70fec43c8b5ea2c30fec0e4515f87f603e28aec3fb0a81456e1fd8494a2b30fec584508d8e0e196c84651578e0e0a645c751558e0e27028a9c7070b3945463838856a29f19641f18c069b23196400c8d90a29b196437f8b5ca29719641398ea6a29319644c08d68a28f196442e51458cb21d4a8a1c85105860d0a8a0c851094214b269fc851155234fa80dcac10e6210940c44ff795821cc480d8ff6a27f22944eb8d00a27b22940078cd0a27722945318ddca27322943098c96a26f22943948db8a26b22942695133914a0762898c8e31d4d44be3dd8ea6a25b03ec603512b8bae301a894c3691b21449e1388bbea24b113c5df51238a9e2efa827c9d3209d44860ce8b8ea23f15ec5c7511d910a35a288dc5f11ad1446603d8d68a22f13e47cf5115930a3e7a889c1751a0144461b68d00a21f1554680510d92d63342885c6d51bb9442622d8ddca20f266c64b51058d4e36e2881c9391561440657787fea1ff085451f50fd924a033287dc4e107a143e64b785c4a1ef04a41da50f58942051a728cb0b1ca134e62b48d389a4727ac69cc4631a713ab67138ead02ed3eee70e8fbaa02f405c6914f519c223d42744ce311d113c967088f24a06f38c481b4ee39c3a3b8a757ce271d5d3ae61138eb89cf736cc73d4f799c3a2f746788f789f93382c7e44ea19c0a3a827e1cc9f1f853d9e7188f669f1f382c7c74f8b9c4e3e2a879ce290c2943c67138004a1df38dc57650ed9c6e1f0a875ce370ea943a671b842aa1cf38c403850e59c620e6a871ce2106454386710850ca1bf388444d50dd9c42264a86dce0b1539436671582d6a1af38142e150d59c0a2912869ce050d6d43467028952a19f2f042bb50cd9c1a2b92865ce0d0e9d432670688eea18f38ac4fb50c59c560a42861ce2b03294306709813ea17f2e4c47a50bd9c0a241a85dce29004d42e6709861ea16f382c45350b59c761642859ce270aad42c66f98212a15f389c47050ad9c4e05da855ce310ee942a6718890ca14f382c23b50a59c1602c2851ce310b1142867188b06a13f38a44c3509d9c52047284dce1d0869426670e8af8a12f387412850959c3a0182849ce0b0ddd424670e863896bf2d7c274508f9c762c3a846cbdf0fd9422e64280dca113384c14150879c260612842ce3d08e1420e71d86bca10338ec078507f9c1a24da83ece2b0d4941ee7188b22a0f3382c09b50779c160cc283ace31044141ce7188600a0e338c4203506f9c4e07da836ce3b073d41ae71d877ca0d3387405650679c3a11d2832ce1d1505418e70e829aa0c3365449a505f9c4212a282ece310f19416e7188034a0b3381415150579c3a19e282ace1d101d414e5ee8950a0a33814504504f9726250a826ce050b05412e702867ca09338140d250479c421a62822ce211459410e71082c8a083388441d50399b920222803ce1d0f9d3a4e71b8052a07f38140f24f9f98162c5a802cdab20093e6e5c985611bd211fc0d3862b1f3623d47cf83caa05732b48154c73997238bc4184fe1994e3f827e2cbc717c935267138d48a01338448044f7b9bd23dea7d7ce1d1f5d3ec670b8fb09d7f2f1c75f4d3d9c2234f2777ce271ddd3f3e71d8fcea03b382c80f4d699aea35a2753cdad1d4d3f7e71d8fdea003382c80050339c4e25746c785ce9fa3328c7e84c139bd23e6a79ccbd91e713fee7fd8440a06b40d4609885b137e1732609cc1303e62a042e64c13899e048442d5035a06a304c267898910b5304e0f980ab0b9940d642d815d0b99) (q (ReplayFast.packedGroup 6 0x436c97dd1a711a14be615791cca5ef33c404191c8a13b32d4658909ca5eb36948fb52f38bc6243c87352f1a4a62e2c5c4923318be46ea977cd6d216d4bb65ec8fa50cdd4bae7fa866ea5d32c140368ffb22dd4b9e39185f5225d4b968a08aaf21614b8e2c291d8a5c3318c6308db8a467450491952df942a473296ecf731ed5345e68b8d0f21c9422e6bc83d505a2422a96dd0811d6e390a96ccc9704094b5e96b92491ca6317c8de52d798be390296ac72d17ae346476b8cff0cdd4b4e64f86ab1d254b4664f92cf8d5643ba966c28513d245047fb52cb9e6a402c6328d2aa5932dbc59a8ea0a18b3ddc87890c509920e1c8a88bcca18b3ddc87884c921894b1e6ae9202a58b178c4e782fb212e3bbc4548f2a9d8b317c7204b6196c200342df8ec49acb35945b052c399321a146f689e923a23d1478652b5a56a34f2960cf4f1e254afe8058f8502723cd295ecdb725154aee463824d1f5a3cd295cc6d720e14ade6d09078a56b458c1eb52b39b3e4782958d21f01324052957cc81184e2a9c3dc91d1239a0d046de52ad98aa4862955d027255339e488352a797e63e0a922ce5309da4912952cc99254737bc75152a1969a2d4c94fcb0523953a7e6328e9ea53b2b3c5f987230ad644bc6c291e6a5373a44728529996e635c488c4d4f8e5a353c7fa8f5aa52f02f486a5295990a32040968d529f13164c7c452939c8a30047245291a4fa4a146628ff51a554a3e62f8e5325123a448a08ed9022646f2662ccc5251b2f5c7ee528ba1e23e2c2648bcca51343dc943ce911db149266138eeb24922d345a991caa50b3314337928397ae3482940cccf1f4a3c440148d1ca4ff333c6629270a4fb3534613900d1d3e402c76d927ba1fa3ba2938cf1324e149e65678593230239147da80291b5e44c293bcdc118be49d678691fd24c149ce662910124e32f5c76f509f9152427a937cd5118be496a880d237180a300c5ff91011e263b3467b8cfb1e6548de91b8c051e9d49b69298b8b171249b49359248a4db2e24931526ba28249a662f91baa4cf380404185e3215949965e78bd120ea1efc83952639a7e317c78e4bef97aa2f3c5f7856ea48f2e2c5c4924718be49247204ee9846a3d343308ee9247549866e09092a4bf34bc924913ca4ab4954726525d8cc23ba292dd253171246ec69f91411e3a34bc927cee71e06493a92ccc0317fe495e7da8f6924ab33d4724524998624922615cf731ed63b9c5c48e53248e3b647488fb71aa2309662f8f1c9fef3fdc61287310e9a0622612cc2518563512929cf1f11323ea477392519aa2493e3308f6aa49b40cc78d524b9b82328c62a8d3d1f961ee43369218a4933a7472752479ca62e24922cc5f2379490e6f391d0a3fb2a7c8fe52418dce48fe2538fdea47b379c64c82af054a474472d8fe8a4772e246a052398dce2f3c5e890730de60c6c8bc91b11fbe2fa482b4e3f971a2e2c7fd87d904ba38fa91bcc0317fe164c7935235a46a2e2462f8f1ca46b2e2c729923398c6318474e9030a46322645c491bb21ea2e2c7fb901b1ca6393c78e4f2d9c4e382c7964f939c3a389c7c94f3b9c3a371c79d4e73972237cc7394d3980da150c4e48ac10e620b0c45c87bd1a7140f670b8e3120793b4e5ee8e1d1da5398e70b8cad1cc538fe582806d1c7d3e863358e0517923efc7d089069f7b328c7088fbc9ecb38745ee8f649e332f746748f189cff38147088e7e9a4701b42a189c915821094691522f80da150c4e48731009a34e27e5cca31bda3f2a7ccce37193e3e627afc5671c3a3d7a743cceb193e3a1a916cbaf0ffa1aec5644f0f9812059c54d8f0ea4572ebc07481e9159148a66bc8a8b0c661d72913cbaf1516292456452258bb228cc84550b19722176418690b0a4470fec257908aa44335e4383805b0eb9487e5d7870709862b22829cd770cb21eb4829521d9812229428c8f0ea0c322943cd9060a4372294420908aa4332e44452897d2161485e6bb81ff20a548566bb81f120a5484e6bc824b0eb948465d782e71591483e604832f1e1d483660480c51e1d482e60487031e1d482634f908aa40f2e442f690b0a40b2e4444090b0a4072e4408a90b0a4032e4427890b0a03f090c70587f90ac2407a7e0c8d9193e3f027d9cdc71c22159c7d94f4998121b6c7a451ff98b2382419c51fd98b2382409d51fb98b2382438651f99c7206c28fbcbad1c2211228facbad1c221f828f9cbad1c222c328f8ce2f197203528f7cb6b1c061262791cbd51e4547b65e78e2d0b5d47ae70a80baa3d336ac70b87daa3cf36ac70b806ea3cb36ac70b8442a3c72eb47088b0ca3c32eb4708864ca3bf36ac70b825ea3bb36ac70b8646a3b7320470787e49c4b389465d85d4a3b3385c65685bca3af385c6568a40a3ab385412d51d39c5e32e424e4c4b9c06312c2c551d19b8e38444ac4eb19c223ac2751ce111b8e3a8a8e7ce111b8e0bb28e6ce111b8e172a741ccab1c0a3a0a70fccb31c3e32f44254bcd979a38945be8acca39701b42a189c90e9a348a813ce11194a409a7d1cbd51f4540e65ee816713be40e28e4cbdd0a5e197c81c51c797ba0f5413c9038a38b2f7445287ef2071470e5ee8455207147065ee817d2071355e4b482011aae1b443d94ecb92d23b2c1004f1f92d2355c78f4eed879a3bb4223858c9ca30f3472880ed0c95) (ReplayFast.packedGroup 6 0x19847db8f6b26a24b2c2a5935301ae3ca49a68e330bf23c245e28f24a6a338ac65a8caf110e4c44777899f232239a29a7cccd196632bc9a78f711e222f6468e8401269a0d5c73b854b26a14d3e91d8fe31efe32c465a8caf1a564c448058eef21fa267c11a8f170cc23edc7b58bc51e12152c9a75353996632bc9a8cced11754d3e3a59096a69b32c4657909b0a5642429a5ccb1195e1d2c4c5909aa69305c48098f2711a2479a9a3cdfb08024b6a9a2cb711d414d066668f111a4a1f9c87e8cb1196632bc5da904d19da380c2908f6d0d560e748708f6111754d0e5c38b71179236ac9a18b87170a2dc45e48dab174e2ea411b91e504ba05941af91771aea487c5df86f326814d0e828876d0fae2c0c8be9177016e40f68f3903d1b024ac653892b0a68329c482d533f97923b9c99e87e720b14cf69869271246e4cba793c5930bea0ea4793533b999a3c4469287e71792416299cce4d1a3a20146fb821b243a17248405333a66a33347b88f110a0a2eac82d872326654cde99a8a51159e2e1c5c48dab23ce47946c085051756416c04c8a710e46448c9168bd922554cd66668f711e2217d41d4933397b23d4c78a5331986a2ca478f8fa8a65f31946668d251e223dac7b886611d8734ac7618234a65b4c349388d2f1712494c615923723761f9c87a8e8117922dc482c5313a6263ace61a8c5f1a5e394c78e8f6b1dcd4c4e5e4930d24e23d3c6978c351ed63b9c8df91411b424c4c3f387d722ee40147ab8ebd1d663f02989cb711d414cae6328d5b087a3bf462f8e2b1a5e30d46668cb5195e30a47888f1f1a4a3ea43f38acf165245cc11a90fd20164cac8b9823521fa33347888d2518ca356c21e8e2b196a32bc9928ee725ba474c4438fad1dde267c8c88ebca65745048a191bf23763a0477392dd17924cac8c88ebca657267c3248eef1f5a4cac77b84f7037246dc46c8ebd26520b1c6c98d971b3e3b048b58d571dda36f465282af23a14cae6588caf1852273c99582c701ae45ac7949312a6572f246328d5b087a32cc65788bb19e62dc468d9051174e14848f28f6d1c7a26ac8734ebd996632bc67688d91175474e6d090fd20163c7c6668f1118ca356c21e8efd1c5632c465a8cb3195e3bdc4e791d3133e3bcc189891b236e4ca45e28eed19da17e445d8ebd21213a066198e81185248be80d8b4d16a62d5c91753298c923494567879d200a479c71e90e70476346c7248cf31f6a4c9e6fb920aa64b1f9c77e8c35186632d47408c29237e350487a8b85170e406c5b891fb1dee474c4cf8ef32646348c11b904ca647003494c51fb96e22e1c5c287e7209a08dc12e8d559ad64c1a8e9c9cf262945ce7f18f218cc23c847db530f9f5a17cc77b532198ca3f8c6978c351a564c4480590fd046a19847db8f212506046c8a09317a37e3dac7734f219a5e30d46198ccd1d023c447b58d251dce1f9c56791bf1a8243d48a08b8520362f245b88fbf174e414298ccc6f18da31c46328ccd107e1c8406d8fe51fea3c4498c8f21263a4c5c7fa8e2b196a32bc1fc891b26414c5e69d93171bd631947fa93191e424c7464d8e2b196a32bc98f8eef2622221c965930f1bee346c37492e322e6002a987cc5f1852396468d867319e63c3c907920b144a11bc3c98eff262a4c3c2c7832523a647ec6aa5317a62e3fd47158cb5195e11a41899320a62f2f6468e5321a5964c44777899f22e705b498a4f21999a3c446328d5b1c5632d46578a79162a02845ec8d1d1e423bbc6fd899f22e646dc8058f3502da4c52790cccd1e22028468e8b15023629e46328d5b087a38ac7d68d631e6a46dc7908c9b1bd637dc68d86e925c64c840054f219cb2346c3398cf3241e3c8477f93169cb3326c6f589950dd23e7472c92e2a64305b498a531f993637ac28d91731eea37dc68d86e925c532466488eeea6333fd46328d2f186a45048df8ee71ed6198411a90fd201634ac98e8bd9186a34bc8a091bf1dce3dac330823521fa402c6668f1118ca356c21e8efd1c5632d465793191f5a3bbc4cf931b1dee0e9437391b71922347298eccc325194c6e0b69314a63333347888c351a5e45048df8ee71ed6198411a90fd201631946ad843d1dfa38ac2f98a1913063bdc8db8d1d02da4c5405287b7262e37dc68d89950dd210047e753179bd64c3c4ca8d1b0ce6100484053159e2e464c6588caf18524c4e7d79091068236fa7f2cc651ab610f477e8c5f1a5e2d8c61a8f7125062f647f2930d24e23d3c6328d5b087a3bf462f8e2b1fc62d8c61a8cb5195e3bbc9898ee924b643f458a80a12016496464891b6a62738ac6578cb51dde267c6328d2f186a34ac80590fd046a19847b58ee7237e450453c8f35232232cc6578ced02da22ea7f2d3110236496c8a08d2b237e402c77390fd1fca3daa988cd5b087a3f8c5b18d631f5a49ee93d8d2a992337ec8b9c4111e1604d48d28f470a3637cc6198deb261e0c944ca8d1b0ce6483c6489172a61f37ac84e8f9d1a1a19cc68d52838cde4c346619282a61b3f8c5b1900d1d3e402c93d530b996a32bc6ff90b2a61335ac983c5bf2231488e6d08e0f055e3aa411285bb210e35ec83b5173a2e635e49115305a4322cfc86853039b8e37cc62988eb06964864900924b167e467440f90d0a60325e46d08d6d20f149c66668cc324e14bfe5eb8ed6a5fb))) (q (ReplayFast.packedGroup 6 0x34bc61a9329199a3c447fa8c6521fa402c69590fd201631946ad843d1dfa31c47118e2b1a5e30d465a8caf055a284c0958ef7263a3db4557883f262a4b744cf86491dce3bbc8df8fad22820c4c48d8d1d1a8646da994c2350cc23edc7b5883f0e423b9c8df932922812f2e7f18bcb1ee2319469790fd201634ac615883f14264a0a5e5c2351f6e20fc5099282992331946ad843d196a32bc8058fad192246da994cccd1e223fd47118e2b196232d465782ad14264c749b692cb262a267c3db8eef1ac60c4c48d8d1d1a7637ac1c4840121223f3c8408357132a37dc89f537597b24dd4632936921ea317c8dd8b89186a46fc7738f6b0cc208d487e900b1a563dc46ad843d1dfa3c7c6378c711652385c98c8e2326522f2c5e28eed19da4d4c163916d1ea243f46328d5b087a31c47158caf196a31bc98c8e2326a6035c7a38eef1f5a30d487a91bf155e450c44391d29ea34c7483f8a010c1237b477b8f511ed94ca66668c6526d243d462f91bb171230d48df8ee71ed6198411a90fd201634ac7b88f111e2a4cf4567931926524c740e280d123ca479c2f585051b0a44bc7a94f5195c23d42994cccd18ca4da487a8c5f23762e2461a91bf1dce3dac330823521fa402c6958f711e22356c6378c7116524c647118e2b155e450c6d091d307f211a48db935323224ca29bace81261a49c47a78fe316c64dd487e900b18ca356c21e8efd18e23c7c7408bc9261a49c47a793191c4638ac5b18cb5195e49bc74093191ee24d746668f111a4a43f46328d5b087a3bf46378c7118be3a045e493692632388c7158d2f196a32bc557936f26ee33347888d25159e3c545e48da123ce40147248fa50052474c6d090fd201631946ad8bc91c4638ac1fc8fc1236e3ad49945377a28246ec1568ef7262a267c77793711f594d76509931ca4df4db4695923b246e3b9c5678f6b0cc249bc87e900b26da4c645578a13250549be9378da123ce38f40e2928326ba3bdc98a899f0c923bbc8739311123646dc210812b1ed94dd611a8ee90cc24dd498c8ccd1ee23c447b58d251dce4dbc5578a1326394dd69ba8ccd1e223dac6928ee726e635029bacf6b1dce30d48df8d4118ca34ac6388e812632388c7158d2f196a32bc1568a1302564dcc96592831f0a164c5579141262a267c3248eef1ac60c4c48d8fb51a76350e6a1842121cd4dce56787e717922dc485e8ba726ca477496490e39b064462743ccb119664db498e86ab1d0e438c4d58d1aa6bb4c3493890fd201634ac91b81712476388c71584ff110e11a4792931124b23bb464f8ced1bf64d729b8c7e716e242f49b292c925314dbe56787e7179234bc61a91bf1a8245047df8ba716e242f29b6cff519fe34aa9b5cbc9266d4da661a8f1f1f514d9e87e8d2b20154d965b58c3318522e1411b8d22a6c71aac870504ba0962ed48265361a61a49c46668d25246e3c447b58f710cc208d467cd0fd201634ac67c8cfd1f114d7e78a8bfb1c9236546d78d1d11124d766f7821b25b54d6e25893599b6e44ba7d7cc5326a53c865f9912ea63735ac12e532ba3ce2f147b58f08a67f3c5c200934ca68f33f467c8f1526974c8472653579ed23ed4990cbfb1c914cb67248e44a6334c349388c6518be31c46379319265a12ac1a593551dce4b749908ee71e3e31946ad843d199a3fd47888f6b0cc208d487e900b1a564c745ec9357178a3bb49a580d71cd14c867b88bd925063d3c9908d5b087a3bf47158b63186a32c465a8caf21fa402c695925b023629e405093111dee496477784c508024d1c4cf5321846a19847b5532da63231946ad843d18de31c47158fe31a5e33349968aaf264230d478f8fa918be319466691bf1dce4b748dd8b891ed64cbc3308acf14a208d487e900b1a563dc498e8f11266a4cdc5db8bc51dda33b46f6933323d236146d192e717b24ce2990d0f51d024c84986927117924cfc5b8933aa67f2f649418f4f16e24cfc6a093431e4e1f9c82c53219f6e4b7461582351dce43f46a0900b1a563dc47888d250fce4d049a2532da632317c996931918de31c46328fe3186a4c849958f7117b234ac80590fd046a19847db93131d024c5c87a5321a63231946ad843d18e2317c7158fe3196a32bc83f812f0c1a399477793211ee24c7498d811b14f23bcc11a8f20a63730d46328d5b087a3bf47158d2f228246fc7738f6b0cc208d487e931b261d4d1e78b9090a69743f477e8e2b196a32bc7948f471dde3eb42f989831dee4d2c68e535798ca3fd47b58661046a43f48058d2b263a4cd499e8acf186a3c7c7d48c5f1a5e479c6d09141266e46ea9aace2b1fc634bc7bf8c35199a48ec8df8d4122824d5491d8d5b087a3bf47158fe3199a046c53c80a126ae4d3c9658ef71ee208d47888fb71a4a368499a8acf14a24ccc8f45357a61a49c47f18f7f196a32bc9ab8f7f1db23f8c6668f110f3a34945679347199a3c4469281711ab610f477e8f7f196232d465790fd1dee402c7d68d2b1dde267c78b8faf0a561d2c8488e331e4a3c2499b92dc9f5f152c7d75347846a19847db8da11f7e40148f39337044a38f42fa93112596327475492570a9633b46f29346a6af3dc45ec8d2b26224b2c7a7900b1dde43f44cf82351e2e19847db8f6b1b424d249a68e331e4a17e47845355a5064c747888d2b1a4a402c0b890fd046a) (q (ReplayFast.packedGroup 6 0x48ec6328d2aa6a33f8c6978fb7185608d487e900b18ca34aa9bad36d26ea3daa9aed369186a43d48df8c6518be3b9c8dd8c9197124d3a9b7cda520f14d0616e90e89cb7476472d92f8a2e7317c8b9931d2682284c6368c7126de4cfc9b48b29186a3a0487a91bf23763b9c96e872122863dc461a8e8121ea46fc7738f6b0cc208d467f8d5b087a3bf42438ef71ee22f6461a8e8121ea46fc7738f6b0cc208d487e900b170e2e146668f111a4a09a467f8d5b26d22ca46198c292002076c4a68d39236e35ac5b99079223236a40068d1d0ebe32429a0cc6f18da31c48b9931d26de3dc499f9369165230d49a090f5237e46ec7738f6b25ba19843908235228643f47438f711dce3dac330823521fa33fc6ad843d1dfa33347888d2526ba3bdc7618b87170a33347b88f111a4a29441348bd926d22ca46198c2920022e940ed894d20ea34e429a8d6b19224d429a0ce8118de31c49b78f7119fe356c21e8efd199a3c4469287e71e3e4cfc9b48d2f16e24d047738f6b25ba1984390823516f23dc47738f6b0cc208d487e8e871d012de68dd914116f23bdc82c8bc1178e3bb46f38ced0bf205b49a98f99106e346c77a8fb8a68333347888d2504d21f9c99f8d2f186a46fc6a0932518de31c47f187211f6e08d46668f111a4a1f9c67f8d5b087a4d049a253799b4e478a9bbcd8f20ed4d469a890789d87402c6668f711e2234945288bd91e2a33fc6ad8ec2a6bb2e1c5c2826926d22ca46198c29267234e4937cd6b26bf2dcc983533983b640029a8cda91a392de65b882690fce30cc614904b20022dac5bc8b651aaa348a761cec30dae139472491b71f4a1d7c3918d1d16324172761cccd1ee23c446928a5119fe356c21e8bd91e2a41d483d87230a6a3e947d68e490c6a287468e5325a2824c568258ba120013ee60cb8e429d0f33347888d250fce33fc6ad843d196232cc8258e030a423db4994c39d0d564ca49a95173a6de45cc99f8fe31a5e30d46388aaf107e3edc96e82351dce46fc87a91411d0243f47118f7119fe356c21e8efd199a3c446928bd9196a32bc1568e871dee34746d48fb91f5a10c47779315133d45ce9b78f7119fe356c21e8efd199a3c44692826917b24cfc6978c3518e22abc41f917325ba08d477390fd237e350480590f522823a048fd93251d863bda7a8c21b25f14cc60ed825c9f7309a46b68fb89ebb4b747734ec3886215e429b8fad236e34746b6894d1b5241da9b7cc5f26de4c7499a8ccd1ee23c446928a5119fe356c21e8bd91e2a4cfc9b48c3518e231bc5e58e2314263a0487a91bf23763b9c7b586610c1223cc11a92b920e243f49a98e491c5e3db438e82dd1d852f2e98e9335199a3dc47888d2514a22f6478a936920ba41ec9a68e8121ea46ec36b93019c921c8c7d2534da66a33347b88f111a4a2b3c5ec8f15179247946108e49253a3e929b7cf7119fe356c21e8efd199a3c44692933f26d22ca46388c6f155e4dbc7738f6b0cc208d487e934d1c464c047b88ccd1e2234945678bd91e2a2f247d78e871a394c0674090f5228646ec980850717963bdc1138f6d26a61aac761871ca60343f47b88e23199a3c44692826919fe356c21e8cb5195e4c047d68f5d26a54d367b88ee71ed6198411a90fd269a402c6668f111a4a09a43f38cff1ab610f49b48b29266243d48a191bb26023eb414a91b7129a40029a6cee71ed6198411a90fd199a3dc47888d2504d21f9c67f8d5b087a4da45948cb5195e4cc487a914323764c047d68eef133e464475e4ec39cde400a743ce2321fa402c7188cff1ab610f477e8cb1195e0ab40958ef71eda100429b909101ca232c77a8e6f1d0d2f2e8058ccd1ee23c446928acf04d233fc6ad843d17b23c549b48b290a6e15e42188d1d236e3eb46d18faf17923a0487a9143237625346b690769f5f368c80291e71c9200a47d253319d022f245b89058a6df30d48df936f26614d3e6958f6b26eb402c3309319a1fa08d2998d0f51d014cfe5ec8c651fc634bc99f8f7126624cfc7b8930d24e23d3c6378c7118be319498c8e2326ea12ac1a5928314024d3c6ad843d1dfa38ac5b18c35196a32bc92d811b1f5e4c429a7cd2b2596402c87e82350cc24d3c7b58ee6a6634cc45e580db1f6e30ac761534f838a38ac6978c35196a32bc8df934f22822b3c08d80a10b264c447da8eef133e3c5c200934c9f5f3ebc7aecf5d1ddd4cfe6328d5b087a3bf463893191c563f8c6978c35199a32d46578ff51e224cfc6668f111fea31bc6388c652632388c7158d2f186a32d4657937509560d2c7a882350cc23dac77391bf228232749a882110bd636846668f111a4a2b3c7118e2b1efe0714050932b1a3a37bc676933926be44ba9a8d31d26da4d44965935301ae3ca47a3934d1dde10048e98d62a67f4cc45e584ab0696036c7db92dd046a3b9c87e91bf20164504695931d1402046c0508ef71f5a3474777933f133d474e1898d1c9ea33fd46ad843d21fa402c695931d1c4632c465986091eda350e9a986ab017a4ca638e8e6f21c14d3e70b8e2b1a5e30d48df91411b42046c050934f23cd4cc661a90f5237e3b9c7158ccd18ca317c6388c6d26623c7c96e8fa9107e1c848dd914317123dac330823521fa402c6958f7117b24c74788811b162a02846488d1c97974c649ba8e8117962f646388c651fc6) (ReplayFast.packedGroup 6 0x392450e8e4d19d6327c5288cff1ab610f49859369165243d475d91bb11e6182495c8f6d01421aac8a190ef1f2e3ff275dd22317b233347b88f111e2a34949cf8fa51c9228745288cff1ab610f49859369165232d465790f523761b5c980905b0142260c71691431f5a3ff475d8eeea73f1c8c5f98b19273d4e8665a8caf1b8a37ec857539ba7363c529cfcdaf225d4e767739172a7370c54149934aa72b4e5478a5399a1463c3c4e55397939633ac6fb8f0ea72b27e453d934aa727357c6a34ec986ee3b229c8ce6321454e3e6e2810d1ce54e3642a8cab118e4e2e1bb8fbaa6c732ac9b180bd035a39ac86a5223a4464c729c0d3811e294e262008e431df642429c3cf7521624e166e9902aa707326c815538188d615d49a5531f96e20ab482c53299e2e425a97dcfa5096244ba98dcc5510ee3af46a1d191240139c623585751a35488e911930993f229ec68d537f9bce40aa911d30b16f321dc62a8ced1d7a0b1c41b90b11dea376c7e08f0f1a353d867ba902aa5cb34bc61a91bf2282370462a887725ca0b1c9a9533f8146065c1c49356a6df2e1c5c2936f200235ac9985325970e2e14134933924de09729a3d347269d45ce8df9140a6174c2c8b98c6f18e23194992933f0c12388c7b0927b8e5a10f47f18b631f0a3db493d4f619cd23d849b1533fa64a4c2c632933f16f23b9c99e8a5126f634ac80590fd046a19847b54b79a61a49c45ec8f4f264a4c2c8b980db26a20d2c99f923b1a822de480590fd046a19849bb92231e4d4dde6978c35237e45046d08d4124764c9c5d291e723d241ec5db85051746049437988931f06469c39193771d4d4c9e0b291770de641ec82e86d70e463e0a911d1730696036c9a88c9d18de31c499f873919da39a4163883723223b0477a92231c7a0ea427e85f521de495c16e93271a354c96985917301b64d441a584ab18de31c499f8ccd25063fd4788936d1a4a402c87e82350cc23dac7738d41193a1ce46768e69058e20dc8c88ec11dea488c5ec8f151c7a43bc16e8d1b1c924c9490552239efe3dac6978c351dce46fc8a08acf1b421cf41348ed92656479c8f49223176a08949bf8d2f186a46fc6a09141170a2e1c80081db261209729bfcea9259637842fc91cca64b06f46fb8d1ca6c732c465980bd26c54c2e8b984ab263a036c6378c5f2616388c9928f7119fe356c21e8efd199a3c446928a51159e2f6478f933f26d234bc30488f3090e4dfc7b592dd0cc24cd411a907121fa3bdc7b68ba51d6646ec8a08da123ce2f14776874b1ce14dfe7b88ccd261645cc255931d11e6182406d8e23264a33fc6ad843d1e2234945288acf267e3f8c6978c351dce46fc6a0914126fe31bc6389173196232cc6a1537f9eda43f411a8fb7266a36849bf4eb391e633347888d2514a241c45678f1525722eac72491e90bd63e946c292e6974b34bc61a91bf1a8245045d58da123d14dfe8388bab23d139c66558cb1196602f4355903f1ce24382985d17301b633347b88f111a4a294467f8d5b087a2f648b9933f18e231b463784ab263a4c2c7b592dd0cc24cd411a905d21fa1c8c29a8e691c9a3eb49bf80d6a61745cc255931d18da31c49928ccd1ee23c446928a5104d22f6478a933f1fc634bc61a8ee7237e35048a09301266a3edc11a90fd261641d45d29000a61738f47b88cff1ab610f45ec8ccd1e221c8c29a8e4d1f5a37fc985813519d63c3a992c34b22e54c0683d905d0dae4c02989cced259d45ce62f9172a6fb14d47bb5173a2e64d74740937d262645cc9ae8e8126fa284c5b8932526ea4a0c986927117b23d3c9b082690fce2f2499f93691a5e31945578c9123763acc8a08661046a43f48058d2b17162e3485e92b720022d9498d532597922dc49ae933f1a5e30d46668ee7237e35049928ee726e63502992cd251e224a0c5579141264a36845d38ba123ba4bec8005325a17a3e840348ba3234e4002989d35114262dc499f8d2f186a333441f872125063c449b68d25201609a487e82350cc23dac77391bf1a8245045c28b872002076c12e8d6b166a4462648cc6519214df69be90fd046a19847b5930d24e245cc9ae8e8126264df487e8bd91e9e31945b18fe31dd234ac9928b71267e34bc61a8ee7237e35046388c6d18de1c845c28b8722824c542c993290eda2c0c034917d234e02dc8008ba503b6253483a907b04ba34ec39185351ad645247228f83262216fc50e930b25963ed433b931ea65332c4659904b1c0614849948f84a6ff3d1c985537da2e64d747409313264a4cfc986927120162de45ec8ee71e9e4d84528937b18ca34aa9bdcbd1179e41d2992d32526da20fc9415325a01643f411a8661264a20fc94153158fce09a498a5325a67e34bc61a8ccd1e2234943f382691ed63b9c8df8d410e424c92989d17326ba3a045b8933f261a49c47f18b6326a22f24989937b261a49c45ec8f4f16f23b9c9b08a5124ca3194695537ba01643f47748bd91e9e4dec77393610fce4162989d17326ba3a045b8917326ba3a045e4930d24e24c4c7738bd91e9e4d843f39058a62745cc9ae8e81247631946388c6f1a56402c87e82350cc24c4c99d8e80a6272f649418aaf26254dee98692711e9e35049bd8f2726854dee5c38bc91b562dc43f38a5120a22ea49b2934320ea35d41d485f514e244b4915912296f3))))) (q (q (q (ReplayFast.packedGroup 6 0x46fc87a8e8114264dac11a90fd17b23dc462f8d2f1ca63c747598e3d199a3c446928a511e2a4c0462a8cff1ab610f49858e87213a4ed682d8e2d0a6a4ed49a9509da01638ac67f8d5b087a33347888f151a4a38bc19683030dae46dc7b68e49213a3e949cf8d1c9d673dc4666922319da3c446928bd9261631547598ca927723f1c8158dd31baa37ac68e939f1c9a11849d853b99d66317c7b88ccd24464ee44798a131c4638c47888d2514a22f6478a8cff26164da461a8e8121ea46fc8dd8ee71ed64f3c3308d1d046a4e7c9e290fd1f4a3aec7248e2b25713ace62a8f7124464ee43048a131c4633fc6ad843d26163acc87a8e8126324c2c9dc8e23244618247b88ccd18aa284c75990f51d024ecc655848711e633fc6ad843d17b23c4478a8d2526c63db479a907124464cd47b88ccd277223cc7118f111a4a294456793891c561c9c5d250719a3a4e7c7648f52a6333b9c7b593630cc23db498c4ba5974a41c29d9cf7119fe356c21e8fe31f6e08d49d990fc9d67315462f8f71199a488c9dc8ced090e388c67f8d5b087a3bf45ec8f111a4a4da461a91bf23763b9c7b592dd0cc24cd475982351c5643f477b93891a3a4e7c4c18e4d1fce3eb29dccf7117b24ee47738f6b0cc208d487e93c32792329c9118cff1ab610f46668f1126161ce49db93ab19da37ac8158f990f56346c23093c0a7574eac68e53b9a7864f246538c5f199a3dc47888bd9261634bc7298c351e3a4ee49e193c9194e488c6668f711e2234945288cff1ab610f45ec8f1526164f1465a9300a77334746f5902b1f8f002c8c88ca718a63f1a9e4d223199a3dc47888d2514a22b3c67f8d5b087a2f6478a930b279234749cf93c51f4a39249dc8ee71ed64b743308da3046a47a487e8c21276e416a9e4cc5f18a6488c6668f711e2234945288cff1ab610f4985936927723b9c7b592dd193a198499a823521fa1ce49b193b71eda416c82e830323764f229dccc5f186a34bc7298f1d237e314c9118ccd1ee23c446928a51159e3dfc76c8fe30e724ee411a86611f6e3dac99a9333266e47a45e28d971b423c247549141055e3f2a9e1d3c3193e33b49118e31199a3dc47888d2517b233fc9858c55279e34749cf93ab277639329e7cc55193e33b46f5902b001646449e78c9f1bd640ac59d8eff2312395c0059199232e465475a8f750f56315462f8ced19923334614816d073a19b462592192782376c6e58dc51b82444416e858514ee43a410d91db025a3e7488b90c10e0a43629e7cf99274a4d4a9e1ce8719da488c6668f711e2234945288cff1ab610f45ec8f1518aa4dac11a90fd27864dac11a90fd18aa317c74392231c623dc467f8d5b087a3bf498593cf1dce4b745e58e2b27124e8498753cfa6d608d487e8c5f1d0e488c6978e53186a3c749e793891c563b0a9e7cc35237e43d47408c5f1a5e394c78e936b046a43f462a8f7119fe356c21e8efd199a3c4469287e71dee4f3c534904b1f5a4f449b253c39a3a4e7c7268fe71f5a260c29a93c2a7a3290c94c4e87a44638c47b88cff1ab610f477e8bd9199a3c440b6866d031a317c9b593cf046a347487e8ef70dce3a1c5e58f5ca79f3dc467f8d5b087a3bf49b5823521fa3bdc62f92231c623dc467f8d5b087a4c2c7438ee725ba2f2c71585f327994dae62f9223199a3dc47888d251a5e394c7f18c350cc23edc7b58ee7237e3c7487a936b1d014f369d08fac9d0f34bc7298c35237e3c7487a8e871d014e266588caf193e33b49c4539d8db6483a65acc511a5e30d471580a10dce260c65a8fad21fa3cd411a854b0cc23eec7b5837727394f2e7b68f34a79343f46288efd1c564e847d685f3275a152c77b53c79aba498265acc55196a32bc53493870a363bba801cd2f14f217cc8019140a78b2c6450e8f52a787306482e8e4916323e927f3cdff1fce1b6c8c8920aa78333ac9dfcdf724393b269118a1d18a2317c6668f711e223494528930b1a5e394c61a8c2921fa3cd411a86611ed63b9c8df8f1d257238ac0508ec8a77738b49dd9387241a1eac9decdd520554eae9118bd9199a3dc47888f151a4a4e7c7d28e49143a317c5288cff1ab610f498593691a5e306482d80a113061b5c6a091bb1dce45047b58dc11ffa19843d582351cca43f49d58fac9f8f1ce47348fc727494eee7168723243239346ed8ceb2439400e8178faca64b38b429a92191b8a3eb29dcd30b1ee233fc6ad843d244643f49db8ccd1e2234945288bd91e2a4ee439c90fd2016314465592231ee233fc6ad843d1dfa33347888d2514a22f6478a930b264a4e847d693ad20ea38bc2728303236e3db484e9002a77334749cf8fa51c92287436b905aa76f314471685351cd24ed67d682c71b8a42c2801cc191c9142764ca909d109e02946969002a743371453493af27414ece9b18f6ca7633c3c90253afa162146a992d0fd2016488c7b88cff1ab610f477e8ccd1e2234945288d2f1c563b0c83a8ef709ca4c948db805d22814eb66288d2f186a30a42f9811b1dee3b267649140a757488c7b88cff1ab610f477e8ccd1e2234945288bd91e2a32d4657902f1a3a4e7c7d28e4d1c9237fc8578e2b137630642438ef6a75339b490253a798aa33b46588cb3195e0e7487088bb109e4e962308d1aa74746ec87a4ebba4462f646668f711e223c54692939f1f4a) (ReplayFast.packedGroup 6 0x324483893351e112e960b68fe2a7134cec6f38eed178e41629a9cced267632a462a930b20563e640058d1b232211849a953718f5635cc90c53799efe38cc2fc84011e124de47da4d2d8dce287483d4b8b98ca2e2a9e7cc5f199a4f3c9418f111a4a34b499d922326e14f3e99d8e71279d4e9e2ba913e9a5b317c759935d1d024cec6978e531efe30d46668d2d26762bcc9e74d2da5063c449ba8d251dce1f9c8df8f1d20e23c249118ccd1e22349467f9334a7673e5c72151fba4320d5a9b8ceb31a5e394c61a93711d664d748fd8e80a6e33c747739375279e4a0a8fdce231d663194156812b1fc649ec62a8eb319223194676933b19524c2c8fd86ab178e43bc9b88349262229a49c351fba67632a49858f7f23f63c249d98348a3f733b47bf8f091f8617e47dc8d1aa66b4cec6f387e71d664c2c6548ced1d7640ac0058eb51c864cd499d8ca90fce3acc9858d2f23f645048258ffd1c061484005927b232234b49d353358bf23f8a838cbc726894ece6f38f609d773acc1ce8ebaa6334ea47fe4ebba4f6148482553cfa67632a49858ebd98aa21dc9c382c71d793d2e5c38b85148635b44439149267209726c0cd811afe448a9accd2526b239326a0c3491c853f4e4758fd2a5f7489c8bd4f51993e3b646c98da31b2e367c7da8ea91ea23c227d7cbf322614e2e71e84fd1c86086c92b53319e0240868108e42a75b36848ee532f98d64cba9dcca7b13f23e227a9cd8b22f54cbe91d934ea60329ec4fc932ca74732c465793a2a68f392c9a353439cbe47425c5cb8b269d4d8e27d91f0a13b33347888b7925054cee99d909d1d664d745098e8118a23194304927b1c464c2c9b1509d97b24cec84e8e3d18be3194759935126164c349388d2f1ca630d47a7934326024cbc9808eb326a2427499d934318a238c471e8c5f18ca4c2c6668a511ea62f049dc8f11275a1ce49d8933120ba4c4471585f327153d4e5288acf1d664d4484e933b26864c349388f4f1c7a479c8f28d851b464c049d6905b18424b9c92b532f8b2648dc9978fb51dce368c9d693b11e3a4c444c18db320ba4c9c37991e723d22edc2828ea7180d4e2e9c58fe2a7732b3c7598d2f1ca630d47258f151a3a4d1c9cf8da31dce39348f48f1d19ea4ee2973cbf325cd4c06980909ca6e7333478893011a394d0e9a1933ba13a3acc9a88e3d18be3194759930b1a5e394c61a8ccd17b24cec9b99309042217ac9418f1126ea349478a8ee726024ec45678f1d1a3a4c446d18db323d244bc2828f52a6e72f6466693731e224c24941533b97b238f4759935d18be31949858d2f1ca630d4666933b1d024c249418f1126ea349478a8ee726024ec45678f1d1a3a4c447d78da31b662edc8f4850525f6392299dcb7126124cec941509d97b24272925c8eb24954d564438a4320654e8e4639096a13b3194759930b199a42747888c5527464a0c9a1873926aa18249b1927aa6ab4c34938909d27463334788928326863d3c759935126aa1ce462a8c5f18ca3acc985930d24e234bc7298c351b82350c716846114d24c446a08593246e4cbc7938e451dce2fcc6db8ea71e3a1bcc82d83031e954d569989237265e3c9c9aa537799223c729aacee726aa4dda998cc651d664c2c9d8931125064eb462f935126d234bc13493311dce32448dd91411b4235b408d9078a76337145348d42a663294439c8c5518be3194759930b1a5e394c61a8f1d26aa4cc483a53ad98ca3acc9858e2d0a6a350c6e29310a6ab34bc61a91bf228231546328eb326aa046c53493109a833194759930b1b82350c53493110e7232ac62f872d087a3bf49b48a511a8229446328eb3261637046a18a692622118468d8e2d0e7232ac6768c5526c60b7493d90ef06060d2483a8e6b0be63c041bb8fe29a8335048dd8ee71ed6198411a90fd201634ac9328e2b2759350e62a8d431cd14d0e759935d26a23a045098b71261a49c47a78c5f1a5e394c61a934317921f9c82c5343a46e4cbc7938ee726863c729d1d30b16f13f8e396843d1dfa3f8c5b18ef71dd24b2a998c3031e974d8c93d527997e649e284eceb326a242749b9cc5f186a34bc7298e4b1d664d1c7738f1d1a4a4d749b98e80a4ab3c541d485f524a942766288d251c963acc9a3930b19561ce4676909d18a2317c61a8d2f1ca63b9c78e8b87170a46fc0b8826918ca3acc98583490c5239ac73b8f011cd229a49888bcb228236846b68f4b2662436a84ed0ef05ba346c2308e69058e20dc8588ddb1e1d4d365e28d9f20092f2e7bf88eb1e122f146cf8be4a76b21dc62a8e72a4473c540cb80a326954dae1528fe89d6733347b88f1117b23acc9b59223261a49c47a78d25032e3b2499f4e879e2a1ba4339934a9d934e7c72653cd9c56315437385f3279a34729e4c1970146346a9b5d36b18a23acc9118f7119fe356c21e8bd9199a3c4478a8d2526164f2471188f3090e18249808cab1a3a4e7c7d28e491d924d8c7b653c9a7924dae62f8eb31c7a488c6668f711e2234945678bd91e2a4da49b58ee725ba3a1c5098e8121ea46ec9808d1d273e368c7d293b923d13a1e9b58ee71ee24b7462a8f6b0cc208d487e8eb31c7a488c6668f111a4a294467f8d5b087a4c2c74393b51ee2317c9118e3117962f649b4934d213a4e8c74053b98a0a3922980c8051112346a9b5d223186a)) (q (ReplayFast.packedGroup 6 0x320461382a51bbe4dac59d91851cae47fe6a98ec7019647fa962c4312589503e1428de7205950366d28fc4a817372c9d55409a15a258485954079b3616ec86d540598aa37145349218a80725e42dd92fd9b424bf48ee5401a12a22a469d53ff82e2478a9fec2cd27fa43425bfcb7f27d23a449248ed9237a394a9fecfd91bd2002c7f453fb9c8a00a47da53f9970a4f629fbc54b1a8d4fd667886cb20714fce2fd8c4521294fc68a18d311e9a4fbe943924925124502943d2871a7d4fb680e8c45212d4fae61c90a6a7d32dfc11a86611ed63b9c7c38f4d27414f9e63f8ccf190637a46568dc118aa1c849f08fb127ca4444858804f22e14f9662a846119e64f8e64b9204a7c3315463f8c83195a002c3d5919d009e48625afc13905522d7a9ddcd7127754f7e64d8de9054a1d1c7f493dd9f2a3c329edc72118aa370464d8de9195a371c34293d10f7239e47a191db24322cec2308fb1221d4d4e11a866121f643d49448f4d1a9a3e1c7d49352a43735e490d538999da4e22739cc55155e21dc4e78e72a2c704e41549162a7b33a4476c91bca7af44e431453d59ca64a1e9438d58a7a732649b2c9e90d0a34f29e8c9e91a793b0e7a18aaf1b82315443b9200a7433a64720530f9d22394286cc3cf2231476e6738ce12271348e5828d22a32f370c1269092a7770f3c8a44fcb99da0e747215337a02601a2999c1bd1ead32d693f8ccf1a4a3c445ec92851e4e3d3a9d5c3a11d8d4ede0b8911923c638647199098a63735c498d50a9a1520d1485553719a4a0bbc7978f771b6634725b5c33322c54c965fa8bf922514a066678f111e2a347494081bd1c914b9666792851e2234940b8861b23c54c6e1e7914902d62f9275ecced1c853f4e6f68fd29ebb47743df91de9d031fe464e8ded20594da689c87aa9abf4a8474e501f84861fe480f8d5f21a13fde9508ff6a6bb3a64923526ba4a62e24935527b88c24862619ceb3186649ec773935d186649ec7738f711d664da47408ee71ee23acc4bc811325ba3d7498e4e81a37643d474089ed0cd64c747ae92dca6bb4d749ba8e8113da19ac94193511ce23af27aecccd17b23c449c08ebc98673acc9b48d2f1ca630d4619935d1d023d74619931a9ebb3d747598d2f186a13b443e935125064db480590fd046a19847b58ee7237e45046e08de925c93d768dd8f1d22823b9c9ba92830ad64d446f48dc118aa3acc7068ca9279240ac00587ab1d6a486433684611f86346a94cc00d25314b9662a8eb309da4d447068ca9279240ac00587ab1d6a486433684611f86346a98dd3691a5e4c6c46c92e519223b9a98dd1bb22823acc706931a98673acc9b48d2f1ca630d46668f7117b23c446198f5d264a30ca7aed31d0ad621f48dd8f1d22823b9c96e8dc118aa3acc706922319523ff400587ab1d6a486433684611f86346a739ce31118e370473953259d6638349b48d2f264a2f646668f711e224e5475e5325a64a236475984ed1eba4b92992d1bb22824c6e6e0931a9d7b32a47598e0d1d7930ce7599369165230d474090f5228646fc8dd8ee7170a2e1c5cf8b9b1b8230cc6e08eb31c1a4c6a619d31d06124b746f48f7117b230d474090f5237e3b9c7b58661046a43f462a8cff1ab610f477e8ccd1e22349417788591d6638349b48b29186630a49118ced195240ac00587ab1d6a4864992866d08c229a472190ef1a3639347d68e35109e2fcc9cf8db71eda4d6468e860920be41044958401109a3ddc77b8d7113ba34e293dceb31a5e394c61a91bf1e3a43d42f38e80a787390c7199064974b1aac7b65353a37632447734ebb948617cc832536f91563c8e5f892149d672f647594c7998f2429a838cc53194e069c37c90d5040a39b477a8fe11f8641c27f3cccd1e22393467692231fcd3d2e99f8e429fcb37a46098f951f1d2d8e47591cea6171bcc82e533b9de23e3a9a7cc65171a4d3a759ceb326763f1c9858eb29b7f1c8c6d78b19229545ae3859016a6f33eb487e4cb3996632bc2308cf311754e966ab936b9bbe4daa6a1d3a51a854c366d291e0a6c7428c9b190e4a79f369c41291e2a6174cec9e48ca72616475c81585851ba6346c2308d429d673acc9e7930d26ba284c74051a9814241e2986cc5f26194cd6654902b1f6241c60cb8f88a61b3acc9ae93cf261a49c47a78d2f1ca630d466690711d664d74740933b27924cd2838c5931a4a4d847888ee71e3a3a0499d8eb326163dfc6588caf185232a467693c920e21f5c8ba91a91fc605b49d98f09178e4de4721834913663dd48b58f291ffa36fc8035145a4321ee29d9cca91bce17e49d9902aa35345f405b80692352469c58191450eda45545c38c5518ca30d477391bf16e238c47598b631fca01a48d38b0318ca3acc6978dc51b824c447a591409fcb3f94716846114d239149888bf3148617cc2b7906320ea052c7914fe5986a3b9c8df933b261634bc7bf92190f5640ac7fe8de722823f949b78f08a0e34cec9e48c651efe41c475d8f091bce4d4a9c4c16d0bf2390a99ad33516e21f9c78f8eb327122e9478f87e726764f0c99d8ca918aa3194759866d073a49ec7598ee717163c7c3f38b7126764c2c82c904b178e2dac4d38eed04ba379c2df902b26e244629e1d3531bce3bb45e3931e974b2e949a9533598ca1f9c7598d2f1ca63dfc61a91bf1e3a) (q (ReplayFast.packedGroup 6 0x4c0e62f8ff519fe34ac80590fd046a19847b58ee71f0e3d347488c2f1a6a3b646ac8e531abe40c45b98fff1c8e2b3c3f38e4126062f0464e8c9b19323fdc7f8930f09da367ca3b53039fea33fc695900b21fa08d43308f6b1dce3e1c7a68e911db2356462a8bf51b8237cc7208c2f1a6a394c6af903116e635d46a28fff1c8e1f9c9818c551b823fd467f8d2b201643f46178d351abe35148188e4728f22dcc72381710fce51bc88c8d831f8951e67fb87f9112e0d2c9828a692532358a981d30f1b8e1a149ed8e9b1fe21ee473c8dab23b644fc6798461220e4c0c5d78ff71792448c2f58ea0a8ef42f45d391dca8d738ac3938f771b664d5a949cbfd252551b61a587f91b82480490c8fd90342435c950cc3f1e1950ee534943aa7af33b49eb93889eb31d1c7864e479c8e2ff47ac4bf59fea33fc695900b21fa08d43308d35185e2fd467d8f6b1dce3e1c7a68e911db235647298d3f1abe40c47888d2524de4b2c62f92a0a8e7310c53b5471978a3f0c7f852a184d2402c87e8c2f1a6a35647298d5f206235ac6a28f4d1ffe4a847208c5528e24c3c64c86850ace51cc7fb88970a9640fc9a18b3f0022364c6f38de11e523fc47658ee312f216ec715907697eb3fd467f8d2b201643f411a86611ed63b9c7c38f4d1d223b646ac8d3f17ea317c7fa8cff1a56402c87e8c2f1a6a08d43308f6b1dce3e1c7a68e911db235647298d5f1a8a40c47ff8e4118aa51b493792cb28e24c3c64c86850ace51cc7fb88970a9640fc0088e790bf23ac25facff519fe34ac80590fd185e34d411a86611ed63b9c7c38f4d1d223b646ac8e531abe40c4216946919ce338c6708f4f17ea2fe45fe8e4724de4b2c62f946aa8eb2cfc73287b122be3b868598ee1215951ce2b3926f04d21f9c6b58b730bce4464a038e19166a3b2c98a904d1bc238ac29091d11f0a4afc760858f096e425aa38c2690fce315480590fd185e34d46af90311ad62dcc6a28f4d1ffe369494c91191f92358c7158a691b8a51bc7fb8c9d112e199c2a5903f260a004406d8f291fe22f149db546f978e4b22a36cf891812391a8d0cee507ad51ae80590fd185e34d46ac8e531abe35147a68e411be63154a358c5502e21f9c80590fd185e34d46af90311ad62dcc6ba8d451e9a3ffc6d29129253244645d98dab1ac64b248f08ff114d237147fb8e0f1936036c90288972342119aa35d30f1b8e3264342856722721ee42b988cf1ebe47444018de123a951a63ce8f10a8cf379c75154659bae4862a2dd45b21dd518e89c94618c52390a980cc0317fe4c02a2fcdf31b8231549f153b59b824ed2a2ecae1118e5102a2dcf9723b151668c080b6a8af33b425c8e92a8ab3c7c7d454539b0e45228ffd15b1f2247faa28cc7f190637d4a27ccf3227142866f98c7f190633cc9f2919d1bb6482a9c5cc0317fe29e49328e2319da4f5c9c552ef910e4bba9c7c5e31be63714a02938f240e4f943ee91671a1a4282a26c8871ac148c66188c5f24614e9e7028d51199e383433589ed1f6e4a446f392af2326002c8158fb1274d464e6408f432836464a7aacc051eaa3b32744cd711d11512e48290a4a8933c24a23cded19321a148e88f43120a4982a22c3ff2231510e715900b087a0e942f991b71f5a2b6c6e190a4a7774eec0b58be4a883315443b943aa87f1a148e8543d8e4249827cac56118263e5480e543b9b824f1c90152698e5a10f477e925318ca34aa74ecf030cc1357e6af8b571d39494e5c49253246a3b9c7b586611e0634c493490f4a3732f5c76f4f558b26300c5ff8f5519ea46e2a07cc9d281d50e66328d2b171250de7b594359dce3092a16cc5306ca50b43d890d4a867318c6308d5f1a893d7e342941a9dc7159c7718f5f24bd4ea66b58fe927521eac7449431a80a3eb2798c91320b241d48be80b69d130f3c6b090bfa30601fa84fd0fd201610f477e8ef7213e10f477e8ef721fa402c71590bf236e3a2410c87ab23ae11ac2ba8f30a13f42dc59c91b70af242fe1198623217d30966128e52a17f319c45f942d217e111452c88092142427c2f18e24a85f315443b883f084248643ee8f66a75715d4906531b9b4a3184a0292311f5a2dbc98d4f7d88fe326c7f48b3b1cae002c8cc83cb0f56491c76c90fd201640348808d4b285a46dc74490b71c122ce47548f7d275633cc2ba84e71b9a4872a16c2330c464592744ce2b1cca44d487e900b087a46dc795891b1f5a178c7794f7d88fe105c1d091651efa14a489f4dcb98aa326c7f48b3b1cae1eac9238ed9180a32b480690ff2202352c43b89cf2432375c6e591db236a3b347448e2b0af242dc8db8e0916724eac75453a998aa402c8068a79110e352c7d68877107e3e9c6e293a89d1331546018bff10ee20fc744939108d63ccaa15d35d18ca34aaa14cdf519e646729a1cc530a961d2c9a1903ea84f366c1e490daa32732046138f43232636f4921541b9bce506a91fc469247d2dae5888b6aa207398484b4e479a4a164c2168f111c8e440c67b8cfb18023ccaa12cb1d1d46508e76091c09eb3164c7ac542199da44e2a09cc9d2825506ea0d9242a83f45c41a48fc0a83b4744a0dc341239950666769138a823152ca08541798aa37cc63f8ccf1906371453493e121624f947d89110a82b4e443ad8fb4a827036c8c254119bce1d2c7de5185990a) (ReplayFast.packedGroup 6 0x4f447a189051cf22cec3dc8ded1b8e061c6e08c611be62e245ca8721247a50f47dc940d24361c9c8309108a81b40ac7fe8de71a7e3c248de54239c1a2abc82c8a131a95524e5b98b352926383482c543b9f5a26eca1d5493a016403400683e71f5a3b7c70093ae9f73061c4dd9446a75743f4805900d0e5a10f477e8b4f1e0619847b59101248e30146018bff17aa2f3c5c48b9516e650ac6b58c55275631546b58b4b21fa402c396843d1dfa2d3c7818661287250cc6f9942b1f7235ac5b990fd201640345819493291245245e08bc717923eb470c83e71e123edc76f8f5f1c0233c4a114fb99f7235ac5b9900b201a2f1c8a98e0d13da352ca06866b192a3edaa06cd6b229205aca064fb99e12525464c8dc71ebe1ee41eb8ec123b60d247dc9166a7573bdc15685bf229246b46b48b0315d61b0c2b7944d176e2f0c5f88fad22a63b7c6e28a691c1a19ac4f68cc11c0242c49038fb71a964eac8b354959f6e19ac5e491529f7333cc2fc816d1f71454e5b98b49217a41640958b3523de454c88d5423805a508a64ad00b201a386400683e71f5a3b7c6e28431021a330470090ad0a3604d48588d01192a15d478754939ad62dcc87e900b201a43fc77e87d7160645d4a4491491f5a38642df83e71b8a3bdc76f8cc11c02523c8da8f091d9a00b4799809519de40e43638135290552461d485f51f053e3687e8fad1dfa3e3477b4fbf8bce36ac5e48ea1217a17ac5d3948b1f7d523e6d28be4a50f30bc69a91551abe40c45a58ff7250e45546178d351abe40c45a78f4d26ba35146328d652596523c9ed930f178e52442df8b730fae2c0c8ba91491b063f12a48cbf51c823a4476c548f9a423fc288ecd7f17c94bee016910c9dc7284c8284fb39fd2002c59d8f431f663a8c016918ea2c7326434293d11d8212dc1eb87b90b1e458c0178ee29a4334845e48dab0b7e0ab49ae8b731aea2d2c82c876d0fae2c0c8bb91491b06489c802917b17e62f647c1516b8b7e2dcc5f8916a9acb30bc69a91551abe40c45a78f4d18ca4d746958b731aca37546f48ff125f6383488e52fba75e358c0068d7122364d745a68b4b223a13b48ab4d65985e34d48aa8d5f1a8a40c45a78f4d18ca35947f88d2122394ebe62a8dc114d24ebc747511d979236ac9ae8b731aea2d2c88e8dab16e635d45a5876d0fae2c0c8bb921f202a2fcc18591491b0640145ec8c06a23b416485e8b350bd6522ca4691dd1b064bec88e548d974e4e82a45c16506be487c5df4d65830e38749ae8d2b0e423594a44816b0e42061c6e093db27be4c3c7658d991f89359662a8d64a9132dcc0068d712291418668190609a4313b47208e911db151065579440a89f1ee4a279486a883231ca20521789da47726b2cd631aca50ea8f6c7211bd231542df800d2596358c6b28187287545569ea8f4d26a634c2943cb4b169e3d3494393031fee2d3c7a691551d223b627d1cb731aea2d2c18592c90fae489c8bd54818b7e35a28aacb4f1e9a51fc6178d352606357c6a2935d1d3e31946958d6b16e633fc3378e41261e179c6f98c551b8e1a1464c91551b8e31546f98d2b1ad62dcc58180692292469c70c85bf001a501c9658d631d96159c5348dc51bc247443dc91351cca476c89f8dff2905455697e8bb717923fc46f391551932371c62a8df31a562d3470c8b350b7e003482592cb1ac614847af8a691b8a3e143dc8ec11cf2163c89a8e6523b612dc8898ee31bfe52028aad11b235a35a48c1915515d6005434694071d960a947d182a51bce32646e38c551be63d7c3dc8e7923b62cec89f819723b13e8e96582ad2096380c2908ba11f0a3e8c86d90010ade361453c888723da3024a438ea31c66485c69091990d5629da690c00b1f4e443c6608d20a90f1ee473c91db22254bf664c86850bce35ac5a78f4d16e635d45fa9345217a4b2496585eb1c062e9c5d0911d1ad24bf43468ff1280e436c7af8ecb1afe0f5c152917b1dca52165d7828ea90742b4a40d0b30cee3caaa3fd3a125172f1c6d28d6b16e6179c9458da50fae45d47e2528ba17a51bc5d08d690d1a436a981cb4f1e9a4f52a3cc30b22913e961218561193a01ac23f8ded1d021a147428c8907ae3b948b28d130ce1418689f8cc120c12fd65b882ad1d4133fe62f8ff519fe34ac80590fd185e34d411a86611ed63b9c7c38f4d1d223b646ac8e531abe35147ff8bf518aa3e9498794791fea33fc695900b21fa08d433093031ed63b9c7c38f4d1f4a4c3c7488ed91ab239047238acf0fce30bc69a8e531abe40c45b98d4517ea326434293db1d363fc41eb84ed17923b9495f8f850552251c53b8e150ede47746cb8ecaa8f33fdc1a58e80a57f04ac29090509f4b3fd467f8d2b201643f411a866126063dac7738f871e9a3a4476c8d5918aa2fd46e08e4705de30bc69a8e531abe40c45b98d751a8a3ffc7d28e911db2390472381710fce3fd467f8d2b201643f46178d351ab2394c6af903116e635145e3946f25323a8488c8d631c460ab40958d83259635947c292bf23c6061c17d8947212e38cc0728ced193e51e27d2cff70ff20d2ca3d8ff11b562f1464e8897260a38b45348d63001a35c47978fa517e636dc9459123244e07aaa3dc34b1b82329ca3d947c9eb3378c7ac547d9bd23ec2a3dcc5500161eac7ec92190cda351aa3ccef51d25)))) (q (q (ReplayFast.packedGroup 6 0x314444b903f00223ca473c8b3f1be638349db930f0d0a405c75881bf005a44f2963d2c7261e1a142fc8eb0a76f36846b58269178a4adc71593b6a37335ac80590fd185e34d49818d5f1a8a2d3c7a68b730fce4c8c6b19119237251fc59a9405261e1ee464c8f5f1fe219ac5e49058a37335ac5b991191c322d3c7a68dc51be630bc69a93031abe351463287e71c1a31c4637947f166a4c3c82c8dc719322f247f8937b9ebe1ee4a4391351cca37fc7705287a50e49a480590fd185e34d48aa94a99abe40c25dfce111b3e4caa943c72d087a3bf45a78f030cc22d2c9438bbf21fa402c806943921fe50aca1994a917b2314c9bd8b8917fe300c8dc8f6b236a3b9c7668f1d193a225c79984612956300c5ff90fd201640348dc90ff236a3b34799846119e6225c64e8c53294e0d9486a8b3f1cd648646ed89f92419529e6b58c0317fe43f4805900d237243fc8da8ecd1e66440477e8d4b294e35ac44b8c9d248e300c5ff8bcf17a2314c5b98efd1c2e503c7848bef08c2314c33393f7260a08146e98e6d032e40aa5f7cef70b7e520453c848723060c6c0cd84370f8241cc8328bef104a4212a53cfb71b42062c96094a71dee520453c8e8ca95734fc3fc8dc126094dee5df90fd2016319469553aba2924eaaa54d28706962d2c5df90fd20161cb421e8efd169e3c0c3309439286650ac94394a91c1a43f4805900d0cc22d3c88080db24b63dac2558fb71a964b04a538ef714f2121ca40831b26f552a66328d2aa94f46e48808d4b112e32749238c530cce40fc3d88b3f002239e4a528f090d0a17e475854a59b4235ac87f91b5169a2f1488d907921b638ac0508e091eaa2dac7bc925ea947357c6a254a19e8a510aa4fd03f25f700447358e791d6206fc97d54819ad62dcca40511b9b4a287c8ba8be4a373440466091b8a58335ac5b98e230a963bdc2df8a79230602dc9bd4e8d8d1a41e25dfd287185e34d48aa8d5f1a8a2efc1a587f918a631946e08c9d112e4c1486884610f620044772915d1aba3d6483091d522ce51966738ce3013d41867728de91e1a310c8b3949d99ce338c2334bbf8e5a10f477e8b4f1e06198487d8fa916524fc49438c2f1a6a45546af8d451e9a319467f8bbf293a2f646298897193a37cc9ae8d2b1d3e4184a3281131c823a4476c5465a8ca314ca07930f1b4a225c64e8d6b192a358c6e2940514d24c143d5866726d64b2c7658e8d280d51967208e911db141868308edf06ca21dc86a8b3f28ca476a830d06118a64b047c48cf308c2446aa4ecff1177e4a1c6178d3522aa357c6a28b4f1e9a225c64e8df318a63194963930f050a405c81690d11ba61ec4982846122cd526e44b8c9d18a6371c1428685051e15cc77291390f6227bc81f54999b422f148f0549790464ada963cbc5258d32566b58e972912208a830cc5306ca21dc86a8b3f040a48647368dd3205615d489f511b832e1ce49c390d5241a2cfca06cddb24314b1e6d28d6b26ba2dcc7488ed91c82500496585bf229205ac5f24bbfa50e30bc69a91551abe35145a78f4d112e32746f98c5326ba3a7c67f8e0d01b612ac7f88da1177e3b7c80b930f178a4b1c5ec8dab1ad6503488d4bbf969e4a1c7a680db1fe212ac706915526ba30bc69a8d5f1a8a2f649438bbf27be4c3a80bcce319ce371c34291db0ae6119a963cdab16e635d45a592c6a7bf1a141428897193a314c39c8e7f1d064eec3d88eb1056e3eaa5dfcda11b5635ac74f8b731aea2d2c5e2940d1eae4b0488d92c797e617d4963511b96e635d45a58f83225a44ac88d922b06162efa963d48b23cd4b069608d4aa81b2f146d0940d26993ee66e08fb910ee4b1a7d9cde71f654eee73c80111ec7225c81f4edf99823be28b5c89721a5508e0d98de1283950063338da518a235ac695854b27ee2cfc00894051e52358ca44816b1046478c7e48e331c56246ca00540d86be46bc5f2528797224a1a99dd33b0a3548f62df931f287746b403453ab82d62f927dcc187118e4072943d28721fa402c934928721fa402ca15900d0e5a10f477e8b4b169e2dcc781866128723fdc7dc8b9517a22e245e7924722023dac6f994331dce3c749d58d3f1b823154a1d8c550cc23dac9238b891dce3c7469f8dc11be63b645e78bd1172a2dcc805900d030e524c784923d1b8e37b43428c991f6e510469e8bc91a961ee47609487142615ac1a4846124325034a11543b9dee50ec1568c551b8231846f9900b201a44046028c0317fe2dcc87f8bc722d6447476f942320b233046e491b51d9a3ccc2308dfd2432481485892030f56146c7b18fb71b3e15ac9dd8d4b27be3eb2a1dcf091b8e37b44f493db0d0a32647db8d3d17921ee47a19487120a118490c8e0d155e352ca218f309f734a1c87e900b18ca34aaa2ad45516514f7e12692669ec737a464d936b21163d8aa06d17d016e416c71e9388a927061c62a8dc10cc22dcc805900d178e4474a119493281a061c62a8dc11bd24f7c7548d991f7250eaa06cfb7281a388c509812b0bd6352c7b688c710ee04e490c8357212e42543658e33202e3b7aa06cd9f178e402c8068b73284641647dc856b1f5a352c9d78dd528813ee6a44816b1f8944765e38b7316961db43eb8b03243e45d488e91491b063f1288ed17516e635d4185911d22f550f67448faca47b491c78486851932) (q (ReplayFast.packedGroup 6 0x48649d78ff106f6358c5e28d9f291205ac8f18e33200e31141998f0d221a37549fa547fa4d24a1c80590fd169e3d34a2a947f27e250ec79a8c2f1a6a4c0c6af8d45263e34847f8531f855a2dcc67e872127b6326c987947d178e1eaca028d631ae252245818bf51f1e4122a3fd269201650ec79a85bf21fa30bc69a92872606357c6a28b4f1e9a2dcc5a68b4b27d235aca409149160651fc987931f0d0a1a34156935d0b0a326c6f3912126ba33f42f39407209a3b2c701852117423e14800894707f229dc69d88f7017e268c72b90b8a63f3fc45e4866b263d50ee80590fd27d25154a1d8d6527e150ee80590fd24d22d3c7a6943b1d223b62a1dce4124d235ac80590fd185e34d494393031abe35145a78f4d26ba2dcc945930f2876326434285e70b0a3d7c6f393dd07ae39e47018c3f05523e4459d8f8523b2342409590b9209a3b2c03491a7280d50ee7f88dab17923e8ca1d92fca7bb326434285851ebe379c1eb8e791dca2cec53b8d0b23b14a1e62f92869bb7376c78653bd9eea4ef490e53b79dbe48dc0b88be4a94b2dcc9db94a49ef7069c7bd8de927b932f63eb917517c9460e15685bf23061f042b7509f9bfa4712a3ccb731aea2d2ca3c4f959b562dcc6ba8b4b1ad63e54a3cc76d0fae2c0c90f947922f53df623290ac9d7f3b7c91b81711d7d42fe509856b20b13e566b5866b22a53e3e2df8b732292186c7c74fe598262cec6ae8de90c5615845b981871fca3e547868fad1c5635cc00690be9d9b236472153ab9ad631ac87e900b1a5640345b98b930e5a10f477e911d1b4a446c8a98e0d13da32e49d58da51ad631ac87e900b1a561cb421e8efd169e3c0c3308ecd1ef94eae77b85bf27553df64e78e1d1936069c23f92471db230146018bff18d63df46f58ddf213e3aa265ccedf246e05c45f250bfa17e40ca93dce3320113b7e76f8f131a953e3e5a48393124e3ae48f753ed81b241b28f6cd6b223148f65b9923ca2ab2f8c8315287a50e49a6934900b21fa30bc69a903122aa357a799cb731e6541865f891229f6732847d950fb9c66401a943c72d087a3bf45a78f030cc22d2c94390fb285650e47a6906123da3fdc6328c53169650e4a1987f921fa2dcc177872d087a3bf46958bd3179e0d2c6e08c9d112e434498280110cda0dec5348d5d1e523eb40068d7120664c1c71593ed1ded47b68308b4f21f650ac7a690fd16961cb421e8efd1e061984a1c943316e64a1c07991ed1f1e27a46f6927b197232f43428c991a7a0f5c7a18e6f120a437c943872d087a3bf45a78f030cc243eca158f4d20c247b47c78b4b287250cc93d89e9197632dc6f692992675437e77b82ad0b7e4c1c6b992c321262b6c61f8c451c5646dc83182771eda0e7486f527b93d2371c6f98dc118aa1a1464c927b1a793e3e5a5943928661cb47c790fd16e6133421e8efd179e2f549238f6b1e124a647d693af1dee0ab42df900f0add3e3e6328d2aa75f50140d08187275e37547c751ed8cc250e48f68c651bda2d2ca1989e91b8e3834a158b731aea1f9c6f98c550e423edc3428c991b562f248e8944f175e448c2f59058a3db50ac8f6866102e2491c7b587211e123afc7db51ed98ca34aa830d0fb0e5a10f477e8b4f1e061984a158f4d250e418473092870e5a10f477e8b4f1e0643eca158f4d20c22d2c330943928664dec8f682851946314c5a78b4d24b637cc9378ef7112e1a142a59017207e2cfc0088e791d6206fc016925ea3db31946954e61969650e4a19872d087a398462990fd169e3bf492d926f1dee327433393f7253250c459f4e6198ca34aaa4fc54b293d4dee5a58661287250cca15872d087a3bf49bd8e0d18a619845b98b4f248e496c06d8f6b24de3edc7848ef7193a225c333854b207e39849db537b98ca34aa830cb4b0cc250e4a19942b0e5a10f47fb90610cc250e45a58ff718ca383487e8b4b0cc250e4a19942b169e1f9c396843d1dfa34ac5c4924724b63dac6f98c6d18aa31c46b5926f26463bdc7d6915305f62f045e38bc91e123edc6e3937aa0c352546328d2aa92b43f43308b4f0fce3bf45c4924724b63dac6b5926f26463bdc7d694050f723b34784856719321a1492194949d9b05c45e3948ea58f2c74511913ca677387487e8fad26763e328dccbcf17a638ac4dd90331f5943ee80590fd169e30bc69a93031abe3514396843d1dfa3c0c33090fb1f522ca463291b927e237049638c510ff20d2c64e889721a24c143d880111fb21184772915d1aba3d647668dc120c13b368ea9465221d4b1e80590fd169e3d34396843d1dfa3c0c33090fb1f522ca48dc93f11b8237cc6178d352606357c6a28c6516964a1c7fb8c55258e3b349ae8c6516e605c48f693db261e2f1c88c8d8317c93b367f88ecd261e371c64c868527a249ee3dc927b290d3b360b88ebea58f2d3c7a68c551be630bc69a93031abe35146328b731aea4a1c56787e71c1a1c847f88dab17924b1c9878dc719321a149e8944f175e448c1858ecc9e670ab482c4ecd959e1f9c85e9119291a360c8ee52c79b3e42f4a4691dca373402c87e8b4f1e9a4d746178d352606357c6a28c6516e62d2c943926f259646e47fb8c510cce152c64e8897207e2cfc0088e79258e036ca0292991ac54b1e7f892c7201643f45a78ff10a964c0c7a68c9d185e34d46af8d450cce) (ReplayFast.packedGroup 6 0x2c6898ef723320ab453b904918763e3c6b98f7a9dbf3edc5e48f9524da158476f8561179201ac23f8b73223a42fc75f852922ca09047e04edf9e121a1464c93d107ae3b948b28d1314ed3fbe94390cb19fa49a4695872d087a3bf49298b4f1e0619847b5924700d62e34a1c8ee7286611fc5b98d75201a2e24a158fef19fe383476f928719fa49a46958b8d0e5a10f477e9253169e3c0c33094391ed63b9ca1990cb248e11fca158f4d16e62f545e7872124da35ac9d58f0927ba398477b8bb723053b7e7db8bc91f2a49b44da8c9f05ba3b7c88e8f090d0a46849e84edf979236ac5c68b89217e416485e8edf025617ac8f79236a343468453b53aba50e33f49348d2b0e5a10f477e9253169e3c0c33090cb171a50e4a19942b1e9a33fc5e393aaa1ff432c9438cfd24d234ac5c6872d087a3bf49298b4f1e061984a1c8f6b1dce50cca158f4d21fa2dcc67d900d21fe46d44848fb31bce328477b8fb1055a002c3d58b3b1e8635747518e33258e3d54936856113d23c3480e8dc31c5650f27aac5bf16e635ac6aa91491eaa0e4c23490649cc33834396843d1dfa4a1c67e92691a56494c5a78f030cc23dac7738b8d287250cca158f4d0e42379c9368d6b247a4fa477b549f99f60b747498923105244f292dcca3112e1a1497d90d0a19749a4396843d1dfa4a1c67e8d2b24a62d3c7818661171a50e47b5943328563d3487e92472196225c64e925b21964a1c67e92691a561cb421e8efd24a62d3c78186611ed6491c64e8b8d287250cc44b8c5128563d3487e8cfb293e1cb421e8efd250e33f49348d2b24a6432c5a78f030cc23dac9238b8d287250cca158f4d19f6403487f91b519fe3984a15872d087a3bf406d8fb71b4219842558c7118da38346b58e0b193a2e34a1c9433112e314487e900d1c222f1488d8cb926f64adc9609497014229e47d68f551dee0bec6fd866728ea40fa730d3df1e11527ea4f8e0b19fa34ac3308c9d171a50e4a19889718a243f4a15872d087a3984a268d6b16e633ec80690ff236a2f3c5e9843d28023eb40068d690d8640cc8788e2b12360c4c6ca91b71cb23d52a26cfb7178a511c7d69405167e1ce486a549f9e120a1434290d1293e2cfc77b940529023eb4361944ca4b7496c3fc8dc128f643eca3f8fb71e1229a45e28d9f1f5a52240b58be4a88f52240b5948ea92f35aca44811b292d432e934872d087a3bf49438cfd1a56494c5a78f030cc22e34a1c8f6b286650ac7a690fd16e6491c8068fef19fe3fdc865925b288e19847b5924716e63b640c391b90cc23dac9238e0d0e423edc6d58bc92892491c5b98d751db22e345c4911d2926416485e9101025617ac8f754499e1237b49f451b9a75e3eb40068d71253235a488086c3292646e4a2454479dee511c9238b73179e2f447068721155e3edc5e48f330fce447491b8f091dbe27a46f68c990d0a52847985447a88e0ab45b98b89178e44748248f8f1ae23eb4a0287ab0c524ea47db90bf1f823afaa23cf0913d23264342944727a238ac3dc8e8928614ea664d947ca94352849e851efa3de448c9138b1ea19749a4943872d087a3bf467e8d2b24a62d3c781866128722e347fb8b892856432c9438cfd24d234ac396843d1dfa494c5a78f030cc23dac9238d6b28722e347fb943328563d3487e8b7317aa2f3c67f858519364ea43308f6b1936161462a8d6b1c163b9c87e8b891706403421e8efd178e44746d2911b22a638344f69495197211ac43b91d70f564c6c90c8ef71ba6372a9d4cf091bce4ea46f393e8a7533bdc15685bf1aaa46b48808aeb275215bc7068bb72479432e7db8bc91f2949a662f92689a97383429892b714f2352aa39c14f193601ac23f87b1040a3b947368fe11a1a342ca399164a7d333b40b685f9194a3a8c76083492712342c749543b9d22394287dcc5121f54e8611293a0a63f0b748774f658e4e3d92a2acd5d1eb14af625892bca61f1a14a4f547f98a21fe41a59304a4d349a4943900b21fa2d3c7a69303169651fc7fb8cfb261e4a1c80590fd24d24c0c5a5947f1fee2d3c64e8c2f1a6a357c6a2889718a2515498f9269201650ec79a85bf250e43f49818b4b28fe3fdc5a78c2f1a6a357c6a293e916e635aca408da522921a340a4816b0726432c5e28be4a197369480590fd1fe250046b188871f9241e486584870c363aea98fd3f10ff237041a5947b260a3fc45348bc51b3e358ca44816b17c94c3e987900b21fa30bc69a93031abe4f7c6a250fb86963a02a07cc5101b6503aa00c58501b6327444b8c511b8a29a4a0293050ae61eac61d8a771a16475aa1dd287201643f49349303169651fc7fb8b4f193a30bc69a8d5f1a8a225c628945519f6199c2a5903f167e00441028e6b1aba3ca4a1d9287201643f49349303169651fc7fb8b4f1e9a32746178d351abe3514333889718a2152c81f935d16e633f46b58da528023274333889718a2152c81f82051cda004479487b11dca2cfc06d85851f6250148eb8dd31ac6342c90c948914ee0dec0b58e0f188e43ec8fb54019fe22f147488ed91c8250046368c71263e25e46d587b11f22004480590fd26062d3c7a68c2f1a6a357c6a28b731aea2d2c67d8e19001a0c2c6b1948b28ea4eb46ea8dcd1c023854112918f1d962c445498d52a63f45240b58be4a8774fc46e0834b28f6))) (q (ReplayFast.packedGroup 6 0x49cc0b887e7180a49fc7a78d9f2566478c5b38e332092388c9808c9f1f963f049b14d559e1232649f2945f1faa44444f78d16a84335443308f6b1dce48c45b88b9524fa49cc567873d04d21f9c6018bff171a2e249248d4d24da36046a886611ed63b9c9368c55248e37cc9188b71172a49f493981710fce309c76d8d4d1dd23b6463f8c831936508464d8c551be62dc40b88c7f1902320c77e8d551dee3efc784941b07ae513c8ac8ee522a5508671f9421193635443308bc7261a362c5b38ea9217a38348c254219e12379ca1092ae96cb2abc98088d9276936066158dab1b423e545e4866b217e47748f38e3f20b242f46c081af16ce2d9490f922d21b6400414b81a91af634a48f5889d21113efe5e3948ea513284c9484fa191123e229a9cda3200a479c0148f82a08703cc42c9055109a410a6c5cd991b1530b65c28b870fb148f691e8cff2492394c6168c271a8a35346188c651a56402c87e8f4d26a63ffc9fc922f0fb22dc47d087e725123efc63292869f7f3fc47df8e911db14a267d08acf0fce33fc6168c271a8a30c48268ee711322ca46328d2b201643f49a9922f16e235347a692491ca64fc49448ff11b4251dc9ec4fbf9792394c8de92451f7d3e8667f8c2d184e35146188c651a56402c87e9353245e2dc491e8d4d1e9a3ffc9248e5327f21f6474f927f17b23a447a78ed9237a08dc7d0917d18ca4a1a8becff11792491485e876d0fae2c0c8be9177016e40f464f8aaf18aa370443b92190fba15cc0398df318fe320c9f2945f1f1227bc68b8fd4a07b2f246d58e47250a32d481e4fa199fe30b46138d4518624134773889916523194695900b21fa4d4c917923d1a9a3d347ff92491ca64fe43ec8e911db246f411b8bd916e24fc494485e703b63fc46d58da117923e8476185050eda1f5c0348f83243e469c5f98f5321b5413667f8d510cc23daa944ccad247a33fc74f92491ca6353463f8c8318ca34ac80590fd1e9a3ffc9fc92890fb248cc62a8c9b209a33e45e3929b1bce4abc676913899f31f9c5b892491ca63b0c8de8e911db1413662a8c6516e249247298e471d223b648de85e7046e41343eb917519f232846f392af195a31fc6418c5519da44e267cd29b178e523a826d0bd209a2f1c509929b250a20fc67c4d8b926647826c0c2690fce2dc485e905916ca17ac8918d811b16436a761c5e71f7f08dc85e4c799b8a37ec884523da47a43f48058c651a5548f662f923c9de3428c324854723323bc463c828ea47b33fc91e8c2d184e35146188fbf19fe35347a690f91dce226459493f118ca33fc6a68f4d2492394c9438ff11d8649a48de8e911db13b0e5e492491ca62dcc74f8c811c8e2f647488ed9237a491467e929b1bda32647618dab16e635d45a5876d0fae51e490f91771b0645ec80292a69d8742fc5fa928525963b0ca0e5269959e1f9c5e48dab16e63e8c8719477979213b4a3b4cfd979236ac5b98d751696367c88e8ea1217a17ac5d3948b23b94a1e64d93e6997b39d4851523da47a43f48058c651a5548f662f8cff185a309c6a28c311f7e33fc6a6923d1f2a3fc467f8d4d1e9a319470592491ca6315467c929b25164f6267ccccf1bce328495794512326443c0058fb0a47b35ac5b98cff1d3e49fc6168c271a8a30c4706923d19f243f48058c651a5533e662f8cff1a9a30b46138d45186233e46568cff1a9a3d346328e0d1c1630b46138d45186231fc6409353245e315465e929b1bce3284a0e92af28a20f5ca4391591dca454a67ccff11f2a3efa91ed2cb1aaa2f647a7923d19fe35346998f4d21fa402c6328d2aa47b48bc91e8bc1178e2f246768cf91c1633fc6a68c7f19063d347f8929b195a379c9578c6f22713efe9a9922e9f2b36ac6b58b731aea2d2c5e494791f7e3e528a9c5851fa932f66b58bc71b4a4a2c65e915299ff1cb421e8efd19fe4a1c67e9269201a50ac6958b8d248e494c5a78f031e9a198487e94391ed63b9ca1990cb1fde3fdc2848c5300d632748808fa50e5a10f477e928719fa49a469592531ad644045a78f030cc250e45c68fef1fee3dac9238c9d219601ac62994330a1250ac7a68b7329321cb421e8efd250e33f49348d2b24a644045a78f030cc250e45c68fef1fee314c7b592472866432c284942b1e9a43f48068cfb19fe199c2a58edf24b61ec459f801128e63c248af8e651e523edc5e28d9f288e3eb49628cb903165292a4ccef70b7e45240b582dd0e7243543d894731dca3edc53b8e0f0d0a52647844fa5a4da15843fc8fa5203e4ff48688f091c563edc3d88ee522ca14a45528d131eda29dc7078d9f178a4acc9db91750c121bcc93251018e5a10f477e928719fa49a46959253169e3c0ca1590cb0cc250e45c68fef1fee053c7db8f6b1dce090c93685311c1a491c64e8c53286614247a6900d19f633fc8808ef70cce152c81f87b1167e004479494a5261e3c22a52cda1178a529465c51019ad62dcc6aa948122021a346a54edf98a6152c86b4fefa50e432c67e92691a561cb421e8efd24a62d3c78186611ed6491c0358b8d28723b9ca19847f28562e248068cff1fde3b7c7f79287219633f49348d2b0e5a10f477e9253169e3c0c3308f6b248e01ac5c694391dce50cc23f942b1e9a43f45b98bcf17122f4c64d90ff1e122f1c88e93ab24da15849d48f9b1fca) (q (ReplayFast.packedGroup 6 0x37d462992d918e94da662f9368a59733cc6fa8c5319564b6478053979c7a4fec9cb90a2a6d333fc9b48d4d1e9a43f48058c651a554d6e5f9935aa667367c5e28be4a7f7164c9fd8fb519ea4cca9b4d369259633fc826923d06963704a15900b21fa319474f8d4d19024f9c7f8924b16fe367c5e293d91be2378c76592e502e22f92972cbc51b3e37cc93f92491ca631fc641859317b23a447a78ed91f6a46f49e782251956404c9f288d127f6477a9eccbc51b3e4f640b88be4a7b3492472993d924fe2f647a78593069631446e08df3190a31fc6418d9f178a32ac67693e528be441c7228e2d10ee29a46ee8bf325ca32d46b18d951d4e121c18485f32615492e1a5924aa6d348f482683770696370467f8c7f190632746288df327ee2cfc90c804f22714f9e65393e6a6cf3ed46d98e4527f612c47d74db79b6e3ebaa08cc5101b65042826cc5f20993f6e7ed828e9a83314c298836521a931d62a58c5327ee31d481f504da09a3b9c44c8b291a824fc46329366a84338ac08d8ef2a55331fc6408c83255135066a0923d284233fc6a68c651be63144695900b21fa3d349b492491ca64fe47ff8c651a5631441348ca31902036c6f39411259649bc3ec92ef1b36504c76552efa82e504c6b18ecb07924bba9b4cff11b42492472993f91ffe2b3c6518c7f19063a4476c91bd12f24da4965926f0fb24b3c6428c7f1902320c6138e15044a3b2c6f091ff19da3b52967d1e91c7a33b439c917106924b3c72190ef1f0a38cc71a82270e2227748215369a492394c7488ed9237a25e46d08c7f19064da48f48e3d27ad4da66428c81184e38541128ecb1bc247fc1eb941c9a8348f4a108ca319fe3a7c93f92491ca6353463f8c830b262f646328df318a23d3c695900b21fa3d347488ed9237a350474f927f17b23d3c6288df31946036c6f393689a833fc46d089791a824b2c6768ed522e244e477283490f72409c7da8469250a32046418e150a0a200c16e8f56a50b4a14255887727723f048508f88a50b3a7c7238bd9196a4a148f48487264d35066288df3194631fc6408c830e964aa62fc8ced25523ac2635c6f9193a314c65681a718d60a3c4f78d059dca3b52a10cc5f28413f8637c90d298d71be40d3814f194e32b463590d50f622cfc1028ee5227239b43388fe11a16341489f542196fe50848268ee711322ca491e8cff1a9a3194695900b21fa3d349f88da51a82329c06d8c511be631fc6418c270e7233b464b8205106636ea6a0cff1178a35040b88be49a8349247298e9f193a2f146d293f91ffe31446f98c6524fe353463f8ccf1906164c5ec8e911e9e1ce476c91bd12f2350471884ab2462478c4e69013229a23446b19353271e1f2c7da4b7f99fe353494d8c6526ce3d326ddcdbb1a8d5086a1090fd201631946955421a09a3b9c44c8b291d3e48f467f8d4d18ca3d349f88d2b253650846d2923d19fe35347a68c511be6492472993f91ffe2dfc63280db194e5054134854b218a46146b18d6d25321f6494781711b4a2eb463f8ccf19063c447658d8b12662ecc97a93251c66488c6769462a51f3b2c1e49427216e031c94288771b4a0f2485b8e2b15e64e42a0ad23d194e33fc6a68f4d01b636946288df32492394c9fc8fff16fe319493f8c7f1906164c7238bd91d223d3c76c91bd0a9643148c28d631d965054942928f192a45346168d8b19da4da48b88dd306924f94a388f88a8433fc464e929b178a3694a10817117c9508674f854b178a36946288df32492394c9fc8fff1a9a31fc6678c831d223b648de89791a8238c4255923123c645346b18431271d48c693f8bd91e9e31fc6418e3319da4ee4a314d419d3e49fc7238bd91e9e2f14942934917c950562dd8d6d1b4a21dca0a90b7143e208c8ba9489185a24cc97a8e3315e633b49c38d40a6d331fc641933519da4da2a0ace2b062650528a6cd6d02d645d4a44914d143e076c86d50c59b8a29a4a0b82fb240637548c38f471dc13cbe79790c49feb340c7c4523d99fe354433092491a9a32046418c270e5a10f477e923d172a2f445ea8c051fea491c76d8ee924fa43f493f92731e9e1f9c0b888591ed63b9c9188b71284236046098c2b179242fc94289b520823c246f68c9926022364a2e8ef7055a41247018ef11c7e269c7b686ab26263b742334d81a84235443308f6b1dce48c45b88b9524fa49cc567873d04d21f9c6018bff171a2e249248d4d24da36046a886611ed63b9c9369231172a49f49398a51184e3b6c6a68ee921fa402c9238bcf17a2069c64d9289178e3c246f39193274e002c7d391d9252238f4509905aa51335443308f6b1dce49b49188b71172a49f493981710fce309c76d8d4d1dd243f480592471f7e3c246f39193274e002c82c8fa7251148f662f923c9de326d494c93071f5a35cc12685e31de141065e48d9f17c9304e60981a71936002c8cc828f1006380c33f8e351eda04ac82054219aa219847b58ee724622dc45ca927d24e61f9c602927f1e9e309c76d8d4d1dd2491c7fa924918fe333c641843d1be63154a108dc11aaa37046f98c05172a49f493f8f4f18062ffc63f8c831bd21c8464d93e127ca3ec49964d5598562f2485f9285155e21dc8589207164e151c1a491591dca35545b887e7179242fc87e92991f5a09345b24d559c7e35545e48b9524fa) (ReplayFast.packedGroup 6 0x333473e91d31c8e3c440b8923b26da31946668d2f186a4f5472381711e22356c21e8efd17b24e5498e93c51f6e08d487e8ef718ca391c0798d5b087a3acc7069373104a121c75d93b11f594db69a8936d201643f411a86611ed62f2a9e2cd9f178a2f9291dcf1f1a5e30d47598f7f1e123bb49bb8bd925ba4e5498e9469861230928e9d2711cfa38f49aa83771d6634bc61a8bd91ee23d3c9bb93511fc6367c5e2861b23c605c4809936111a23b9c8ef8b9d184939f69388e3d26aa0ddc73e91d3199a51a49118f10a3a72f647b88f4f26ee3f8c30d929323a6302c78e83d9068e3f7c3738af32505474e9388bd925263d3c71e91d31b4e186c5ec923b1c2e382c7028eb302e20f648fb93c51b5e3e0c11f8beb1fbe2e4437390c8a3a7028c7ab4f1d832e3e229e2c3d917d6423a949d271267e3d3a911d223032e028c9494e7d999a2f6473e92231e2139f678f9271201a3b9c5ec8f4f26c20f640b88eed1c7a330c7b88fe30c362bcc99f8ef91b4e1b9c8fb8beb1fbd45ce73e91729fcf34bc8a08c35262d39f67598d2f186a044c61253559e3e3acc7068f7f1a5e30d4666935517b23dc47888f15195639f47848eed1ed646fc3309141046a350c87e92dd24463f1c9b5902b23ae355c6ea8d931bd6161468e8fe71c91350e7598d2f186a25e46124e7da6aa39f466693551ee232ac7888bd91d6638349118fc72056475c6e985851a8539f673e9435263a3dc47598e0d17b23334788939516f139f67b88d2f186a391c0b89141237e3b9c96e8d9f178a2f92a1acd2f186a3acc0c5811325ba50d27f3cc65199a3dc47888bd92446314c78a8e4707b2356c21e8bfb155a39347f38e7d1f5a4c741898db3278a41aa9aacd2f186a33349bb93551c8e4db47888269201643f411a86611ed63b9c8df914118be36947b58ee71a5e394c61a8f1d18ca3acc4bc9351279232ac70693b11f8e4c448158bd91ada37ac8e98fc8a6ab3acc7068d2f1ca630d49aa91bf2282317c78e811312f24a0c9a88e7116f14dde78f8d2f1ca63dfc61a8f091dda4cbc9bb5355a4e22f647738f4f26aa317c938925118ca2f649a38cab1e9e4d841348eb31c1a34bc648934f17164ec48dd9311228235b494c825d274a40347598cc327924c249a8818b1df14e9684e80c7031642dc9a883c91f8e4e929aaccab1d6638346c98da71b3e4d4499f8fc72055492e5e48b6f0fce47b459a90589dd328c4774504d8d96471297bce0125ed350632e841320d150966f78df928493b366768ecca35336a44f691a8a5230a948ec4c759b620cd41f39214a1c705c48718fc4a5b32dcc9838d8f24f9425684a9080a91f37e467492daa4cb2fb48fb4edb9ad64462999c3471fbd3f4e29a8f1a985737b48e7537d9ae200346d9898326f931ae7848ca31d4549ce86a8c371a8d33767ce8cdd210149f60f08f22972b16646f8908096af327414286851d61472e3fc869d22d53ba66f5875b20553a7e67590eea5c7326c9714eefa30e3d1c7958eee9fef3bac7fb4f819ca63e1c76c8d589e273d04788866ea06b30bc69a8d4517b6357c7a693d4a8d351a493890351e9d49c6216866f17ae40349388cff1e26330476b4f13a01a49c467f8f131f013ea6594925191323b9c9288f1f1f514036806900b21fa3a7c9aecbdb1dd24d725a9cb53169a2c145ab91caa8233d6c6678f109eb730d47ad8cfea47b326c67686ab247952a66178d35295142568e285c89d3b2d645c3924fa49e30927c3cf731d223dac7db8ee71f0e3c0a9b4d36917b63a7284dd09b13b64252954cfb71d214da678e8f6b1dcd48f699f945aa1f343e45ed8f4c99ff1cb421e8cff247a4da492492a924d60d2ca088d510cc23dac5ca927d24e605c49238c8118a631ac6158c9d0df23f4c9998f0898d731fc6678c81190631aa954d2491aa219847b59411255230ac5ca927d24e629440b88c271db6353477490fd2016491c6678c8119063bf462992651aa219847b59247172a31fc6678c811906327437c948f1e121d2c96c8c74a4cb3bdc9998f091946499494886f91a821ec459f8ee528a2413489f5265890e29e493252d9a5b21ec4772904d22cd4aa663f8ccf1902320c6355411a492504461592a91aa219847b58b9524fa49cc0b892471902492c9998f08a55335443308f6b1dce49b49238d510cc23dac77e8df318a24924a088c2b291e3c246518b9524fa49cc1778c271db6353477490fd179e2f4c63f8c8325523bdc9aa8fad1b8a29a49028ca318a237cc5ca927d24e62944602927f1e9e309c76d8d4d1dd243f48058bcf17a231fc6418e0d09564a449c5848720b548169028ced192d4aa66518c511be61d2c954548f972a49f49398171178a523aa08cca701b637cc6028b9524fa49fc7a78c0317fe31fc64194111b824f849f2947d265950466538efd1a9a036c6a886611ed63b9c5ca927d24e60bbc6138edb1dd243f49238bcf17a6320493694111aa219847b58ee724da329c77e8d4d01b62e5493e927302e2491c76c8c271db63ba48c28ea9282e36946538d4d01b631446f98b9524fa49cc0b88269180a49fc7a78c271db63ba487e8c7f1906152c8628fad1ada4a6471f8ced12660f2489c92f5216e18a471983131e95505e77b926f1c7e24cc30d92f4a8233c24a088de71dee505c9aa8faca09b01ac14752d999e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f6aa01c22528054fde62993f6a62b179c98a52418826490278cce1d1e3139fe6528e7ea49719ac9254f5f99323d7a9c4cca527114b7e64c92de9eb736945f252959bca4a52742cca31d0936de2588db6a5b31c2c96c5223a4461e729bfcca126fd506e650941aa3db2dbc8f65281a5023d6a9b5cc9b26d54f0640293c0a4674dcc91952439942490a9b9d37316a54a7e775929e9a5f3baca1951fd9df21c9c4448cfb23fa323c67482dd21d618a44d9913d1dfe34ba8fecef91be21c9c4448cfb23fa34447d58c9f291d34be3058fce9a23222412081ed21da34447e751fd91122aec30590ed1d6e3f3a7ebcc8119063f5a619cc3321e94ab66e08461255934de5ec8f4125aa19bc6608d36a727164c7228f4ea2b7164c91b8f389f7b10f47d64cff9df233fa7e3c5f9247530a6184818b1d6730cc8a05373a2822e14619cc5f23754be664c8de125f13be662f8ef91866314c9b98eb31c1a30a47e38ded11d63c047de87b10022456c6ae82af1b824e4c8fe8f0c9f8f3f1c7598e0d1a5e33346a18ee719864c245bc4cc3998650d418491bb228133367e38eb31c1a333496e93511dce2f647b891731cfa3c427e3d3731866328c7598e0d1f8e4f249bf4ef98e7230ca661ccc31df24c749ba4c3398be30ca61ad387241945ce6978c3522e548ee5708c2aa0c335dc8304e7da63a4e545bc539398a24dcc6518eb31c1a37b4475939324c14dce73e9372a79733b47218fcb02da4f2a9b9cc5f186539f639c8d2f1cfa4dcc91d93771d92314c655937324764ddc5e28d9f1cfa3acc7068cc91986351c59f8011231639a47598e0d1956351c0088f29167e39dc6588caf271a3eec8038727137638cc9888bc51b3e51a47738bd91e9e4d840b891f2a8d33334a34928317b232cc7238f111c9a3474014935a9cd339a47f18bc51b3e51a4773933d02e2186c8f14e699cd2370498493c7243239541828f7f1a353b266a18ee71d9249ac5ec8f4f26c205c46cf8bc527fe32ac7598e0d196232bc4bc91bb1e4a38cc80384b71cd63f82935d26b265e402c87e82350cc23f9a764cd431dce4dd47598e0d1a5e330c8a0818b1df24c245bc4d439a5e30d48df8d4322814ffe7f18bd91e9e186c9ff93609cd34a0c723817117c948ee6668f711e22391c5ec8e7d1d66383491d939520064c7468e8c531e022cfc73b8e691a0e3b2291dd373247639f45ec8ccd1ee23c446ad8bfb1c9a33ac6558e4702e239c477a8e431c66474a6adcbd9199a3dc47888f151c8e05c47248f7f1c66474a7bfccab1ce20b7477a90eaa66332ac6769330a47732ac6668f711e224dcc70b8e7d1a5e30d46648cc31e3e48ec7bf91bf1a864c748a093c71ce2356c8d18ef50f62004479493a31caa390c8758ceb05ba459a9e3cdf106a632ac7598e0d1ab64f1c00853739cfa4dcc73e90c8a6e74d446558eb31c1a31446a38b3f040a39dc77a8c51199a3dc47888e4717b232ac6768e69196621dc68d8e4d263a0b749cf937321dd400e78a8889100a4d2a63acbf118e943266558e711cda3acc70690c91e0139c67598e0d040a31446a350c99dea32b46558eb31c1a333459f93c92056475c6e885851a0231446758e9f036e44e26adceb31c1a31446a34e7d993a39f29aad1d31e113dfe7bf8f091e3e51a496e4e7d9cfa4d541bb8d5b087a3bf47598e0d1efe30d466690c91e123c7c9bb8bd9237e3dc47238f111ed603cc330823521fa3bdc8058e7120063dc472380f30dce104c2438bcaa00734746f8946925ba3ff43d58b3b0796399477f9003205e3eb42438a4325323aec831936d1c6615748db805d1f9e42044ca93c49ce343245ec93771ee233347888e7121924ddc98e93551cfa0d4c6954e719a3a4ddc98e8f7f1e123dc47b58661046a43f48058d5b087a3bf49aa83771dee391c0798f1f1cfa34ac715824d071a3eb48db8a4325324db42ae841320cd4f166fb91669d77121c75d54699d6634bc61a9468a76337dc67592daa19339f49aa837721923dc46ad843d1dfa4ec477b82351a5e30d49ea8e4702e24f147388fb6a763186c7b88e4702e2474c9d88c351a5e4f540798ccd1e222f646ad843d1d6638349f68487179639c47db8235279a43f29f6c61b1ee2391c0b891d31a5e30d49ea83d9199a3c445ec931d1a564fb487e82351ce23eda5e5d06920ca23942df936c9a573acc70693b4a7db402c6ad843d1c560d4c126838d1a3a3eb48db8da71b664fb29d8cf711dce391c0b88eb31c1a474c96e8fc71ff94db69b693b104b943269aa83771fc639f48648c651c9634ac80590fd046a19847b58d2502e22f2c7598e0d26a23f1c7fe50c997b23d3c86493611dce39c49a88eb31c1a34bc61a946921393c4e6328f12a90f3194a434ef99df240327d4cfa927e149c667892d49a3f31945c483091a3d4c466329310a5d731943968d1f25d646ca68ccc651a3148de91b9270a2873ea48a14d399f5234e28ddd25123753c7e78f8eec9a033194680510f98ca443a889cc65222544466329110a2cf31948b3513f98ca44fa7a0cc651e813d3e7a79270a65f31946954d5b98ca356a738ceb31c1a3f1c7fe50c9a192186c7598e0d02e2478c6cf93511f8e3ff2864ceb31c1a2f149a88fc71ff94ec66978c35170a30929b6cd2f186a2e1c612530796e64c1a8e9cd9f178a478a73ed35506ee) (ReplayFast.packedGroup 6 0x45046ac8f0919323ada8bacef902e2349491b90c71e2610f477e8bdb1e0619847b5917516e6456a8bac17117b248dc4e68f8317e6404c94f921102d636ac8ba8bc1202a35d48ad51759df205c4692941122562ec46618bd91e9e3d5c863917519da222410d82dd21d20d2431489b31d823bfc96f90811bf244f28bac1711a4a2ec489594111e12356475b8d3ea2b72c146974eb799fe05c46928bd91e9e3d5c8638f1119da222416e8eb717ae3b5a75bc599172a3adc8744cc39be237bc9c9cd3f1e1235626afcef902e234945ec9237139a3e0c5f99013253e48445d8912b282236ac6178d3517b63d349ea93ef287652a46af8d7516e635148938bc921f63fda5d8cef902e234945ec9237139a3e0c863929f1e2610f477e91af0d1a404c4688da1249e2ec46c78c0d23d22f6c5c88f030cc23dac7738b7b22ae2e8c86d4bb1972233fc77c81711a4a404c4688da117b23d3c91b89cd1f06431c788929f1e2610f4a08816b1b5644c48d98bb11df205c46929237218e3c4c21e8efd28222f6c78186611ed63b9c9c98bdb1b5605ac6d08cc322b605c494f923722ea2d744e64bb1a3ba47a45d893fb16ee455c9108d731ada35ac582903521fa3eb43e58bb8a44305ac5bb91af0d1a3644a03921296f73494a089392a49f3be40b8929f1a4a48dc8638f13087a3bf4a0891af12f229bc8908b5b249e2d4a5bbcb7716f636429c9cb8527252d768ab8ba3044a2d7467f8171218e34947888bd9246e27347c19131236636847a791af0d1a48849fd93971c564ce29cbcef902e23494a088b49160a40d487e8b55218e48dc789843d235e1a349cb8b87170a45329cbd0db1f5a35cc5dc52219df233fc0b88d2517b250445a48b05206a43f44e69221202623446d08f4f218e3c4491b8f83226246cc7ab8f13087a46bc346917f02d636ac8f38db717623eb46c88d7320023be47158d2517b250445a48b05206a43f491b90c71e263d3c2c993b911b2178c5dc8fb50432308c11d90e725c219225aec68916b9330e0b8929f246e46bc4e68b7b242608948ab515b9aea35ac6c8513197e605c45ec8f4f22fe3c9c3919130977333fc8638d251e222f5c76b859924ce4bdc4cf512b82e244ac94fcef91a4a48dc8638f13087a3bf4a088e9d1dd544ae0b890c722554d261a98b94a18f2f647a78cf719f63e22895ccff1df22f6c5eb8bc5202648440b58dab175a44ac80a8b71218e2c146cf81711a4a2f647a79411246e385c7898f11087a3b5c77e8cf11e0619847b58ee7237e43d49a491b3253e30945c28c6318c22ee4818918d1c7a4fec80d89b30b320d9464e8e42a53f3be467f81711a4a3c445e29013242205ac6d58bad225640545ec8bdb246e3c4c21e8efd1e0619847b58ee7269246cc5eb8ed719e225ec3708b71218e367c7a7917f086e385c5a994a9253e3fdc5dc83651c7a4fec2cc8df9193e390c31491c50d963bdc30d88e520a94d266cf8bc502e234945ec8f4f282248dc70b8f2726920c245dc9393984a2d4a895cef919fe367c5e281711a4a2f64a08901311a248dc8d789cd17862fcc5f8912b2726456c8028cf7087a3c4477e8ed717b63c0c3308f6b1dce330c6fe8d9f178a404c46890051c1a23644fc84e7243a1f7431490a31c564e5c2cc8c9f1c854e5e0b88bd91e9e46bc4e8859327f63ed41189332998746cc1848289184a2d4c8ab50c7978a2eb45ec90131b562d2c9088b73224e0c2c8638b4d16962f145d681711a4a404c91b91af02d627346d5921116e6449c5f993931f06456c67b843d1e223d3c77e8cc319fe3be46cf8bc5202623448028e0d02e225e4282830923be46cc9fd88d909ce4e5c29b83531dee3ea2661d1211ade452297fcf1125fd350e67a8f571e9d431e5a68b4b1b3e2f145d6917f086e46bc02c901311a205c491b816b139a36ac9088b730b7e5224893914917e617ac6b78d6b0c363e0c832905522ae401428288ad0612477c8639237005206f47c14ccd9b4e02847e44d119052159c48b8ca527124f6e7458eb0979b2ffc9cf8d251e25313e5e78bd50add387e5ff8c0326592fe671589831fda0bec78d4f638cce3d8a73bcceb032e32a47215133a26639dc6bccce51175520e4cf82f729052e365e88bcf20e5496668e92591e254af62d287dd26c5331e67f8cc7197e3b5c68c8e4b1e212e6649186cb2391458e4f48b5322c52ee65dc8bb517314e4641f8b91272150b62988509285941c639c814f20e12ff65fe8bff2579428662a846121414ed67188aaf27693a5e7058d6d1d2d40b61428c9d2059408e7028e37204542fe5e48b71217d4c4e64f839d26254a765e485f5253934e67fd8b051a714dbe6d881e126dd2d8e6f68ca316c5348e7fd8d22a8672e34a1952259af24892904cd79241148a65fc9228a4272fe4909522196f64882712cc5d1df2389290dcc5b2435422e62d908a99cb33946278e1e97ef2f4c5fb8bcc9e233c443374f519ed63d4291ec39d24793e4e7058f929e77384479d53b1900a4ec2a47c599291d50be487942ea8b732a4a2d50179932405a9f2cdf527c94fce20193f2a60b31449825239882648e2814c64f2051398e5c88e62a52f327494b53318e724cc25cacdf91729515e64f9456a8ff3704a3f4fb9955e31547dc534399464d0a95fcb71257d51b6628946ca03f142480f4c6598ca)) (q (ReplayFast.packedGroup 6 0x3bf4a088bdb239241c42df8b611dee3d34768930328763fdc62a8dc514d2327c39c947524e6036c9e750719df233fc8388b85166a3494a088bd917b635dc21e8efd1e0619847b58ee7237e43d48638f111e9e4a7c5828db71a462e0477b88e50f32369c8fb917f086e41a471586e708d246cc91993b911b24ed2838cef923923494a088bdb1aee10f477e8f030cc23dac77391271df235dc21e8efd1a4a2f647a7941117b616fc77b8f4d26063a44a1d8ff71db2390483893cf9fe2474e5fe91d2a3933be46bb843d1dfa3494a088bdb23923be459a86e11a4a50445ed8d77087a3bf478186611ed64f3c77c8d77087a3bf45ed85bf1dee3d34a1d911d28dd4f3e5828db717023bdc5e393cf266e3a828e4d1c90b7e3bdc7a68e911db23b128e4cef91a4a50445ed8d77087a3bf478186611ed63b9c893518f9df243f4582918f0bce35ac6bb87e704d247b470c8b3507ce412c68c8ba117b2330467890db1e2636a468e8df90b3247228c7c43d1dfa4a2c78b919924de492c77b918f0ace39447c38ef9160a2d3c77e8f030cc2179c64d8d6b0fce09a48f69407166a3aac754904b07422e928c7c5e7160a1f9c8f68e19166a4c548258e2b0a423db409c858f212d35de8638d76974b380c2908ba514ed35de69292371e25493e4e6816b243e40525c0cf091ab2394c6975233a37e48ca5cbd1411a5d31ae5c28b749c9f2f647a74d399df23e1a946d28d19fd392e7258bd71a312d5677c8ff71aa23c0c74e8b4f16aa2d6c69c4c31984e30c49178e4e9b6f3be45ed8f4d27aa52a297fd2ff19fd30066008c0b19b73e247a74e9f9df223646768cf713f2139c9058eb5233e390c66d8e9ea9232d345a58c0306120a2488f535597fa23ac9aa4b75984a34ba898cc6918ce528a895c87f166a416a5d8cc0117f633dc7265127960a30946975211a422449a5fecef919fe2ff40b88d2517b23d3c5d88c0b1f1233cc91b90c71e2610f477e8bdb1e0619847b5912b1e22504480988d1139a44c45ba8e3d29224fec60d91b31bee139c6db88d9243a4eb43148c6a96eb05c45ec8f4f0b262dd467f913117fa2ec40b890c71a4a3c4480988d1172e46cc5c08d93249e3be40b88d2517b23d3c6058f89100a37dc67990c728222f046bb84650cda4f0490786290b92471c874908319be463a6bbcbc102e22f647a78c0b1f1220146fb90131126390c9d886291c56487471692b91722357a927d1e50a0a2e446af4b8197622ff480988d123d214145c88d5e96eb3ed45fe8bb1202623446d191e90a0a2e446af4b979df205c46928bd91e9e2ec46058f89100a44c45fe8cf3246e431c789843d1dfa2f6c78186611ed644aca08901311a2139c6db88d92782368431491e718d72f04721513197fa05c45ec8f4f1762404c468859322ea4fec7da8da323d214145c88d5e97fb33fc0b88d2517b23d3c5d88c0b1f1233cc8638f11235e27442c98e0d17fa46cc27391311c6627e48ba88d927f63ed46d18347273144c667f8171218e34947888bfd23662f647a78bb118163e244fc8cff02e234945ec8f4f218e2ec46058f891e222ff48d984e719e644c477c8cff18d62e5c5ba8b8102e2164c6928bd91e9e50448959237218e3c4c21e8efd17b63c0c3308f6b1762302c7c4924f1e222ff48d98db71f6a368c9fd84e71c1a404c94f9211235e27440b58dab1b2a37f476b8d7717e236449098aad211e41ac46c92211c5632f2898d21d0c52236464f8e42a733423c7ef8d951c564e62635ccff1df205c42c98d2517b23d3ca08912b246e431c789843d1dfa2f6c78186611ed62ec46058f89249e3c445fe91b31b6e3ed46d193fb09ce3834679901311a2357c5ce84ed23be2f044fc88d91c860d243148ec1243a37549568c6a97fb0c241448d5e9b6f330c6fb8cf30526139c9df87b9122a1724841908106a623f469f8d591e124b7c97c8f6ea7d73be46e092e127d64982635cee7237e450469f8ff71ab231ac6974eb79ca63fda8baccff218e3494788859917ae3b5a8a8d1411fed451e64f90e8a6cf23ac9984d5f9df205c46929237218e3c4c21e8efd17b63c0c3308f6b1dce4a7c4e68b7b22ad2ec667f8bb102e234945ec9237139a3e0c7a78f571a86431c7898f11253e404c2c9917f1b5648445f98d5f21fa4d9c77c8cff1abe43f45d881711a4a2f6491b89cd1f0650448638f13087a3bf45ed8f030cc23dac77391bf1e2205ac8a3915122ea3adc6db9491236614dc3e58ef71f5a290c5fe8d71246536de77c8cff02e234945ec9237139a3e0c6af90fd22ea3adc7158bb1218e3c4c21e8efd17b63c0c3308f6b1dce3c44a089013112645fc6db8fad0f9618d44fe91b31dee308c243872320e613949315367a7f63ed49b38da31b5e44c47d791b31c5a02645ae8b772186008c611823b2772236487386491d6a3f02861ccff02e2349491b90c71e2610f487e8fad1e2246cc5bb8b5d1dfa46bc4e880591dee430c4e782fb1c521c04777908f136638cc9108ed719e2380481c86c7026a3cf2910ce3302e22f647a790131aee449c5e08ced2772390a5bbd1af13a22f825aed1af13a238ac5f04eb799fe05c48638d251e2248dc789843d17b23d3c8bf835302b246cc7d68f271b6d45d677c81711a4a50448958bb1246e431c789843d1dfa2f6c78186611ed63b9c8df91751ca6) (q (ReplayFast.packedGroup 6 0x40668e29018a1d743ac64790eca35f32748d751ab86a6431c69290811bf24bfa777cd77087a3bf47778ef71f5146be3fc889718a246c61a590d0a5bf37bc96f53519bd64b8a9dac8d927694ec65e293b0a297164c5ec8f4f271a350c7228daf17e6104c58c86e7090e1c8c8a583930fc64d4482b538d882634948638f11271a27448d891af23661b9c24391ab20a63b4473e8b050b7e4192829d0c71a4a3c448d791b3090e1b9c6008413271a1f8c8298ed713a246c465885bf20c932c66fe8cf31a4a50445ed8d77087a3bf478186611ed63b9c8df90f5253e2c146db8c6b21fa348c4729057148632c49ce8faca30311948e351aba18e349478891af2366121c9c691ab112615348c0917917b635dc21e8efd1e0619847b58ee728224ddc1849491224d4dde6d18a1d1a5a30848f451af9802431c6928f1108264e343f190531dae37f44e891b1235e33cc5ec8bdb1aee10f477e8f030cc23dac7a794112772236427391730c5232bc9bb8da3182a2e047288b051d224c4c7a690fd1d723db29bbcc0119e634948638f1108264e343f190531dae2f647a793b911b237f427391730c5232bc9078cb1241a3dd44e891b1235e4ddca408c0119e634948638f1108264e343f190531dae2f647a793b911b237f427391730c5232bc5ed8d77087a3bf478186611ed650446c18da719923632a40d2651a4a2f6c6bb843d1dfa3c0c3308f6b28222e047848e51160a35647c38c9b290234fc41f8ffc982b2f145f25265a4ca419a6c6cb0517014e3669290c71e222f647a7938d08261b9c50e83471fbd4e368d993b9271a36346928c0119e6104c5ec8f4f218e139c9bb90b51b26305441f93350f5648746fe92fe982b104c6c690b51b4e4e346008d77087a3bf473e8f87182a39429bbcc0109ce23646798bdb1aee10f477e8f031c5611a427b9377107e3edc9da93eea6ef35dc21e8bd91e9e2f6c85185470fba3dd49bb921d1f5a375487e93351fe14e366c684131c762f647a793fb1b460d1c8474d8d9a4a3004679841317b2431c7888f4f1b0a36546d88ed7068e363471586e708d212148d993b911b2139c8b993990c5220fc657938d107e3494a088bdb1aee10f477e8f030cc23dac77391bf155e12ac8a08eef17923fda6c6cdb1068e431c6928f111dae36546c78d8d1b12361471b8c0119e6104c71d8bd91e9e3f7c71e93fb182e28748d984e7241a483c8b98629196245fc8b785eb055a25ec94f8cc902d60e4c8338bed235a47dc908838b219d45be582916ea2ff23648bf8cc9072641928bfcd2517b635dc21e8efd1e0619847b59411160a4ba473e88e51cee45fc82b83ad1e1224043cc908ca71b2f6c6bb843d1dfa3c0c7db93b527dd32be1d68ca51c8532c670c91c9238d39a67db93ee982b34948638d93182a2f7497f4c15994a33ac2098d2517b2350c8638f111dae0d1c6fe83ad1fbe30547518a1d0f7246cc273921ca3170adc65284b921d1414e5f89052982b2c142df8d2517b2350c1a390c71e223d3c71e93b91fbe46cc4e884872362419273ecd77087a3bf47c38e7ca16b42d460a906c99932dcc2df91489d9335c473d4eef9c3a34945ed8d77087a3bf478194111a7e4fbc6ac8eef1f6d4dde6ff89732439414e6d881e120a54c767c38e50a6eb382c7fc4fdd82b2425297dcef925f53a7677c8e9ca06b3be481a50f99df243e27c0cef91f013e1e77c8f86a6d33be49b453df9df24f7a981cef926053ea677c8fa8a5d33be497452e19df24b8267fcfdd19fd463677c918c96a33be45a851b3a36633fa662ccc519fd3c0e77c8f02a21b3be48864fab9df23eaa89ecef92279467e77c919e99a33be466851059df2441276bced719fd36e677c8db89d9f3be476751379df244da7a6cef91e993fc677c8ff0a793370c97b8083133e42b273eced922fd45ce679921c9ee33a4476c8ec4a6a32fa47ef54359b8a0434982521ba43644ea984c61b27612de63fc8ff6a29b431c692892325fd4e5e4c1906a977318a496950c39ca63fdc44b90c29e7b23448d5816517b248dc6d18fdf216a36bc1a38f829ddf3be45ed8d77087a3bf478186611ed63c2490993b0a187394c69f947f1fed45166e093d1155e451295acc9913d24ad25bbc285056e3a0c5aece5f16ad3ebe2b38eb0997b29748e2509f99e61b2c84f522182da33b416e8e929f432f647d08f4ea4273be45ed8d77087a3bf478186611ed63b647848e910c363bdc7a64f899df234945ed8d77087a3bf478186611ed6504472993031ab23bdc30d8f08a7632ff46cf91e2a3fb3be48ba8d2517b22f6c6bb843d1dfa3c0c3308f6b1e9e504469f8cc30e4e47f49d88f889feb05b46768c9f1a4a2f647a790c71d6a3a4c72192ff05ba3fd45cc533381424cca66fcdc919bd36466768ed11f2d41366788df920993e5e64d82dd25c63e5c8744cdf8f563a9462b8c5b2275515e0b69456a4eb317c3908de91b824dac93a4ba599e238048e053379df2081477a8b3f0a9632746928bd91e9e50448638ced293e4bfc7c48dfd27e9319e77c8c66a2ff3494a088d591ca634ba8b7cef91a4a50446308c6322dd4f3e1d692fe98cf318c630916e98d33be46348c6722dd3e864028fa09da32f647a780a31e3941c6692941110fa3b128e4cef90b2634945ec8f4f22ea3ed466a83ad124638cc70c8d77087a) (ReplayFast.packedGroup 6 0x35dc1ec8e2b071a23f427d82950af23c6c6a48bd71c962f646608f131a3a36cc7b08dad18124c8453d8ce9193e44a47148c1117c2364c16e85851f2e4b8c71983cb1fbe38e47cf4e29995a33a453d8bd911fa38ac1c68e4f1a9233047898d1d1b6615e47148d7707b22f6c6a7937319d229ec5ec88fd1c560e347278d4919823c4c68e8db30af213ec7148d7707b20bbc6d48d6d20de2df45fb81eb0b8e51a45d68b81082641b471c82dd0b0a445488b8eb51eea43bc50791d6a6e74dcc6c18d71160a48cc7738f6b0cc23b3c209906d1c72129c6ab8ddf1416476459d8cdf1d4a395c6e68c59218144a66bb83d917b2393c6a48cc11e2634746d98fbb193e38a4177826917b6353c8948c1124524b747738bdb1a9e360c6d4937127de48cc1e79310a45348a46b6906f16fa2fdc2e38fff05de39ea7ffcecf1f6e3ffc9ea8e911db23f2483c8b8f1c821b7c035942d226148a696e8ee717b6353c9f792331f6e35c476783cf26e144a69ad8d769ec33c6c77e843d17b238ac7278d4919823c4c68e8f151e8234dc9768e49272a327c6778dfd1b6638ac7278d4919823c4c6bb83d91a9e518471983ad216a364c6c18da91b4e368c69f8f1f1ab248cc784800d25ba4dc4716920d107e3d829b9cd4f1a7e35649b98bd91c9e35246608f131a3a36cc6bb82ef17b641bca348bf703d644a46bb82ef1cf544a676786611ed63c246d38bad87b22eb4118912920da129c9144b8197b63b3c3308f6b1ada35dc1348d4f17023c245828d591696394c7e49079171e390436f8585285951a66748a7b075a379c7cb542da85a3fda988cecf1f6d3eee6d1802917c14aa65ed82310826394476792a8a8c333bc46c90cf28c1439e9988ff6a5e32f5c7254d499a9235c46b692f09ceb29ec46c8fc11cea439a846ce1901063c6c27b9032a19f37f4273921c982f2f5c725516f91b233b464c8d4f0436390c63383489e5b2d246ac8e5322b53e9e67784e724193ade6ac84ab1d6d346614983152643392c7278cc117b2387c7898d3726423c52725cbd91c9634647a792ff17fe300c67b8cfb265952863c38e4b17b23d3c97f8cf719f62f5c70f8d18a42f365c1129216a28b315443b9144a56b4ad48d992471e8210f477e8c2718be2c147208d5916de2d3c13487e724d24a646668877294234fc6b591ed0bce49bca0383e716c22cd48258ef71dae4c545d08ff11e9a38ac86d943b1d96364c1528fa6a94321dc62a8b05169e3bf47818c27155e486490081a122fe43f47d6824d27d637b46f48fb7287545fe5828b4f22fd4ad69238f41087a309c5828d5918be39045b78b4f24d24a6466692b514d22d847d691ed21fa45fc69f52b5984e317c5828e4110fa1f9c5b78a1320962ea47508bc118aa49a49238f411ab2294495a8e3d225641ec8f68e2b1a7e52847fc8de9243248040d093eaa9432c145a7843d1dfa3c0ca5052b5960a2dbc9238f41184e317c720887d0fce49a45098ea11782412c5d492b5160a4a6421e8a5119e6118499b91191c3244ac5b0887f1c7a37fc6e290751e1e38ac69e52b59742380c62a8b4f087a3bf47818d5914a24ad47968c55160a2d3c9238f41087a3bf47818c271ab238ac47c916f1ad6305a8b7cefd160a2d3c88c935f1c320f9c5b08ef71dae3fc47a68cf11c0250ec72790ad1bce509428d93571eea4b8a796d12b23da305a95acc55160a4a645a78efd1e06309c6ac8df314a203cc1349075200221fc69f936526323fc47db90fd1dee50ec7d690630d0a405c6f689e91c364f4495a87b91e8644d490c8905005e3cb45ef913ca2ff3fc47a68c65287533366b98dc516c2446260bcd3f263252867f88fb721fa3bdca1d86851bda27a4a5053199ff24c629b2cc271ab234fc4cf851b1e8642c47fc8fb726ca50ea69ec13521594cde2308c55087a3bf46138b051ab235cc6b58d3f266e118421e8efd160a2d3c3428ded13d2319469e8ff10f723d0c87e8ef7120a3eb4a218dff182e41ea99bce511f0e1c846f49219240206843d593eb205638ac71e907a982f38f48b94d8d9a4a50447628c551ab2394c697846122b62dcc5ec8d4317b635dc21e8efd1e063d3c7028739112e36348618d6b0226305c6b58d8d16e62f646a18d77087a3bf47a78bdb0b262cfc0089337278239e47da938d1dee3d347488d891ca233348a48822982f40fc7b19273050a036c6b4868d06be305c0898d77087a3bf45ed8da5269a3f247f88a791ded305ea1d8fb71e4e368471bc50523d13626a488b56a66f453499b4d8d98a61ce467690c71a4a3c4470c83e71dae37f48e49039238a20dc1e1862911764b4c672548188ca390a80cd0fd160a35dc21e8efd218e34947888e190b7e00341f38ef71f5a3b5c8a6843119d2380480c4e6997b635dc21e8efd1e0637b46f38e68a923431c69293cea6ef35ac5b985bf229145e60418ba4a73b41b45f490669b7f2fcc6df51cb90aa472a66cc7211ff9335e6ff8ceb02da1b6c73b8eb52415316e8e389b2a27737f466f4fa79c0237246568ca11f4e002c3d58f431cca44ec8568c5b19ae33647518ea4996332748615305994e199c6e280db112e4c1273ecef71ca23d347484b9fa0ba2e7c8395053994e40aa93ccbd91e9e48dc6a19279229d43b655793ea991f0c149054b7b97b635dc21e8efd1e0619847b58ee716f5)))) (q (q (ReplayFast.packedGroup 6 0x33d47268d2526b63eb4a2f8cc51f8250143144e77993e3f0476e8fd6a8bf2f64a0892bd1a9e10f477e945f1f0e488c78a8d251a3a4e7c7268cf51c9233ac6a68e911e9a43f464f928107b235443308e772056374c7708d931bbe3eb47548aad272d3b866fa8c7f190637fc36d920d241e45c48c38f4715ce3b829cbcdb3272d39de5ec8c832822349468e939f1c9a33ac63f8c9f1bea002c8ce8eb50f56488c78a8cf51c92353495e8e911e9a43f494083d91a9e10f4213818d243a39dc6ff8e331f5a260c98e545f97b2517ca088d251a3a4e7c72692491ca615ac184818b237a3acc7568bd9282234746a692bd1d223d346a886611ed6353c21e8efd18fe320c965935506ee104c77b4ead986630c2a2fcbd92822349468e939f1c9a33ac6fa8d4d257a3a447a690fd193e4a046a886611ed62b3c6a7843d1dfa492463f8c811906517c71580a10dce260c77b8fad1bfe1b6c7569141228643dc72f8bd92492450487b816d19d64af494094111a3a35443308f6b1a4a2b3c6a7843d1dfa3bcc7c392232766395c7844e5f9862314c72f919d1e12482c5df92231f0d3bce6d18bc923cd3ab65ec82fb0db637fca088f1519ea39246fa92bd250234945678d4f087a3bf46a88661190a31fc7a48dc324463ab47c38d931bc647a43028ea8a7cb2f64a0892231e2a349468e939f1c9a33d47248d4d257a3a447a690fd25020f645288d4f087a3bf482e907b0a6a30747d68fdf1c66104c66b8ef6a8bf2f64a088d2514a24a0478a8d1d273e393467a8e492572327c9248c7f1906317c8dd945f17b2504468e8da9193e34941348c7f19064f946b99078a8bf45046e093e4a57b2f6464f9281282234746928a511e2a49247298c7f19063b6487b8ced237a4af4662939f1c9a33d42308e4928be2f64a088d251a3a4af4662939f1c9a3bcc6818f1519ea39246f98c7f19da327c6418c55227215cc039919d06ba3b649248e53237a317c9c290f7250229446428e0d18da4ae488480a122820d2c6f191d51fa93bce5ec94111e2a349468e92bd198a4e7c7268cf51c9211846418ced18fe327c6f98c55233a267c17b8ed92492394c8de9385250229445678d4f087a3534850920b1c1a37fc71292b91c561b9c4c18ef31fe2368c71b545fa8be450408980a125731b5c95c88f320f54af65ec8df318fe33b464f8c8318aa44e43148ed92492467462f90f721ea504468e8d2502e2333c9ca88d910ee3f049898e43221e4af4719920b09562abc6ea8c3122824abc6d48e51178e478a63dcc81190631ec63e828ea70b33b464f941124464e145ec941124463b6487b90f5193e347469292491ca64e7c72690a1237a3fe406d80a11862284c98a5385998a32b463f8c83107e315443b919d2402002c9c2531d868e3f7a790cdaf1e41397e3a585f91d62397c78050b5a1ea30c2940cbd9282234746a89281216a32a4655931d1f6e34cc72b8c30a16b2f649408d4f087a3bf4a0890b51f0e347478a91f919ea392450e8cc51c7a373285acbd92822347478a91f919ea392450e8cc51c7a42d46e6c83f2141395e6d394111a4a05c45e38be4a16b2f649408d4d1fe243f476c90f717b247e4a088d1d1e2a33d47248a1d198a139c46c8ceb1bea38f469283d91a9e10f49248c7f19063154850919d22e22abc9058349228236546ff8e431b523eb47198313216947e65ec94111a3a3c5463f8c831c9a2fec58c8e49198a33b464f91f91f814c766a7843d1dfa32a4652931ca3f318a46f98ec798aa44e26a9cd531d8e032c8fc51bd98be46f25bccc2516f2498a797cdc71942441a9fbc667194e4fda7ded2eb1e5e3ef2752cf4f16e635d45a58acf0b2639145f9948aa8473264a114f4f97b23d3a66dcbd919b5445e5fe8bc51eb53b8e5b88ee2a9472dc450990589a6b29a49004c2f985e34d498194a2a22b284c8254b81810642ca7a2cf4524c12eb676084b7213151a604191c4a6e71c848154b9d973a479a913d227223d38e66f8815921012e765ce91de9f3f406c6a24e29a14a05148534f7d912e29a4628940521622cfc28d8f7d21a944a62309172a0a7036c8294dad978e284c9a250af9ab2394c697529199364a4272dc2a51cb5424e6e087f90696424a961c74725853d9e1669052a5432dc443e8ee2a3631fe46e08c51194e40ac0058b3b1fb2357495091b0a4b333c43d88b3f040a3bd47e0916713f2433a669c2fb1ded3e769468cc1032e459a68ccce119d24bfa996c0a3032e4cb2855cde5025a420a626cc4d189244e27b0cefd087a2f5c7b090ab1c9e20fc64d8deb1a32392c6fc902b0f562cec77f8f9d210226546699321060a4efa727cbd71c9633045ec92591c9d42ae77e843d17ae3d845ff90ab264208ec43b8efd087a2f5c990846b1c9633c44e78f670c923ad462bcca9215149762c28c9b23ad50de33094371fed42ae77e843d17fe2f5c79f8e4aa153248c7214bff9dfa10f45eb8e4b17fe37f46778575060a483464d883f18aa4e1a5ffc83f17fe2f5c7b08efd087a4c8469b823b08d6326c854810d2156151c2c28f7523ad42a677e843d1e3642a45c48e3b1c9e2f6c6a78d4909ee0c4c767925d24c52ffe77e843d1ec22f5c5ec8e4b19822ffc7899381195223649c84c5d98ba315c857539190ee31549c850a994623ff473689cb21513d8677e843d1c9e) (q (ReplayFast.packedGroup 6 0x49529abd3571e9d3d467a88f4ea66b4cd47a753b9a7723d3a743cbd91d0d4e065ec93809e4f3c9c7a7533fa67e3d3a9cacbd9272939365ec8e4c9ed33da47a74e459c8a3d3a603cbd9180d3c565ec8f149eaf3d5c7a7512d97b244b27c1cbd91f05453e5ec914ea4af495c7a74fb59f6a3d3a68ecbd91a3950a69cd8c7f190650a2667cbd9199e32b49cd9199232a504478a8c7f190631bc06d8c9b233a454c679934a999f2f6466594111d0e37ac9c187ab193632b49cd8eb518fe333c6418ced233a109c0c693bf1f8644fa662d4111a4a1f9c750539ba73633147708ccb282234941348d4f087a49247298ccf190a374c6c98deb1be237946f78e9717b250446a7843d1dfa3c549248f8718524af45df8e489d2f3b6487b914118aa48048de846114d2443c74b93791fad32165ec8ccb282232146fb8cf308c2400c9054c85990a2f649cd8cc528223934667910f00160af46a7843d252a3b747eb90fd18f23eb27ebcbd9282249247298d4d1e9a3fc46998e911d96495476c8d971fae0c248de4c7998aa317c6f994111a4a31fc6408c83184e4d6c71e8ced05ba327c64b913904c215cc314846721de4c4c39c8c4aa83f4b9c7f84ceb9bee33cc273920aa7372f64a088c551be6332c9cd8c7f199e320c6758ced193e507c8874c859be6332c6428c7f18f133ae6fb830519d6482a770cee11a0a331464f8c7f190637cc6378ced283d34167708ccb1a0a32649408e3d05ba409c10d8ec1069233b4874528197b25044940800b1dc23b747068bbf1db242d46a68ff121fa341464c899f19a633d47268ccb1a9e10f46428c7f190637cc6368c6f221237ec7d688c526b22f0c95550b597b243dc87a941119ea39347068d2524aa3f5c6c292e6977f2f64a088d25159e353c21e8efd1aa219847548f871b2e49547eb91e9044a30ca682cbd900163b8476e8e0d1aa21984a088f6b1a4a2b3c6a7843d1dfa341487b8ed91e123e1c92a8bbe9a0b2f644cf92811dc2334c0058edd282233d47268e0d1a9a31fc6408c83184e43d46828bd92822354433092551fae365c6cf90b49a0b3fc487e8d05193e0b746768df318be31bc76a913922b23b9431484671c7a33b464f90ef26261cd46254d05999650446928d4f087a321463f935b1f5a37ec6f98c6d22113b765ec8ccb28223a1c9a84fd797b2332ca088d25159e479c8f48bc117923854618900305ba33b439c8fd71dba43ba669cbd9282238346658d25159e35443308c7f1906373c6c98def19a6495499591e723d243dc5e08bc91c2a43d46188ced1fae314c6824cd3999637c46f58d931baa374c70694111a4a09a46a7843d1dfa49247298d511a9a3e1c7f88fb71db243f476590f7228246f463885bb1d2e40047d68e2b14f2334c8564ee197b2332c7708deb282238349408f151c92364c6f78ccf221e37c49f28cc5257a0d740978c5f18de475483f8c9d199637c46f58d4f087a3bf4a088d252492394c6a88c8119063e1c7db8ed927de3b2c8de86d70dee16ec8278e0328a215cc14752bda82234945678d510cc24d3495e90b59d5239429f2cccb1bee0a4c6388cf324153b866658ccf221e37dc6fa8c8518fe31b4884531d8ce6326c8ec52bd97b250446928acf24aa18148f45281857a332c6428c7f199e379494a910f1bea37dc6369108a52b332c3b7929499972f646a88661282234945678d4f087a3bf478a8c851996320468e9281257a4c747068ee11f0e368c8f48e1527ca331485a932b1aa62f64a0893e5198a4e5464f92bd1a9e10f477e8ee11f0e34746d1931d1c1a3494567928119da236475a90ef1c6a390c8cc91e91c2a35347488f4d21fa354433088591e2a3204641932b0bf239dc14792d11dee39247018f6d044e308432e905e9aa739dc15e877f1c9218147548de11aa542d65ec93e5198a50446928acf1a3a4a0498e8e0d257a353c21e8efd1dc23e1c77990f7095642d29f2cbd92822349468e92bd1a9e10f477e8ee11f0e368c98e8e0d159e4a049cf8e4d1a9a3a447a690fd07b247a478a8cf51c92307c9cb8fad1bfe354433086051d5214146fa8ced193e49247298c8518fe320c6368c6f237a46749958de122113b8698e8ee1107e3312770cbd928223c546928d1d273e393467a8e4919da488c98e8e0d1a9a4af47488f4d21fa327c9408a511a9e10f463680db1dc23eb44c193e52572284c756545f9bbe4a4298ed31d28be21dc662531da8be331446c8bd9257a353c21e8efd28224c747c3945f198a4e5464f8d170a8e31549c34d1797b24af46a7843d1dfa504498e8f8728be33149ca8c9f1e2a345c5ec8d4f1a9a504495e8e911e9a43f4a2f8cc5272a428c87284fb184638ac21e8efd263a3e1c64f92811a3a34941ec8bfb0e3e39347ef8ceb1c66390c1a493bd0c51345e7248d1723ae002c75a8fc0a63b2f64a08945f198a4e5464f8f15263a39245fd8e4d09ce236463d8bd928be3314a088d1d1a4a3c5498e8e4911b22fec72684e719d6368c9ca8c9f25020f6490e8d9520d6192475a8e431c660d1c9cc506b97b2517c66294111a3a349478a931d1c9223645fd8e4d09ce368c9ca8d4d257a3a447a690fd25020f646a790a321ca38ac27d906b0e3e308a63dc5a50fba18a463d931326c531ee2b987dd18f6439298ecbd91a9e10f46a69411257a3a447a690fd2502) (ReplayFast.packedGroup 6 0x336282dcc531956225c81f4fa9999e3ea40b6914d160a2dcc6ba8ec117b635dc21e8efd1e0619847b590c71a4a3c4494f8593193e416c7fa87b702da45345e392112356431c6928f11160a44746a791b3178e2dcc5ed816b20262ff4892924f13623fc475090cd203235bc8a451ab97ca364c5ed8d77087a3bf478190c71a4a3c442c98da71b3e36947da8f871f6e3e8476c93ef20e246ac8d95211960a2f1c88e8b731aea4a7c82c8b350bd6493c5f28d7f1b06484282dd05b1f0e36ac7ca8bc928a63ebc7848d591a7e47f47da93fb1de639cc752948b23662f646678d591ca62c1460090c71a4a3c445f88ed71bfa17ac5de8bbb17b635dc21e8efd1e06327c7628c5508c21b5c9168ff121fa36346588ff71d422c0c7f9947929120c6c6b98d6b1f5a4cdc9b28d3f05f626ec8564e73a77239caa29cccf160a3e545ed8d77087a3bf478186611ed63b9c27692631d8a46b69e98f089a9f35dc21e8efd20e242fc6a75211a35a4842927c5eb166a2dcc6ba929f02d6514c9274fa982da45345828f7519da431c6928f111da232a47218eb51f5244745e38d51178e44748638d251e22164c6c98deb1f6a08c48f194871c1a20fc78e5487801605c491b948702e2431c6928f110b2605ac4e68f571f064974374846b1f6a36fc8d94d51a70635447068f1c9f532f6c760914d1952416c7488f4d21fa317c70e8fa9199e45347688ca919da05b472182411cde26cc79483491cd645a47608629160a35ac5ed8d77087a3bf478186611ed6431c62a8f5f1ec63c246ac8e531fee39042f38fcb1c4204ac6888c5516e635dc21e948922923eb470c8a69226534462908b0320953f2e7b6813905521aac87085e9200e30ec53b858519b63cfc5ef8faa9f5332a47688e1719da35dc21e8efd218e3ea477b8fcb229a05b47108e43069218a41208eb51eea344462a913308c231c492e910e9f97333c6548ed117b635dc21e8efd1e0619847b590fd1dee3db48a6816d02723f2c1a489b304823ca46888fed200e22dc2b393929f5345fc7d44f1da94646ca892d28b1722357a99acccf1ab232a4768933523b24dd463b8d3f25163902a2cc47f034e29da82dce511f5f1a147d74d11999e31546548ed117b635dc21e8efd1e0619847b590c70d960dec7d593871a223c247fc5157960a36b488e8ff6a45b0c24890cb7b253e48dc793912114e217ac5c8922d22ae1b5c282905b28b24792890cf271b562dcc6ba929f291647942828b91224148b60b2812520b630848f2512196e635d45bd929f246e455c890922d224932c66678c5f1aee10f477e8f871f023b646ac8e4120e2044c6588ff6a81b118462a902b186a50343d54ff5a29a3fd261accf318aa118461a5487980233cc005948718163c72a43d3831baa11849054cc5999e4b8406d800b26d542be66790aea06b333c77e903521fa3bdc7d68ccf05f63312912c59322963ed276aced51dca33ec67b8685194237cc6e3922518de521c9218c37293948966508dc727c53b566708ce7194237cc6e38c551da94f8e6708ce71b8a37cc62a8a6927c5442e6508de71b8e442c667868519423b949128ca11bce37cc6e387b91e86002c72e931d227e31548ed5225a4864a8c61b8b1d144652747d5510b87ae4a8c58e8a23221637cc6738ce118aa3b52885cccf079639746308df3221a4bfc8cf8e87221e4e0c9488df718da489488551bd97ae392a98ecf43001637cc339931d18da4e0a72ec6e925c54c767a1800b0f7237dc98e82a5243545ae72e916a998b4b845348dc5290534ce567826912f247a45d1907696bb328c5ae8f62a48b367c5e28be49863373c8e75107993e371c2fc874b220e3ac440f903ea1431e6430d91f6989735ac0899406984f3d0ca0d53f3999e179c76252179792485a86ccd7116de436299fd33f1ff936b66d68ff6a3f7061c62a8dc128823ee443b91fb27e546566f491949ecf37a47b351958e424982961cccf1ab2394c6e092c31a5d2fee64f8ecc99072abc62a9202985f333c6174c81999e4a64893529b88260f640798a431b6613dc9ce50278826369c3cc91f6a0632c14630922f18c640c26a6cccf1b462f245ce8b74a493333c6334d4f9f0e3b62a08cccf19c233bc8cf4c8f801635446ea883f24ba443c6778c8e9aa3002c41f93829c8b33dc67d8e491c8933768d98cff19823c428b9c37b22e5469666783531be224141cb91a5269233748cf5021a04245aa665ccf51c994e6e67687391c8550a677b8f4c999f333ca14939b1d6a3d0c6658d510cc250447b58d250fce353c21e92491a9a400c813929b199e367c5e294111996400c64f939b233234945678f151902320c5fd939b1d6a50446659003262650a48ca8c2718be312a5fdc28f08ce385468a91dd1c9238345fd90a11c994a6e784929b21ee3d3498990f521fa30c47b68bc916e249140959058999f50a4667939b1d6a3d0c66594111a9e10f477e92491ca635446a68f871fe23edc76c90fd1a6630c45b89003204e4c4c7288f6d178e04ac66291bca853314c9cd8eb51996504478a8c9d285239345fd8e4918fe324c8018739263d31fe6298c9d273631fc6418ced23394cb69968f4e9a9335247a74e1f9c3e3d3a5eccbd91a85400e5ec9002a7f74fec7a74f1d9e3a3d3a949cbd925254c069808f4ea8d751ac7a7525597b2))) (q (ReplayFast.packedGroup 6 0x35dc21e8efd1db23a4493c94289e5b3cb4691914d17b635dc21e8efd1da23d3493c8ef69da3333c6ac8e53215e456c8a68ed1218e349478893b923662f6c6bb843d1dfa452c64f8f27069233b4a1d949124f23a4c77b92ff1a163fc473f8f571fee41c45e49120a2b7333c2c9914d1f423ed47688e3d218e349478893b9236635dc21e8efd17b605b439c915b199e1ce40b68593229a3e847da8ed11c7a431c6928f11277246cc5ed8d77087a3bf478186611ed63b9c8df90f51e9a3edc77b922508261b9c2df8f3d160a3534818515ba7aa3a447fb8ed920e2456c6ba92b1229a3e848638d251e224ee48d985bf24494ac677b8ff11b56368c5e492b123cd453664f914d17fa431c6928f11277246cc8a58d77087a3bf45ed949122ea39f28a5d0c71a4a3c448a591b327734ee4793834919da431c6928fc119b6139c6c8514b9e4e0d246768d77087a3bf45ed914b193e45345fe91751dee3d346db8e910e723b648778d8d05ba336a6dbcccf17b636dc7a693031d223fdc76c911ca2eb45d48638d251e2248940f091c91dad2ff664f8f27069233b48638d251c8643a433682dd19b6364697f8dfd241944765e3907122394536793834919da45340b68e42a23b4474a51514b999e164c7d08fb51da235dc21e8efd17b649e48a585931f423ed411891d2a2973fc47c08ef722b616fc8a55279993e3c9c1a48ced218e34948a6922119b64bfc68186cb23814ac62a292b1224249e2958c54502ca4a7c9584f27999e319c6678ec117b635dc21e8efd1e0619847b58ee7237e3c9c6c88bfd193e36246678bdb1aee10f477e8f0317fa327c7938e6b1d82416c91b8bdb1aee10f477e8f030cc23dac8d652379ab2394c7fb9237292237b47515237a8763d3477b92371f6e3b449bb4d899a7e4fbc8a08d591e9a3c2477b8d8929223a8c7fb8e69246f2c145b98d75253e48dc6d5945317923ccc3b687d7160651e490f91771b0640548028bf3229d2ff66c88f27160a39ac5fe8d831ade35c4858905b1f123b4465493769f13333c7088d77087a3bf47c48d77087a3bf45e3911d26123bdc30d8bf51abe478a984d11d178e35dc21e90c71a4a3c445ed8ff1261242fc8d993b925764ed27c4cff71f023e249d850b1999e2c146b88d731c222f6c6bb843d1dfa3c0c3308f6b1dce46fc69f93ef2282498c6ac8f4d18aa3b6487e8fad14d242c477790c71a4a3c4406d883f22ae46ca777cf87178a3bba5fecccf1b223c9c5828f751cd62f6c6bb843d1dfa3c0c3308f6b1dce46fc5fe8ed119524ddc8a093350e723fd299acd77087a3bf45ed93351e9a3bdc2df861b199205ac1c99124a66b333c9ea8e9127de3fdc76c8de926692ff66678b0517fa2dcc5ed8d77087a3bf47818ff11f6e3e0477b93ef0b7e186c8a4816b0726416c89253779eea37a49b951259fee0ab45e3905517da47d282dc7390ff2416a6c8cd91218e34945ee92fe9b233b047938b051ad62f6c6bb843d1dfa3c0c2c98d91224a333c5828bdb1aee10f477e8f030cc23dac2c98e5326063e046ac8ef717fa3b649bb8c9f1e121f8ca4892a325f23ed49fd8ea9082648fa892d1251f2a3fc47c38fb71dee3b649bb93f3193e05ac4118d691f7e50ec75192a31b263ed42349078a24b36448638d251e223c9c5828e6b17b635dc21e8efd1fee314c655873924e64494760949116ad44968928bfd287612ac7a691b322aa3bda892cd77087a3bf48638d251e222f6c7f88ef7095646cc8aac48722a936467938ec11b22333c6548d25160a35dc21e8efd218e3c445ed8e2311b21ce48d991551dee3d349818e911fee3b649f98d6928ce44926c8cccf19523b448638d251e223b5c7938b051d8233b46bb843d1dfa2f6c6c890c71a4a3c4476b8b0517b635dc21e8efd1e0619847b585931db23a447a68ef70b7e4ddc0b58393242638cc1d691751e123ed46d2846924c9484e5828d77087a3bf45ed8ed91d223d3477b9377072605ac2df8ca91da2431c6928f111dae33b478186611ed6519c7218f0924263ad46d28c8f24ca29e48d94d919ab2394c7fa8ff727e635a4a338e431d6a323c8d98a1322aa3bdc7a69125a87644947df51558b7e4ddc53c839322aa41926b4d0c71a4a3c4476b8d6b16e635dc21e8efd17b6164c1d6917523923ed46b491491b521a340b58fbf287641e47a684691ded3fd66548e6b18a6036c9394f27999e3b046768bdb1aee10f477e8f030cc23dac8638d251e2245340b68f271ca6356476c8c9f1fea3ebc7848bfd1f0e3b4472186291b22333c0b68bdb1aee10f477e8f030cc23dac7938e531ab2327c8a68ced1db22c147358fa91ce633646b58ec11f5e3c245fe8f871da2390c4d98f29048236947fa899f05ee4c0c70e8b7322d2431c6928f1117ba0f9c7d58d6909722c44346945926d23f2471593911fda46cc1bd82fb1c4a50826c8ced70d963cfc8e2910f1baa36425fecbfd24893d466298f629e4f39ac7d4816d1fee314c6558f6299b3333c0b68bdb1aee10f477e8f030cc23dac77391bf22823fdc6298cab1ec539ce6678fa902da2c147ba8e6b1d822f6c6bb843d1dfa3c0c3308f6b1dce431c6928f11030e39cc8d9905b1fee394c6ac8ed9193e4f4c6128cd917b635dc21e8efd1e0619847b58f090b2636ac7938f51178a0c24916932b17b23a9266ccf871da2) (q (ReplayFast.packedGroup 6 0x36cc92b51c3999e2e246124d87924633b436591c50c523bf421e8bdd02da361c94f938d1a4e248c9fa83c319ca33b436591c50c52039441b8b99133e470c77e843d02da38f467a8c09100a27e46838e4f25d622ec3048c8d1d2638d479c8ccf02da0d1c64f92d31d2633946938e35117621d46248bd11c56260c5fc8f1b18ba2d425e8cf2d253e4e343048fdf20e62f8c51e90449e73392479c8bd117aa2e348228e2b1c3642426c3d3211a16327c7494fbb9e5a1b9c2098fde9b5f3cb46d78fba9e333ac46239006a8db19847b58c029da732941d683491d821a14758508f9e5a3f7c8478e2b1b2a3b4a601cccf1d8a3b9c7848c251fee300c5ee92f0980739fc7254f01998246f27a2c9e91bda3d14a1f4ba59eae431c94f8e3d14262c145b78bdb24124df49cf91a9174a3c046019247171a3b647158e91265a3edc96e8f871d9e3b9c78d816d24da51b40c38c4f1e322fc47254f019eae431c6678b051c7a2e949cf937d24122f6c7a08d3725da341c6818f011e722f1c72481971b0e4b7479b8f57253e2c149be8a1317b621f495c86d71a5a38ac3c191091e063b3c77e8f1b030e05b417d8e8f1e0e267c4549328a2133edc884943a9e6f3b1476c8f091d223e1c9e98fb71e361ee479b8ece9b0f3d5c667929f1e022f1c5e48d031a0e33d467b8e3d160a284c5ed8197100a4b747278ee726fa46a4931926d27de34fc43e8f131f6e356478a8f031e12392478d92b90dae34b46e28ecf02da0beca4185f91e2e2fe25d2d0c71e5a4d7c3738d8f1b062f828d4d14d1ad646a2780cccf1c7a3c040cb88051c9e482496e8ee7174a3d5c6678b051c7a3c040cb8ec5100a393c9048ed91f0e4df478d8e911f6e51b48638f01160a2e445098b6f169a2d2c88c8d871c622fc48308c4f244d2e9693189ed2772528aa36cb0517b616fc1f38ecf1c96061c0b689bb1e3138c67ab8b05032e38f44028e4f24124df4718946d1c953c069dc8a13160a2dbc750546d99ea381462f946d1db23c047c383ad1e36020c97b8ba5025e34d476093d320fd51b666793b9218e2c146ac8ec528da333c9dc929f22b6381471e92471ab23b14859920326d6394c7068aaf1812340c9758f391b5a392495c8e2b2212394481b8efd1f0e14145e491e4a8db34fc96491ec9e033e8471e89f925d62014727920925ba3c245e38da717c948268ad856b1de544267ac8ded13d2371c6e08c611be6241488490a50e8e48227accf4327a540de9dc929f199e456c9018aaf25d6491c9b58c091e72392471e8e0d1d8a4ae436b8d591ca60d2c7fb903701ee38ac8578dad1a0642cc6e0846117b650ec72888051c9e3bcc3c186e71f0e3edc7838f1b1d9e22a40c382fb290605b49945203999e491c9b5846118aa37049009203240e48640d08f591be2393c6f68fd91c7a42cc6048f391c92356472990af13f24bac7808ccf1eae4ee494f915b215e2c149be8ec50dae35647298bdb1c0a21f45098dad1a5a3bcca1d8e511f6e3e1ca368ece9e033fdc3fc8f00a8db4ebc78d4f59999e4a7c71e8ec5215e491c9b58c091e7239246ac8e5327d638ac7ac87f928da3fda7accccf26d6340c6e08df519ee42bc7ac908b1bba37245ef8faaa8db27e4a3650b3a48e4dac7a08cf71e2237a439090b2a8db4bac43e92b8a16732a4911940ca6d72f5c990547b999e42bc3fc947b0e4237a48d88e051ab237047058c9b235e225c86187b100223f646838ee51aba443c7868c43293951be9dc90c716e63fdca3790e2a30f333c9dc87211a6a4b846e28a6918aa480c7a391871bd250140d093eb03323cac5c0936b1ab2394c762824d19fe385c859922508ca51b46d6917e970338045c04dff9a3a37fc70093571dae3e3667d8f10a6d7392c713cccf218e3cb43908d3525c22c145a7843d1dfa3c0c3308ed918aa37145349203230e37a4a0281a127d606647958e2b1e8e1eac7138e911e9a4e0c9b590fd1f1a38f47548c23260e359c9495225999e4a7c9dc90fd1a5e37a45348dc518aa1c849018f47230e34d4a0281a127d6066479590b308ca51b47fb8083049a38ac3d58e271d8a2f5c7258cff087a308c43e8a1309ca3e3483d8bf51c7a2f049b95111999e4a7c6ac8d3f1b82394c7fc8ec51bd631549b9931926ee50340058b3b1c5a21dc33691111fb23574660927327d646f49468ff71c56017443e8a1320ea13946115121a18e2c140068e1924de43f477e8fad1dee37ec9824d3598aa371469a5305999e431c6ac8e53248e3b146e28a69260a520c8c78ff6a0e345346b58da521b552466678c551be6405c9ef514b929a3c1a763cced1d8d4dc66b89370a83f37e43c393f4990f29dc64386e4a25b3c5472ecccb1c9148ae863800b175e48ac89c8cf3221e302c72e941f22593b466678c6318c244da627d175189d50a666790c727aa4fbc8f68ff6a4f3431c6678b051ab234fc6b591189e5b0f64863529f94a2431a5bdc6bf218d3d5e17790c6a71b21648635175899a431a6bbc0f3218d456e56790c69f6b1cf48634fa182e2431a8a6c269218d4ee63f390c69e4f152c7a84d25999e35648578eb71ca649cc7fb50c7a18e3494788859319da3c9c1a48c9f277246cc8a68fa11f6a456c6bb9175271a3a4c6858f569aef333c5ed8d77087a3bf478186611ed63b9c8df90f516f64a7c796914d17b6) (ReplayFast.packedGroup 6 0x3dde7ab8f76a0f74a7c83d5001a29a400283cd14d20f141de8a69076a0eb4a7c83a5073a53e41ca837cf5720dd40ce7ab9032a0db3cb483650699aee41a2833cd7720cd41966bb9064a0c735dc831538da71a417a82ed29f20b941669dc9058a0af35dc82b50559aee4152825d3b92095411e9c69046a08b4e348224eb99aee3ae26b0cf57169e3c0c7678f1b1ac235c41e78d3718223e2a677ccef227550ce8e19432a2772f5c72554118016504489d517f99c60b748894f2b805a3cac75183571baa47125bbc89716ed3cae2b38f1897033cac5c04f4d9eae36146c18f76985f431c6d3929aa1f31e1c826534991f64d227f8cfb72875445e7968db309ee104c83652a1a7724a8286ad0fd1c6b38d462990d522b6445c70a8e351fe243e46178b4f1e9a45fc44b8e0d23ba2f14a48943aa1ab43548ad8ccf1c6a314c88b8e151fe243e46178b4f1e9a45fc44b902d1c2643e45a78f4d185e3fc471a8d15050a50ec5e28e992805345671a8c5321f2445c7f88c2f169e3d3444b8e17193a43443d8820522ba3bd468a8b9325ae3a4476c4d15a3aa343c68a8fdb27de51fc027866d21dd40b68ee8bc5287640b46e7901727bd445e8638ccf222e38d47f890f9185e2d3c7a6917f29362ebc6738c8b1912225c6ba8dab193a2dcc9ae8e0d1d0250ec5e2912317e629c418585eb1db64fbc3fc90d1040a3bd439c93a1199e1ce47068c9d112e1fe486882051dea00446ae87b1203e15847158ddb22ca38bc93d92591f823a7c680527ba53e49ec3028773225a41cc8d953a1a74249ee8ad8fa1178a477c71e8e43076e49ea740ce0d19123a047ed93eea6bb333c7f890f91c6a30bc5a78f4d22fe526c5d7911719ce4d746078bc527be50ea607d15b218e2dcc6ba8b4d169636ac891900523ce47746078225180e2e4488f51179c6a3fc487c8c2f169e3d348bf949b19123274765911721aa47849f78e0f28763a1439c93ba9c1f3e8470751e1869638d286acfa121f238d47f88c2f169e3d3488b8ecb112e327486880111cf2435487c8c2f28aa38d286ad3ef1d0a50ec707cbc51eb53a166f08e849fb7333c4bc8ec51d223b62a4dd49b1c6a43e46178897169e3d347ed91b31c1e0d9486a4e0f9f423fc487c8c2f169e3d34707868528762f148f04ddb9baa376a86acc9d1c0a0a3c6298ee50f623a646924fdb9f42456c7ed8e3521f230bc44b8b4f1e9a3fc464e8c530e7243547d08897193a383c3428c3b28763a0c5e290090f623fac7198ee51ed2408ca3290031e2143561478ee50f623a0c86a82850ff23834a1d93ef20e22f149868a67275944b6722912d1e21500e3fc93ef25ae35aca014fdb9c6a43e46178897169e3d347f88c9d1d960e841478ee50f623a0c88bcfa1050a1fe4a1d93ef178a3d6aa2ac7f9235e3704a2a8010a93743e45a78f4d185e3fc471a949b1b42367c9f790fb2875526e71a8ff121f22d3c7a68c2f1be6333c44b8c9d293650ec5e28f5d1d223b647629117044a4fbc76591af07423f6a8bfcda11b3e4fbc87d943a9ebb456c7ae5117a936445ca1d4ff1a1f22d3c7f890c7199e453471a8c5321f22dcc6178897169e3d3464e940f01b650ec8bf93ef1ad63b6c6d28e191d223b647628fc91c563fa4780843d0e7243543d88b3f00223b94a028f29293a2d846238c3b212d3fa687c8e35185e036c6298c9d1fd23f6439c92729fd34c0c0cb80a3221d4c0e005938324ba375461a910ea2ff51ec7488ed89c6b38d487c8b4f22fe333c87c93031fee3fa45a78f4d1ee2456c66793b9218e3fa487c93031fee2f246d58b6f169e3d346178d751c6a371c64c93d30f72317c6f98c552832333c9dc90f9185e38d49e98b4f1e9a4c0c7fb8b6f1fd22f2479987b918be37cc6e38c9918aa476c34291451d820d246d19049291a4144771812b25d646cc21e8f111ed2400c10d93caa0934ee48ad8ccf218e3d5c6d18d831b0a43e46178e3527a63d0c6ba8b4f1e9a4c0c7fb8b6f1fd22f2479987b9209238ac6f98dc7193231548ed8685228a37b46d58b4b1c164d748f28d7f0e4e056479a8e911db23b147d1922b27723d5c94f85eb14e241447de8ba920e948ae8918baf245644e48d98fbd19e63c446088e4ca8334774a4690510bd6448c5d794189ee350ec67e8f70a2ff3fc4390917ea093333c87c8c2f1c6a4f4c7a1890513d237b49818ff717923fa462f8ccf22b643e45a78f4d185e370485287471d96365c9d091dc9aff456c8ee91e51b463da48d983a90bea495aa54d2231c85466665792fe9fd3333c70690f926063fdc5a78f4d22fe3fc42768ec51d223b628bfd0f9185e38d470b917f199e43e49818b4f1e9a30bc71a8e911fd23b640d3946f1c813fa69dc90c71bd2326c7f4800b23323fdc5e38b6f1aea52a46bf8d831b3244647658b3506160e8482491231c065212a54cfa11f8a3fda71acccf2772453486390f9169e30bc9818e351e9a3fdca1d93ef285232646b58e911db24fcca548ccf21f22d3c7a68e911db22e4c76254a99c82501c9348ecb07ce2cd47f88de12096442c5d090db1b524a4c7b48e5b1dae00b495a50f9a1f23b9c9ea94a89c6b3e846678b4f26063d347fb8fbf27dd4f5666791bf27aa43d46988f4c9f1b333c6f88def1e3e498a7b4cd1d1ed234746048f8d26ad3da67b48cf71e2133d67ab8f8b1eee))))) (q (q (q (ReplayFast.packedGroup 6 0x3dac3308f0317fe433c7278d1527393f6e75a8fdaa19f392c6748cc71eae526c6fc8f97264245cc6a0c9150b924204841888b1edd45ce8b991c497ff2ffc7258ce917b63a049c88f091ed619847818f571a2a4a4400587ab1d6a4c4c6938d411c4614448674bff9c9e523e7258df929363d5c65492911eea5202867cf9925d6433c9904db9854a1aaca2d539d8b7e104c9af8d8f2739345677e8e1d1a294e467ab8ca91c3a2f6c9c88f6b0cc23c0c77e8db925b2392c30d85bf26be360c8fb9265076e2fb47158d5720aa377c7118487291e4bac7278bff00463c1a6dcd3911eae32a46568b051b72364c6d38d991c9e355c94893b9227536e69c88f570c3642846dc800b23ee0edc6ab8ddf25214ee66748e86a90333a41a4948123814e467739391277248cc6d291b11c9e2c1463592351d3646fc87a8f57195232b496a8fbf19d23a1c8298f9ea7733b9c9c88b0518d63a6c8df90f51eae32a465693b91b0a369c727933f0e1649f299fce4b19d23a1c99f8f671dd238347cf92eb14262dc45e39058a7733d5c77391bf21ea4e445828c6b0c362c147da90a1178e36e47cf800b1ecd4e467ab8ca90c3616fc9af8d8323ee49945f68e2b20aa388c243939125d53a6e8df8f571952364c6f58de91c9e20948d892332282478c5e391f71fee2fb42df873920aa419c2438e2b27224baa8d8c82508d247dc9328bed09b641a268ac0230dce3c1c5ff92ea9f3f318c6308f9e9d0f37e466f4e819e02491c7898e811c9e3a1c82f90af160a524469f8de924e216fc5b98e531952526c9bb83492952388c68a8f01248e3c4c7278e8726ea37a48d890ae9a2b3fdc7098b7b178e345474d8e35218e4ee46678d77160a2dcc7628d591ca63fe469f91b11fee4a640c38dc118aa3a845e08fb126324ddc0058b3b14d2013c33683491aba3c6c9f58ef71c564f0a74dcccf215e38ec9498deb18aa35647fc8d3f2056370498c800b1676013c3368f431aba3c346218e9b21fa3e648884d15a2224352740d05f215e2c14a488d3f26ea394c9238e811a2a388c1568ff719561fe48b58f669a2b491c8578b051d02104c82f94911a7e4dd458294911a7e37a42df8ca91ffa002c59d8d5d20ca38ac68a505788261b9c9cf9057225a2fa49d0ca1d1fbd3a0678092231e254d767678660991735c46455151a1b252448a84c898cc23dac7734c8b89623e2aa4dc59922754f7e4028889264152862cc904d0c52528277dc13925a63bec80353ef9ae236cc8374cbd9c0232f27edd3131a4d500e491913a9eaf3c0491181970146387c789529f87ce3c8a615c9e91856485e1d6913a9ff7065c051913ea5e300b497854259c9650947275245a00a44b28a6cb050ace2d3c76786611ed63b9c4f48285285245342b391dd1dfa10f47808b05050a2d3c76786611ed63b9c4f492451e26379c5a98f1b14d233b4911913b075a380497b8f971ff545367db8b73259b2c148df89e9169a44646c18d6b259a51dc9314ffba416443aa2bc82928ad5286676816d2942390a6dccb0500da3fec6dc5245a4da470c8168ff69a6734cc8634fa19f424912850cfa12141312e8a68c4aa2b7456c90b50d9a1b2431a6d6d3b91b59320664090c6a5374a6c86350279f42409a932cfa11aee499295cd29f25712e7e94f8b9e9de7456c779508d9eae4232764cf571d912e768ad8b9ca72f3cb49cb4eb7999e3ada876cccf21d93b8e9dc8ee2a3c73e848f15445a88a431a60acfa118292de66678b789e433c848635115a7724452a51d3b929454e767968d7727393a666678ec49847308c86a4c69999e31a268acccf27d5319e6678c6698d7333c63553339e5a4cca5bacccf16e9384e6678ec4a24f333c8934cc3999e330a895d29f2255527e71a918f218d418683090c6a467333c919535ba6b6431a76dcedb218d4df67ab937ca5b34b648634f239e46431a63acc75218d4dbe9b790c6a5f7333c97d4ef9999e3be4a4f5317999e4c5a6a0cd771a81438e87190c6a4fb49f48635477a2b64ee4a3b4fbf9f423efa925d24b218d49a693490c6a8d73d5ca355307a60e431aa13d14d284d42fe9dc90bea57f4ee495f4bf5a7722fd2816d1ed218d30966678c249e674ee47995407a29a501a9afd35f218d524693790c6a5934ee4964534da2b64d32974cccf25d14d169dc9344a657456c99552e7a5ce431a9cfd39f218d4b8666792e09eb73e847ad5339a29a4ce298ad315218d4c8e99190c6a4833cb4920518d999e46325a8cccf16a1446688c90c696a74a648635215a42a431a94ed29d218d3eb67d690d4a49b3d5c5e78bd31c5605649265005a2b6401291acccf246939066678e40a4bf2d4c92f510d999e44327d5cccf1f5544f6667913ca33f333c8cf4cd1999e3342882cccf2209403e80790c69b73333c6dc4f6d9eda43528eecef71c6944de6679136a0bf333c6ac51bf999e46fa931cccf24c53f268a68fc8a25f44bc8635123a246431a5bdd3b91d412f967d08be49f8b3e847e24be19e5a2f82812cf2d20493f368ad8fcc9fd73e847f550099f4240227c5cf571f15306694f8c18a1e72dec87950dba29a436a8fbcfa123ed47d67d091f4a3d3456c8f451e7a2b6479a8f2d15b23c93ed67d091e2a16f453485b51dfa2b6477a8bad1750add3c167da8f04a0233ed48084fdf9e5a3f7a843cfb5210d) (ReplayFast.packedGroup 6 0x4f4c3dc8ec123b635ec71e834919da4e248c591dd227a16fc82b83ad1b9e3da26bdd0af18be37045098e4110fa2c145b99115215e4f4c7a1890513d237b443e8b0517422e9c5d4912b20f644647158d7b1b0642943a38ecb210e2fac80854299a7e50a4a4891a9262a38648ee8f691c56159c6f7898b02da3cea6e7cdf929014a8643e8bc9253a4a848968ba7075247929a1c68518a64d0c6e782850d0a326497d8f269f2b3fc487b90f51a623c0c7ca8fb720be394c5c98d331b1e47747fb8e41215e2c1464c868527a23fc45c98d331b1e4774975843d215e2c143dc8f43025e3d1464c8dc71be631543dc91db215e37b42fc93e9227e427c9464f45a0fe4c8ca028faca7a34f44a118d3f1d9635ac2f39406a58737046f68c9918aa37cc6e390af160a4b0c9d78f452432486c7d68e2b1c5a36546b88f76a8d751ac6058cf49b1f34cc65292eb087a42bc582905f1ca63fdc86c8fad1c8233b4a48935f0b7e0ab469f8d8f1bda27a47ac943f1a6a3b047068349209614847b6839d25a638cc1d68f2319fd34ce8578b0520be43ec69f8d330d0a314465182851be64bec7934d33a922477297dcdc7167e476c97d4b9397263a62637c6cb1e553e567f88c5f20be394c8578f951c5631bc7158d3322ba322a637cff721f634ca7cad2eb087a417c72990af1f2a43ec7fb8bc922ba32646e390af1bda27a4a1f87b91be6417c7298e411e8a31bc8ed8bf5257e47748b18f6c9f2b417c72990af160a34fc7ca94911fee4774629854b0bf22d728aec4ed1c25322e71590af160a4bac21e8ef91f5a0034645905f1ca6384c87d8ff7179243648ee912d0e4e14146bf52d7a0be34fc4bc92d69a67417c69f8da1215e2c146b58fc925ad3fc662f8ff09df346cc9758e2b137605640cc91dd1ed2308c6d7841301b244b40de8fde9fe33fc487b90f5215e390482f8e531df23fdc6998bf523ba061c8ae8d311e0619846d690f721ea417c7298ef91fee34cc8578b051c8234c4781946f215e390482f8e531df23fdc5828d3325922dbc8718ff121ee43d4720905f1ca63be47fb90af1a662fd48ee87271be2061c8ae8dc11a623c0c3308e511f0e13b48ad92bf1d521d1c1d08f16a8df3da4867915f1f6e51bca1d4dad9b5a39447c384ed22b64afc7548de30e8e0e84a2091889b5b42bc582905f1ca63fdc5b78dad16f646cc7118aaf23f53c5e852890503420e5c78b8b5f209a426c7b68333087a3c0466851899fe242bc720905f1ca63be47fb8d3317ea47740c38dc1248e3d048d9843d23123db43938b5f2895457682f8e531df23fdc6998e4122ba3fc487b90f520be394c7208ef91fee34cc71990af1c4a39446988f030cc23e1c8ad8ea91bc6061c2009441231246cc64b8f68a2bb2fd48ee4e25a15e2c1482f8e5328dd34ce5e48bc71a65325e867905f1ca63fdc64b915f89da3bcc8028ef5805244b28c4d05f1ca63be47fb8e411b5a21f47288f87179235fc5d392a0992f3edc7da943a9b9337246788c969e171dec18f90d69dcb3c047894ef9a15e3fc477c8c9d112e382c702905f218621dc534804f0cda46bc3d88ee51e1600448c482051dea457c7128b3f08c20d2ca2a915d23aa44fc80e82dd21de22246878d091a1a41f46438a9f188e42ea80ecff1215e46bc59f8e0b193a381482f90c308c20d2ca2a87b11dca225c8ae91d5227e081477a80111aba39bc336837b009e13bc3fc8c51203a311462182dd190e43bc8708d0f227e33cc68391329a673e1c7284ef9a15e0d2c2a58e051c16417c64e8897235e430ca2a87b1167e0814230804f1dca457477a91d51df244fa7bbc00d1eed3fc687b90f51c82417c7298d311e0619848578b051a7e4a2c6b58ff11ca23e1c6d08979193a524444b91dd0cce152c79387b1167e08147728ef51a6643dc87a8d311e064a2c82f8e531a7e390464e90af160a52448ee8f2700223ca43d8915d1dca2cfc44b90a9215e3c9c1028ef500223ca43d88ee5167e225c82f8e530742527460686cb28ae497a854d0a9215e199c44b8b6b215e31147048b0528ca34547158b7329223b6c8ee8e192205519687b90f5215e2c146b58d311e0619847288f871d5225e4a0350a9a3aa497c3658c0c9a6741dc6998e090b7638f45b58ea90742527492f8cf12151475667d91d528c93036715854b215e199c88190990666248c89e4ff1a1ee43d46988f03251642bc582905f1a7e35ac7208da51f9242bc582949123ba42bc2a58b0516e63b6c70c8e2b193a225c8818f51188e0ccc3d880111dca3ca4a4e8fed12463eaa945d05f1a7e390472990af160a3fdc94592691fe1445e82f8e531fee42bc5828d3f27e640b459a904aa2073274333854b22063c9a68acd6b1b4a42da867cda71b463fc2740d13b17ba2ffe7258ce92722379c90b8f5719523e5c9908dfd290245cc7608f750c5247348ec802121d14e465eb8e4b19d2331c9c88f1f17fe48d47a08b0517b63a047848f6b0cc23c0c7ab8f01219e393c68a84132522355c6ce84a71fbe41b488b8c0d1afa365478d8d37225a1b6c60d920d1e0a40445b492e8a52333a46548cad1bbe4a443d58cdf282244fc66a8f96a19f2f5c6f590ce97ff2ffc6c1935ea19f523c8674bff9d024e447848bff1bd6393c5ed8f6b0cc23c0c68a939c97ff2ffc5ee913a97ff2f6c74093911e12)) (q (ReplayFast.packedGroup 6 0x33a490b9020a39742bc5828d6b1f92384a868c897193a43426e1d2471fe23bf421e8f411b863da47808f13215e526c80191cb0ff238a28e5d2471fe23bf421e8f4123964b546e18f69276a3bf421e949b215e2c14605936b27922d4c78d53b5a25a3c047899003293637e497590f721ea417c729926f1a624ed476790af1fee3f7494e8c9f1f6e5204a1d8ec127a538a61a593309b873fc477e843d248e4b548e592eb1e0242bc5828bcd26fa34dc78d8dc31c664f226e1cff1215e2c1477e843d23964bac9be8f1b1b86491c7a08f01179a44b41a38a1d16e6417c72990251fbe38ac3c18f0715b638a47f88efd087a472c97587831e0e42bc582937d1e36370c92392d51e022f3469b8dfd19de3d049768ded0db6020ca048135206e3c3a714ce291fe242bc5828efd087a472c975937d1e36370c9238f01179a34dc96a81a11cca43b2714d0a71c5238347fb9119222a384c5d4912aa793370c6fe86db25ee4f2417b899f03322e02876cdfd0db6020c85651cba4de43dc87a8d31276a3b3c9238ff11dfa10f47a0905f1ca6472c7fb90ed1b2637b46f88f691f8a3bca876d0ed1fe23bf421e8f01248e3c4c7a090f721ea417c72991cb1fee4e549378d31276a3b3c96a915d192e3fc477e843d1e02491c789939525aa3a8c8574c979c26325c8d28f689fbb3bf421e924725aa33a482f8e531fee42bc5828b731e823c047898fc521c62d4c6d38e191e363f747b4515d9fe23bf421e90af17922f1c7db943b1d47485c75150ed9fe23bf421e8f01248e3c4c7a0905f1ca6472c7fb939524de42bc71990ed1ed24b548ae8ea325522f2493790f721ea34c49da8ecf248e3fc477e843d1e82433c954915f1c253a8e6748ca51d463b0473c8349228e45fc6fe8fa6a2bb49bc9238ff11dfa10f47a08d931bda45749544ef3a8763edc8aecbc922ba3bcc8028ef4a1db491c7f88efd087a3c047899395234b0d4c6f88f01248e4b546fc9349234a43b43db51cb97ae42bc65591cb1fe23bf421e8f0124b2392a9dad2471fe23bf421e8f4120be394c8578b050b7e4ed47fb90571fe23bf421e905f1ca64ed47fb90c31c9642bc9238b051e023c4c8018b9502b23c6c6b89306a0af3da482b8eb725d5415e2439056972b42bc5ca87b71fb246ba861cefd087a2f7460b53b5a48e3fc477e843d24e242bc5828f411e023c4c86c82ad1e364ed45ee8c16a76b4d7c6c185bf1c96020c7ee8f6920ae4e749758e2b272a4ed27eece011be2400c2cc8fdc9d6f381475b8c9d215e225c3fc8e0b248e3bf421e8f41160a417c8d790c3286a004471683051e36357469b8d71079e3e2c71584f7212637c47b4526f9fe23bf421e926f2275320e43b8c82a25f4df478d4db597e236d4391912ea5173c045e680a1225a287495c526f9fe249bc9458efd087a12ac97590af0cce38349238f41160a417c2a58e1318e231b41a58d3f1ad63e5478d800d26fa14d408d8f691e9a3de483b875f22953e566788e0117323e52945ce131fe23bf421e926f0d9633c482f8e531fee05b49238f411e0242bc5828c7118da4a2c7b290af160a491c991949f1f2a3c6a7b2cd3f1eca2abc7b492eb174a2f349be8d371e923c6a937c16d24dd3d8e6288f62a4df491c7f88efd087a3d047808f13215e2c1482f8cf10d964a2c93790d3166a084484b8c550d9633c49238efd087a3d047808f1320be394c8578b05205a3fdca0f8c8d1e3637145348e011a6a51d48c8919b1e1635e284bcd3f275e3d9478d8f6926e24df471592eb212e31147dc50d38d96384c9238efd087a3d047808f13215e2c1482f90d31c56248c8038e1b027222a46938f0701224e345f390f3129a2e8469f9047275e1c9c51e884d26e23c6a9c6c0911c564e348228ba1173628f4879907501b24bac29b8f68a1a71b2c86990aea83f1b2c3c3941f200e081462090d6991b3da41899370a4df42bc5828357280a4c8c78d528b98be3fc482f8e53215e2c142b38667030e2d4c7fb8d3f25163c6c7008e35199e431c5348dc521ee43d476290af160a34c4923926f23da463c7678e192905434e4918feca1af435c64690d29f2b380452e9482a53f36c494f4ff19fe23e5482f8b6f236634fca14905f1fe23e545b791b31a7e491c7a0843d1ca642bc58293431fee40b47098e1907ce0034a4f8ed71f5a37145348e01290550a6a1491dca36746cc9238f41087a384482f8e53215e43ec7fb92b523ba42bc82f8e5321f63fdc62a8dc727a61ee464c8df323b6384c43e92c3222a458c2908f6c9f270bec0b68f92a56b42bc70e92b5218d2dbe7f890af0d0a32645b791dd215e2c1482f9145292234fa5b7cff1215e1a1464c92471f2a3d0421e905f1ca62c149a18ff716de451470991171a7e49e42f3949f17420f9c006899f20023b5c7d68e2b1b8a499a7cacff120be3e546bd90af160a373c7f890f721ea42bc2b38f95139e2c146b58d311e06417c72993151fe24d0c85753159fee492c9f9902d1d323edc70c8b35262a501c7158ecb0d0a17e46f08f3a9b9f52448ee4d7b9a7e42bc64c8685228950a6857949116094d0e44b9342a54345fc8744f959f2a3fc48578b0520be4a8487d8897268634fca4891dca5433fc487b90f5215e1a1462f8e41160a34c4781905f1ca63fdc50992a11f6e50a45098c9918aa37cc6e390af160a) (q (ReplayFast.packedGroup 6 0x13f49759267084239943ee92f29f1b526c7c690949bdf3dcc5ff939125ba48d47d08f1e97ff44ec5ee8bff1bde393c5ee921717b63dcc7b586611e064b746d1929b1e36520420986e709fa41a45f48fdea9034baca4089f914f64c82a40cca518b733a4700808318b63b326f7cca5163a37bc5ee93df290233a46fc8cbf17b63dcc7b586611e063bf497c9341238a386482f8ce917ba0b748f1505fa1d20d244d98eff210642044458e2b1e0e417c5a488e5160a418c243916f25d5417e0bd92e920c62d4c243905f1e3541968328be320c5478e8b99320a68318a49a08d40a90337e476094809ee7370c7b98ee7237e43d45828c6b170e348c47291e31c5647d476c91e3198638ac7b98ee7237e43d45828c6b170e348c91a88e5204e44ec6fc8ee51d022c74652900329023b0485f90271dce3dcc91a8ee520062c148b750bfa5d6121c99c90632466290c5b18f1b1f3e42fc7c351f59e12186c83451e39b863dcc7739235204e44ec6fc8ee523c6409c89d8df91dce3dcc91a91bf21ea2c146358b871a463b9485087990c36364c8fa8bc11bc9478e7848def194a37968019246a67346fc87a8b0518d62e1c99c8d22998738ac7b98ee7237e43d45828c6b170e348c81387cb02b24bac9199339a24e044c99c4f739b86409c7b98f09194a485ca488cc30b7e44ec5ee8df927be3794a40924717c63b0471592a322de4bac24390629bcb329490b8e4b27be37e4a4092471d8238ac951916f25d6121c8324f739db216fc74092d9260e392c6c18fa10c3637e45f28f7323ee49945e093df076e38ac7548de5248d409e6e18ed91c9e305c20990270b7e478c76c8ee7204e52448338e5328663b949d092eb0b7e2d34727936f0826305c8df90f5075a32949ca8b7526ce0ab486c8bf526be41945e48d731c563b345ff86291cca499c78d8d38a3c74e4478493071b4e478c6178d73273a2f148fb8e2b0dce3e1c5f58bed25d63c6c812905524ce38f41138fdb133d4d9e7cf8aaf26cd394e8df8b96a0cf3b64773902727424baca488b731c9e4dbc60b91bf20ce3b947298e2b00460eb465293951d46364c6f38ded2282328c7fb926328ee3e1c77e946110ee3c1c72093209ca7419c77293951d46364c9ce4ca38956328a833d49124da37b49808ea2a74316fc72784130dce121c83250279b86393c2098ee7237e43d47808b05246a31ac7a08b871a46409c78493a11dce329460b83ad246a3b949ca8b051d9a319c1a453a1a5d61b9c5e6912d068e4e825c3cb87224d41a683484db20cd417e3e592ea9c8308ec73a50af9b6613dc5f05273a38650cc91a92731fee492c86c926d1e3609346e29266a4e732746298365095649ca950cc9f0f723b0473c93c106924a8269fcbdb1e0619847b58ee7237d3c4e6788f011e26488c79f8f9726d551f678092f127ea3342923d49b19da4b6c84084650b92471489d4bad975a473a76cced91b87370c64d924728fa34fc6e18de9215e390482f8e5328f63fdc6e08e1310fa4dd461c90a71c56284c88a8ba91c15491e857947b1c82417c7298dc31a7e37a47fb8e1328fa37049ba9247232a3c347158adb1426382c36b830309ca308c7808f41216644b42c28bcd1e0e3db491e8f4e9c17370c69f8e4120be394ca3d8ff718aa3704709887d1c1641ec83a8e3d1c5a4c62a3ecdc31a7e37a48578b051c824dd40d083971cda4dcca3e9293255a50149b5843d26fa3eb2a3dcd3f28f6370a720cd3f1b86390486882051f3a39b47b350d19c82370c69f9375215e1fe462990d09c83370c69f92471c8210f47808f1325d64e04654937706923f046e18f01248e3c4c69f937519524e047fe87ab26d633bc182921d1bfa44ea720cefd1a7e417c7298ff718be37047208e0b1b8642bc582902d23ba43645fa8fad178248945eb8e0118aa29a467f8ca7263148969128e34a05b34fc8578dc326ea2c149d78b531f5951ae715946aa7e7314c39c92729f3b1ec46e18af301463e72653caf31b8534fe82f8d3f194e384c8578b0520be34fc6b58e0527e640b488b8ba116a6524480090db1c5636a46ff8dc31e02393c71a8ccf218e42bc58291ed07ce37ac7629247224210f47898e4b218e37e45c4918f0f6e400c2cc90809bff10f477e91dd215e2c141f38e191b8637fc8908e349bff3eb46ff93051c69329e82f8e531fee31446e180db194e384c857924727ee10f47a08f570e7249cc1028dd71cda4bac82981131bd64a2c72753f7a15e2c14a488b7320be394c7fb8dc301b63bf48ee93f7167e50147d6800d1db53fc6089928a9baf08147368b3f18a6329c65688772432374c6eb905323b615d4235913ea30333c48c04dc3a0be42bc5828dc31a7e35ac5b9911920be370c69f90af160a35ac7f88efd087a394c70c83e7166a392c67890f7193250946d48e7f1fee3a649f9904b1742436a87bcff11dfa10f487b90f5215e2c141f38e4b20be394c9378d311b8634fca488ecf1ad6491c7808f1328763edc92592d71b423fdc86d8c9d1c262e8c92c91e924aa4baaa1dcff11dfa10f48578b0507ce392c678800d1e36380470c905f1b8634fc9238f411e023c4ca1d8fbf1eb636945e0925925d6472c7098e2b0142312c7b48ecb2006526c6f29094a4b3417c7298ff70e72314c7f88efd087a3c0492c8d2499470a14651939510aa) (ReplayFast.packedGroup 6 0x378497c8e2b1d5e1ee45d68c4d229a44da635d0cf242e384464f8ee51e02400c727930125d62f3469b8f41225a341c7ab8e3d189e2f6c9a68f031d9e31ac5d28f511e024bac5e6912d16ea3fc495c8e5313063e4a60ecff116e941ce29a8983272e30748394f939e362b8491d8ded1f254d3676c8e4f1d2219847db8f6b1b464824a3f91e90a0a51b45ba547f8612300c5ba50cf9b863b6464f8f011dca400c727930125d62f3469b8d071eae38f474890cf1e023b948018e4f26024bac5e68d371a0e340c6778f41225a3d5c71e8c4f17b63c0c767940328fe3b9c78f92dd1b4e2f149a692091eba2e740c58e150c0a307c6ab93971e360bec73392d3173246ec15e9483082e374ca05547f9b863b948018e4f26024bac7ab8e3d18d62e9490492dd1e123d445e350cf8cc23edc8678f6b24124cac7738309031630949318b751fee225ca3f4e678316399c8dd8c692262146c7478c289ccf2e5c9e4913a9ea321f45ba4bc7978e528a635cc4f17b63b3ca018c9f1e023b948018e4f26024bac5e68d371e8205b46358ff1184a2dd47fb8f51167e427c89d4c6b989e2f6c767816d237e43d4a018f031dca3c048018e4f26024bac5e68d371e8244b49fa8d071a0633bc71e92d318d6394c7cf83771cce3c6c29a8983183241cc70688752052349a733c2fb1d1e26ec7339098a5a7313c5ed8ecf02da500c7818f011dca400c727930125d62f3469b8d071a0633bc582937d1e360bec5cc899f1d1e45047fb86671df6361c89d4b99973244ea9facd071a0633bc8018e4f26024bac7ab8e3d1c4618249fa92eb0c12313c31492d31c9e3c049758bcd19962cd44bd85eb0482458473786291cca0d247608eb525d6284c7118c4f17b6327c7ef8ee71ed64b743308da31e063b3c8b49403213e3fdc7258db1242a0cd478f8fc725f230a46ab860523d13f7e6e18c9f166a17ac7328ec1189e2f6c7ef91bf21ea2cd44bd916d1d824bac5098e2322d24a5c9758b0526fa3c6c62f8ed91b86313c7488bdb1a6a383483f8e8f27a63b3c3308fb7219e4caa7efcf0323ba1984a01909f1ed6392c6d89215066a3c247d79248a5a7349c8ee9403213e44ea9fad3f525a63b646e18c4f1d222f6c719921728063b3c3308fb7219e3dac9958f090b422f147ef8c1f1eb94fd66278d2723ba500c89d86cb27ea20dc1e18ce518aa22ea94bcc6b1f3d45a63558c9f1cd645a462980bd252e40fc6338b05187630f49be9119190e438486e8f1b1ae631dc2f4940918e54c0698093951dc9313e627848725d63dcc9808bf09ee72f6c7b98f6b0cc23c0c62782271a4e121c9758e2317fe4e4496e90eb2936393c60b8ef51b4633a496883490c5239ac60a8e651e3e49ca875cbdb1ee63dac3308f03189e089c6938e2321d633b43148def28d2305a875c6ab21d551a670094689bdf313c24392eb17b63dcc7b586611e063c6c6f78bf11dea40cc605936b24e23ad4675527197b63dcc7b586611e063c6c6f78ef5293649c462782271a4e388c969503397b63dcc7b586611e063c6c6f78ee51e2a40cc77a949b17e249c47a08c4f044e349c8968e491dfe213c8a3503397b63dcc7b586611e063c6c6f78bdb1ee63dac3308f031e364d6c627848725d6388c9388bf11dea34dca4d8ceb1d6a327c7214def989e136c5e98bcf1bde40cc5b98d712889313e7b98bff27224b745ed8f6b0cc23c0c6278f4125aa37ec896936f173e313c77a8dfb1a6e37dca4d8bf124e21b6c90592f722752e7e78d8a430be614d47a69033183241cc5cf8b7d0512308408491df17ee2edc5da85c722ea2db45c74dfba276313c77a8bdb1ee63dac3308f0325aa4d6c78d8dfb18124daca4d9271269218a404191c4a5ab313c77a949b24e23b947b98bff27224b7492a936f18124dac96a8df9269218a477f808323894d2677a949b17e249c416e91469dff2f6c7b98f6b0cc23c0c78d8ef518124b546fc936b1dca2ffc9c892dd24aa4baca4d8bf11dfa0d244d98eff269242ac6ab8d97182238ac0dc8fcf132a3c1a608cbdb1ee63dac3308f031e36290c6088c0917fe38746b08f8b25d235b48508f1f24654dbe9758c4f1dea34dca4d8bf125aa327ca304ef59e823dcc5ff939125ba393c77a8e4f26de3dcc5ff939125ba3d045ed8f6b0cc23c0c77e8fbb25d63d1c6048f211b5e4c847168e2b00463c1c11d8e749e8f3d047278fbb25d6305c5ed8f731ed619847818bff27224b746d190af1e3638042098bf124e244b469b834712e63f7c9078e2b11b23d1c9cc8c6d24cd4e6679693989deb06f477a4fbb9e022f347dd4bf19e823b947808e3d20064e5472792eb179a3eee89683471f75313e6f78b730b7e313c5f8935f201e4f7c9808e4f24724baa807cdef29222ffc5b985bf189e2fc48078f1f24da392c5ed8f731ed619846768b891e0649349af8def29222ffc5b985bf189e2fc48078f1f24da392c5db8bdb1ee63dac3308bcf17a64e4496e8f031b464234764923923ce3c6c9758e0d1c02371446c90aca49b393c6fc924d1f1a020c6408f1aa15b178c12690ad1d2a428a9afce3d1bde52445ff8b730b7e313c5f8900f1e3e49b47258bdb1ee63dac3308ced17124e4496e8f031dfa4d7c5a990651ae63c6c7158e01010641547008e3308264bdc72787b71c71415682a817b0cba3c1c6938f8d1c9e)))) (q (q (ReplayFast.packedGroup 6 0x526c7cb8cbf17ba37e499091731a814d466fc8d418f5637aca2f93511a813e867d08dc3170a526c7ab8ca5189e2f6c7848f6b17f619843148ecf209a44ea5c2cb85194a3c7c6cf8bc517c92e16975949b19da3d5c6278b85160a4dac92a87bf1dca4a74a518cab2736408c3fc834b2661408e314926d1ad6225c811866720f2477408d8f1b28d244eaa51d2eb26d6495477291c30f7e3fdc5e494a2a6d72e14975949b1eae4dac6e192eb1eae32946278bdb1712347c7a08c0b225a4b9c6da8d851c96479c9958bc126b94dae94e936b1c1a15ac0c58c2516f2439a9b5cdc31eae32946278bdb23ce4cac5e086611d9e528489d529d9b863d5c6528c4f17b6367c7848f6b0cc23b3c64f94a122752e166e191bf21ea2e149758f57194a313c5ed94331dca3d0492a8b751a3e302c89692e7253a36d46c28f9f1c964cac655935da9424d72605cee524aa3d5c605850525724dac8f48e2b1bee327c6c99246994b32945ee913a994b3b6465292171eae4be47668349189e2f6c9788ecf1b3a3a447db8ce918cd4bc697c92f11eae32947668e8b1b7a4bc48e78dd522764bc467886cb238a18a49c44dbd8e962b842b38f571da236f29c4cf5727114be690b8f5725f23b041a493891db24bac6ce8e91189e2f6c7678fb72332381c2b58ed9189e2f6c76786611ed63b9c6ce8e911f6e47749758c9925f23b041a48ebd1e861edc7ab8e071792482477191e523ce393c5d38d931b4242049318e2b02b23f4c82e5199a5f23b041a48f5725d63c0427e925519da4664727866d2541381e76c8e0719324be476083491eae4e6a703c6611ed63b9c8df90f51b3a3a447db92eb25f21ee47038f571c223fdc7cf91c319d23b947a08db51c9a44b42308cef277e4d3297cced925d636747088e91189e2f6c97c92451c0a2d5c5b18ecf0cc23edc7b58ea91dce51fc6cb94331dca2dd492a8c52a48b4be464c92eb1b3a313c5ed92451dce3dac96e8d570cc2365c767923b1852313c5ed8f6b0cc23b3c7ab8c99294244ea614ce4f09fa48247fb8c292276479c5ee8bb4a48b3b6497c8c9925d636747488c4f17b649148df90f5170a32649758d9d1f5e39ac7cf8b7113da284c5eb8bb520b1491676786611f6e3aa46cb9245160a1a146748b731d620f9c9665245a37e43d45c28f9f28662f242b5929d248a3d02629c22523d12d8e5b18c53193236743a5854b239e3ac46ea8a1528fa44ec1028cf10d96351c8b691c09d7b3d5c7118ebca10342046fc913a9b7b2a9c31493891b7936766ce91cd1bce32847ab8cad1b8e396c96f8f571e021ee47a1800b26a24c7489f52dfa5be4a8c89d8bdd1bf233c4743935123c635028e6cb1d227536766ce8bdd227536767258de7189e2f6c6ce86611d9e4bc470f4d9d9db2392c6788cc71c9e379c6508f57189e3c047b58ee71b3a1a147258de719420eb48e694249b3b50cc7728f411e2a0eb47cb92911e264c847248ea923ba51841a38d9d25d6307450e8e53272e4f2478d4e1f99e23d5c7cb8f3f1c3e3c4a735d23b1f5e394a8b6d16d1cd6317c6338f6320fd4a9675a910e99d3392c67492a51c9633a45da8f5718560eb47254c2b994a30ac27e8c5b25d530ae6528da31eae479c706917918b63b0473592eb18564fcc9048c291fed4a967278b1d254a392c760917899d3392c1d68ca51c9633a462794251d824a8c7278c6f194a2c147ab8c4f001a4df48a692eb1da63b32637cf1b23ba05b46374bb59db2392c7ab8e91189e2f6c5da83ad19d2483c65783490c5246046748f57195e0d245e08e790d963cac6335181a3ba3b3c3308fb71ed63b9ca348f1b18ce2c14769800d2599483e72583ad241e26cc76c8e91189e2f6c46c816d23024bac7678d951bfa37e47008fb725ce393c65e8d36a41f392c67483ad17823d5c8748f571c9633a41d682dd264237f423291c70cda483a73ccce9075a3d0c7608e79069243a4657917f1bfa19b49055425960a392c6748f57069232bc1d68c4f11b245e49c4846525d647748979424969b3a4476c4b5ba24e3bf421e8c4f16b64d745a65127969a19845ad8f02969b2e147b58ee6970b2e145a691269c0f381c5a68b05207644da5a5cb4b0cc22d647758efd087a313c7674b4b96963dac7734eeb9dd6333c74e4b4b96962e1a8e6cec123993d5e71e8f5726024bac8678bd3179e2e949ef8bdd23792e967278ba5197a300c5ee913a9807392c6018f1b1b66260c8378d8317c1300e76c8ce928062e245ed8f031f0e19849048f6b02da1b2c773943323863fdc3338c031b462f141188feb17d6423a65ecbcf17a6313c5ed91dd1d9e3c6c330898327de3dac7739234974b313c5ed8ba51ed6198476794031e0644ec0b68ced1c0232f45dc8d86974b433c5c4930125d63b9c91a943323862e947fb8c0318ea392c1188e010106474c76c873919da3d5c6278e9117b63e1c7db8ecf2806199c77d8d86a19f433c90b8dc7193e3b9478090031c9e4c049758bcd1a6e3d0489693f51a0e340c6778df51eae38f46278bdb18d63b9c7b592dd0cc2368c9048f031d9e05b48398f1b05f630846278bdb1dce3dac3308ecf242e0c2473385672276333c5ed8d0b02da1ce476794369a173b4c65283ad19e238445ed8e931c86342c9b5946d1d9e1b2c84f87b906ae3c62610d1e90c0a30846ab907b2256) (q (ReplayFast.packedGroup 6 0x2dcc66685bf19362f7c87193071fee376470080db27c63eac90352939c764a4a983cb051e4e47745a98fad260e360c5b98ccd0b7e326c30d90e324ca3fdc71580db1ef93c9e5ef8f2719362c147cb93af1f2e3aac5a78f030cc24c5c71e92932446369c118939f1f8a4cb47fb933322813aae5a98fad02da33b464d8eab1c6608c45eb8e4319ae33dc2c292a49d5705b462a8b4f1e0619845a98fad05f63aac6cc83b723ed4ebe3908187275e3eb46b8800d26e64a4c9be9222a6e737a46e0872118aa4dcc6ae8721281935763d58b3b24323574716946b24c13c9e64d8b0501b63c9c7368b3f2526488ca028d0e9f2f37cc62a8c9b1c7637ac9498ced02da10047cb90f91c8632a475a862928be1dfc3db913d23b6376496d90830ebe3dba736cdf318aa326c7938e6d167e08146e891da9cdb326c06d8f27167e0814736905324ba3754894913e999f333c6974f1f9e3e33ec8df90f49ba339b46e89052969b2f6c7818661262e43d45a68ed91ebe442c8ee4b4d969a33ec7db8de725c2002c5ed8f030cc24c5c87a8dc923ba3dac7738b7524824b8400582ad2096524486c8e531f5a313c7138dc2a0973bac11b904b1c1a21f49119382a4833e7c66290531d5238f49499241244537266318c6118ce2f7c882918d1b92339c6f38ca11da21ee4970800b2836123c88791d89b9337cc62a8ca11b923cbc670910ca30f38048c3510b960a2f6c7818661262e3dac784910b281e52442df8c65228245447fb8fad055a37148328e2b1daa4bfc68e84130dce008c75c8c231eda50bc9468cf11a794bfe97f8d191a7b37145348e0101060eb481c8d3ca6e334747168a691f5a13dc1e793709ebf37cc62a8bdb1e0619845ef8f6b1db23c2464d8dc71ebe1ee47a191db227a002c7fd8df31b8e379c9bf8c2725c631b490d8dfd227d3aae6768ea91d56377ca2f8db928b63e643d5913319c61b6c89f4c319b8e339c6718e9306923b046189170a7b717e450a93db28ad39fe01481bd1cb92dde1428b771cfe42e4741522395e6488c66e4e5d9cba3c5285cd13d167d309ea2f82af184e002a687d37d1f59443e0cb80a3221d34266848d0f21712f764028889227d337666e8bdd2519449e5e482ad16f62dd276dcb7307ce3b6a99cd49114f24ce269fcefd1a7d3e7e8938f9e9d233a4481a4c179b86305c7134ccd9d2233348634b559dfa2d52611cc4f1845333e77e8ccf1f013b6677e8f871db14356627944321a93eb67488faca037449c80d4f039dfa3c0a784cf091b853db67488f6ca3bb3bf48ee4eeb9dd6449c6914ea99d523b62755ceab1db133ee77e8dc31a623c0c3308f6b1e1133de67b8cfb26ad394e77e8d311e0619846608e52a1f343e49a84cc19ed63b9a5d8cf1519f62ec47244ca980161eac87c8ca91d692f5e77e8e3317ae186c94991dd198237546f58f691dae33c4365816d238e26cc62b4cc19dfa186c8ee8bdf193638cc8ec800b0f563ad46608cf1213e3e5c89f4eb59d6a467c6718ce121d1449e77e91269dd73bac77ecefd1d2310f4627cdc31db22f6c6278e91194a3e84727913b1d9e19847b58ee71e12369c5ad8c9f2866470c7e28ff72012370c6278bdb22763b3c3308f6b194a3c247738c9f23863e847278da71f8a3fdc64e94331eae3c0406d93031fb24fca804cfb7178a40247ad83b724da3aa41a59454993f3b646e18c4f227632945ed8ecf0cc23dac7848b5b1d22327c8e98fb696b7370c6528c4f17b644ec76786611ed63c247d082311c9d327e627913b1e02327c8ee8fa11eae393c5ad8b05253e317c62a8e4b25d6370c6528c4f17b644ec76786611ed63c247d08e4f1b4e2d6c582929f1f8a392c64f8f57273e30d46278bdb22763b3c3308f6b1dce2d6c6128fa11c9e2c1494f8e4b1e8246fc8ee939f26fa3fc469b8f1b228237f48c34c359a6e3fdc6fe80db18694bae97588d910ee20fc6478f611cc64e1c75a90e5164e4c4c7e191f096b7370c89d8b5b189e2f6c76786611ed63b9c8df90f51696331c6918ca51e123e847278da70f3247da663cdc31db2313c5ed913b1d9e19847b58ca51e123e847278da71eae3c0494f8cc71c964a4475483b723ed44ee89d940302da33b47ab8d930d962feca01816d069226cc7948fed2491364e64f8e4297f7370ca018fa11c9e329489d8bfb1b26368c6d38f091c3e4b725fdcdc317f64bac89d8e2b280605b46768fa11eae393c6528bdb17c244ec365940302da33b47d08f571c9e08c48368d95238a18a47218bc11f6941b67d08e4f046238ac8368beb23ed2f867848f1f1ed619847818be122761b2ca01816d19da3d5c6ca91c50c52327c7214be197c213f458c912d25ba2f4c5e7923518ae4fbc31494691e352fee76c8dc322762f743658e2b280633b47d08f571c9e32947488bdb17f6370c21888c70af244ec3658e2b280605b46768fa11c9e329477e8f1b1e0e36cc6a480d91dca3dd45f0906d04623c24896802925ba32a4a548629238a37547894bfb9e0619847b58f091b4e08c464f8bfb28c218a499091c51b2a37548368f9717d63edc5e29008a25b3d047d08e4f1a6e44b479f81bd25b93dd66e18ced1f423d5c7278ca51b26368c6d38f0925ba32a4a5483491eea20fc8154fa19db244ec6278bdb1f423a44a4d8fb71d9e3d5c64f94a0a93744ec6768f571bd6) (ReplayFast.packedGroup 5 0x30cc698901b224d37066318c611db22f6c78186611bda370464c8ed10f7246346a28d3f1ed643d4773922f16ea2f248ad8ea9055e50748ee93451226320c66e4c89986634c47818c8916e9406e7818c8896ab31845aa901b0cc24c5c87a5141a2822c145a78f030cc23dac784868513d24f6c76c9141160a2d3c78186611ed63c249e9868519323b9c7a1914517923fdc6128df31db23c541eb8f911b8e31543dc91db1bda2c146e08b4f1e061984676918b1c7a400c9b88d1d2432368c70691e9044a14147548e490e8e34228a2cb05169e3c0c3308f6b1e86450478493d30f721a1464c91451b8e3b9c5b98d75259a3fdc6128df31b563b647638baf22462fcc7268e5d255a11849e085051c1a35fa9edd3db23b93d0e6f98ed922823c249e98f43120a371c62a8c990f72476c342914513d237b47738cdd090e43547608bc919da3fdc6128309231638f45ee92b920f641745d5872323d2368c92b4ec1a2823c246f689e927a63d0c48286851932451466e90d5090e2c142df8ec10f723b9c5b98d75259a3fdc6128df31b563b641848dc718aa476c7888ec7279e2ebc83091231dae29c48bc90751f5a3d347e6518b9d820d248c58e7922194b3676c8f0927a63d0c4828ded160a16fc5b98ee7259a43647998fad20b238348cb92611dfa3be282cced9122615ac82c53db9932315467693db0bf205b47588c310f720f5c760910d0692427c9109166a2833b645828b4f1e06198498b8f6b1dce3c248a08ed91c2e317c5828b4f1e0619847b58ee716a63eb492594911ad63fdc8ee8c250ace25e4a038ea928461ee47a18ec1226a3994a02812f096e4b1483f5141a282498c9348ff69b5736ac76c4e179c2e3b6676c8ccf1f7e37a46e0872125c2002c4828691169a49d49d48deb270638f462a8d3526b648047d6837708c247749ab8da7215d4d6e6308c631db24b840058ccf1f7e1c846f493831c7a37ac9d48dc1231a2d3462a8d3524023eb4230887726b6444c9ab8e4d1c8a369c66e90731a7e284c87a8f9e9f7f3efc69f90f49f7f3b649708ccf1f7e036c69a8fad198a3b6c6988eeb1ca63c0c3308d6d169a36946f58ed9199e326c9708f6b1d523b9ca1383c916ea044c85b9223062633dc9814deb9db24b840058ccf1bd64a4c9c14fbf98c6318476c8d45169a2f6c7818661262e43d45cb8fbf245d3b6e6318c611db2333c6a292e1169a2d3c7818661262e43d45cb8edb29222d4c7d68e911a6a380470680db107e33fc5e3922e9db33b645828b4d1e4e477496c8b531f5a33348c38c16999b2c145a78f030cc24c5c79391dd292245045828f2723ba2d4c7d68a6918aa))) (q (ReplayFast.packedGroup 3 0x47a476c8e3d1cfe4e6c10d8d1ca3d347a42828e4905ba3a4c1d682b72219318e6318c611be632749708b511da22cfc6f68e53191234d43dc918d18a22f6c78186611ed63b9c66e933923ba152c67691069a6b3b646d08c5106ca12ac43b8d351a8e481c7d6874b1ae63f2444391dc9bdb3b443dc92e1120a1a446f68fd1069623ac1579276a02f37cc44b8c51202e2dda8a0d1411e3e318c76c8bdb1e06198464c8d451a7e2d547b58b9717923b9c6d08b75268a25eca3b4e53a286394a64ccc6118c6326476887b9220a37045d88b71247606fc0168cd096e347746318ed91a8a2d545b882ad18663b645e48b7a9867) (q (ReplayFast.packedGroup 1 0x45046cf8ed8a283450478f9141160a2d3c7818661202e3dac7844f1f9e3e3b646f68e531b423b443148c67191225e46318ed917623c5464e8ced0e72) (ReplayFast.packedGroup 0 0x6cf914117ca45045e28ed89b3f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040080002000000000000480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040080002000000000000480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,157,175,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b78,b87,b93,b102,b120,b121]) rfl
