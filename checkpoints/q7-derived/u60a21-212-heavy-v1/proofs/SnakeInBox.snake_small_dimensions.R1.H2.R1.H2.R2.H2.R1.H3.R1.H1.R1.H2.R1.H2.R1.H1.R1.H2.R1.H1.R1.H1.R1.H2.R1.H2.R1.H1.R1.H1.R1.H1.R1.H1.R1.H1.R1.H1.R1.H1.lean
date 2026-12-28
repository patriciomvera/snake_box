import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1188499817268455153417690808416)) (.fork (leaf 4211023) (leaf 458677773053))) (.fork (.fork (leaf 95111044505613) (leaf 39058595863)) (leaf 4407799))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 47782756376)) (leaf 29140078370853)) (.fork (.fork (leaf 99515801968661) (leaf 123708011454617)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 49649559)) (leaf 4342093)) (.fork (.fork (leaf 54663675) (leaf 119311307448473)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4292893) (leaf 4555249)) (leaf 4407783)) (.fork (.fork (leaf 53332555767837) (leaf 643)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 390084141765)) (leaf 47797941)) (.fork (.fork (leaf 4424109) (leaf 1163730740281207899548793618518)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 402433680099) (leaf 62129722662957)) (leaf 134702322458677)) (.fork (.fork (leaf 119309428072601) (leaf 4260209)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 54319569)) (leaf 4309361)) (.fork (.fork (leaf 70927023349823) (leaf 62126769446957)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 54352341) (leaf 4440541)) (leaf 72022507970563)) (.fork (.fork (leaf 4506031) (leaf 135805726941411)) (leaf 102814740209691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,(monoC false 5 2 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 57730333745223)) (.fork (leaf 50026437) (leaf 52631811))) (.fork (.fork (leaf 138003407790235) (leaf 139105067032699)) (leaf 653673446877058986333161201670))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 134702322327605)) (leaf 4210987)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4325715)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1178595087880760525202285363292)) (leaf 4227449)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 412903940865)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 42145980485) (leaf 127008962797667)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 58384693) (leaf 29139004465157)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 13745036271623)) (leaf 141302345244833)) (.fork (.fork (leaf 88521357598865) (leaf 50616333)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 846815668756404478836625522758)) (leaf 4260193)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 46173003905)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 440556167885)) (leaf 4407759)) (.fork (.fork (leaf 53795217) (leaf 140204578889967)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 400822870753) (leaf 7147429601283)) (leaf 4456879)) (.fork (.fork (leaf 58399683) (leaf 1129071441495734758279226654792)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(monoC false 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(incC false 19 39 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 127005875364007)) (.fork (leaf 4210975) (leaf 4473333))) (.fork (.fork (leaf 55531042021381) (leaf 48722395174)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 4391291) (leaf 4243797)) (leaf 4497955)) (.fork (.fork (leaf 58384725) (leaf 4407755)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 51272843340)) (leaf 132507057627309)) (.fork (.fork (leaf 4292909) (leaf 46574649350)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4342045)) (leaf 4530727)) (.fork (.fork (leaf 464449839883) (leaf 53332555702301)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 409816556279)) (leaf 4506055)) (.fork (.fork (leaf 135805190037703) (leaf 1143928535577249675704961974350)) (leaf 599))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 54155709)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 403507553001) (leaf 4473303)) (leaf 50735906884)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1124119076801887445271303995462)) (leaf 35737416605737)) (.fork (.fork (leaf 4334095) (leaf 673482905652448238364382052364)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 50976825) (leaf 51697809)) (leaf 629)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1228113899115955198962762645616)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC false 17 34 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 13 27 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(monoC false 26 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4260175)) (.fork (leaf 55530505150469) (leaf 55531042086981))) (.fork (.fork (leaf 51173457) (leaf 109411541508227)) (leaf 56892171))) (.fork (.fork (.fork (leaf 51304545) (leaf 47994573)) (leaf 4440531)) (.fork (.fork (leaf 112713566101581) (leaf 50870140998)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 141304224751857)) (leaf 55401045)) (.fork (.fork (leaf 62125695672361) (leaf 767577834835439091427274276902)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 52232641470487)) (leaf 46843117578)) (.fork (.fork (leaf 128108608643271) (leaf 58384705)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 62129856700463)) (leaf 455456154355)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 438945358537)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1005271996146404661023355322390)) (leaf 136905775440087)) (.fork (.fork (leaf 641) (leaf 58039191)) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 22541666230281)) (leaf 136905372803303)) (.fork (.fork (leaf 575) (leaf 649)) (leaf 4506089))) (.fork (.fork (.fork (leaf 465926415121) (leaf 4260111)) (leaf 4358463)) (.fork (.fork (leaf 119307280507029) (leaf 931005867666333557036501762104)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(monoC false 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 23 47 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 114912858316945)) (.fork (leaf 861672762837928402911926845516) (leaf 33538661785629))) (.fork (.fork (leaf 47832447049751) (leaf 47596229)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 154) (leaf 4211027)) (leaf 57645927)) (.fork (.fork (leaf 127008828317795) (leaf 141303956119769)) (leaf 50944053)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4243757)) (leaf 80823433846787)) (.fork (.fork (leaf 58384665) (leaf 123709622460617)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 4227393) (leaf 68725987057749)) (leaf 35737953542169)) (.fork (.fork (leaf 426461586213) (leaf 48748329)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1193447346517305449837751713954)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 69827243728991) (leaf 44531361898505)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 138001528610971)) (leaf 139103322218701)) (.fork (.fork (leaf 45636067449) (leaf 12644987756547)) (leaf 140204578398331)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 476665144109)) (leaf 122606352326811)) (.fork (.fork (leaf 4489679) (leaf 16084304263614980227)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53332555735117)) (leaf 121510330736837)) (.fork (.fork (leaf 76425118900227) (leaf 437468783299)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC false 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 28 57 9 (by decide +kernel)),(monoC false 10 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 44025258081)) (.fork (leaf 140204713140347) (leaf 56924943))) (.fork (.fork (leaf 4407791) (leaf 124807791796355)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 47961801) (leaf 432904823479)) (leaf 48934106603603)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 97318390292525)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 822053845287203942044074016780)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 48322293) (leaf 4555237)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 395990442709) (leaf 137997233135739)) (leaf 4440557)) (.fork (.fork (leaf 70927023825015) (leaf 737863646672391243276268879882)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 136904298930389)) (leaf 69827243729007)) (.fork (.fork (leaf 123709622493337) (leaf 127008828350631)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 53598585) (leaf 414783218435)) (leaf 443509318355)) (.fork (.fork (leaf 52232641437767) (leaf 123710025113807)) (leaf 48142047)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 400420168417)) (leaf 4301323)) (.fork (.fork (leaf 136905641205941) (leaf 891386950410702958152473182248)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4571523) (leaf 85214097530899)) (leaf 4342043)) (.fork (.fork (leaf 51124299) (leaf 1105924)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC false 20 40 10 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 7 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 135804653068439)) (.fork (leaf 48856629288) (leaf 4243805))) (.fork (.fork (leaf 4227337) (leaf 409682322167)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 124808731320451)) (leaf 132507192058031)) (.fork (.fork (leaf 95115071037453) (leaf 64328745918563)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4555189)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 453979579121) (leaf 72019286745091)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 50419701) (leaf 29139004497941)) (leaf 53332555767885)) (.fork (.fork (leaf 123709085556881) (leaf 18144022454287)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1138976170883411369896294056012)) (leaf 665)) (.fork (.fork (leaf 31339772813353) (leaf 76424849481731)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 53420589164) (leaf 136905775440055)) (leaf 123710025179351)) (.fork (.fork (leaf 4235779) (leaf 1010224360840251973481320742936)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 55810695)) (leaf 461362455301)) (.fork (.fork (leaf 54762930304) (leaf 53331750395921)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 43756789853) (leaf 49485699)) (leaf 396124676821)) (.fork (.fork (leaf 405386830573) (leaf 119311441666201)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 4227421)) (.fork (leaf 4325725) (leaf 140204577906811))) (.fork (.fork (leaf 44964896879) (leaf 112705378295821)) (leaf 55056939))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 48933972287513)) (leaf 50333204542)) (.fork (.fork (leaf 35737416622125) (leaf 5021876)) (leaf 54431396159491)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 119311039013061)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 461496689413) (leaf 48338679)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4456857) (leaf 52078248024)) (leaf 4276521)) (.fork (.fork (leaf 437334549187) (leaf 70927023824991)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 734096635537178628)) (leaf 123710025162959)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 123705863954585)) (leaf 54122937))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 42951385169)) (leaf 69827243532351)) (.fork (.fork (leaf 4588017) (leaf 50780193)) (leaf 51370089)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 4505987)) (leaf 4456887)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 69826975031351)) (leaf 5218911))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 49059663)) (leaf 114912858317001)) (.fork (.fork (leaf 4522463) (leaf 53332287348761)) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(monoC false 24 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54483429)) (.fork (leaf 473577759523) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4292987) (leaf 52451565)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4243755)) (leaf 48857825)) (.fork (.fork (leaf 48051224604) (leaf 577)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 58384657)) (leaf 106114751783085)) (.fork (.fork (leaf 123709085573265) (leaf 425119245087)) (leaf 4440493))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 13745036271621)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 136904298930329) (leaf 4440525)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4456897)) (leaf 48934106505241)) (.fork (.fork (leaf 96210421899303) (leaf 419347178255)) (leaf 411158897403))) (.fork (.fork (.fork (leaf 4522401) (leaf 1208304440340565946931072008296)) (leaf 40669405231)) (.fork (.fork (leaf 44531361882121) (leaf 112707257475149)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1242968575345848894931856703606)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 113811198697607) (leaf 4292891)) (leaf 58384669))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 67627683438643)) (leaf 4358525)) (.fork (.fork (leaf 141303956250817) (leaf 455321920243)) (leaf 4276579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(incC false 11 23 1 (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 55990941)) (.fork (leaf 58384761) (leaf 390218375877))) (.fork (.fork (leaf 47814327) (leaf 4358523)) (leaf 4596271))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4972590)) (leaf 137997233119347)) (.fork (.fork (leaf 50601672770) (leaf 58384737)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53328528777233)) (leaf 72019286728707)) (.fork (.fork (leaf 53330676293661) (leaf 51675545682)) (leaf 4358451))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4309289)) (leaf 136904835801289)) (.fork (.fork (leaf 47834326425623) (leaf 125909316690019)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1267728283084220669928156954752)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 132503030849709) (leaf 66528037642341)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 96210421899279)) (leaf 69823350956063)) (.fork (.fork (leaf 66527500738601) (leaf 443777786579)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4538829)) (leaf 53331750395977)) (.fork (.fork (leaf 4587981) (leaf 70927023808609)) (leaf 57269049))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 70927023743041)) (leaf 123709622509769)) (.fork (.fork (leaf 140204578824383) (leaf 56515293)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(endC h 59 true (by decide)),(incC false 4 9 3 (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 37933755179011)) (.fork (leaf 4424129) (leaf 44535120011273))) (.fork (.fork (leaf 4538769) (leaf 990405230067978467210733617168)) (leaf 653))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 70926889607277)) (leaf 4587977)) (.fork (.fork (leaf 4276565) (leaf 56875785)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 55417431)) (leaf 124802288083011)) (.fork (.fork (leaf 412769706753) (leaf 4538849)) (leaf 5218380))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 102814740275227)) (leaf 40134925950983)) (.fork (.fork (leaf 47111585806) (leaf 4465183)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 58384765)) (leaf 458812007165)) (.fork (.fork (leaf 17043571204103) (leaf 62127843434573)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 49256295)) (leaf 57088803)) (.fork (.fork (leaf 124805644050563) (leaf 128107668906183)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 132506789404873)) (leaf 68726792233005)) (.fork (.fork (leaf 50812965) (leaf 445120127705)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1188499817268455151218130681952)) (leaf 436126442177)) (.fork (.fork (leaf 132505178595533) (leaf 141303419248833)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(endC h 61 true (by decide))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 57826173)) (.fork (leaf 55204413) (leaf 4456849))) (.fork (.fork (leaf 18143082831881) (leaf 35736342749209)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 460020114175) (leaf 467671458581)) (leaf 411427365627)) (.fork (.fork (leaf 57105189) (leaf 4440501)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 950815326183454880137596502112)) (leaf 4522421)) (.fork (.fork (leaf 4473321) (leaf 130306155323469)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 51681423) (leaf 4391293)) (leaf 4588001)) (.fork (.fork (leaf 631) (leaf 34637770743847)) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 463107498759)) (leaf 635)) (.fork (.fork (leaf 56548065) (leaf 397869720279)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 43433863553039)) (leaf 107211175518211)) (.fork (.fork (leaf 439213826761) (leaf 4211031)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 38521659407)) (leaf 457066963705)) (.fork (.fork (leaf 52254933) (leaf 30239724216359)) (leaf 56351433))) (.fork (.fork (.fork (leaf 48453926946) (leaf 43891023967)) (leaf 985462536780692576485103419406)) (.fork (.fork (leaf 136901614297269) (leaf 127005338427527)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(incC false 9 18 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 62128917192721)) (.fork (leaf 101716972740661) (leaf 53975463))) (.fork (.fork (leaf 4391269) (leaf 1109252612881106658073752371264)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 58384719)) (leaf 68725718556749)) (.fork (.fork (leaf 4292907) (leaf 52271319)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4260119)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 130303739125805) (leaf 1218209169838954549289179250796)) (leaf 53152120936))) (.fork (.fork (.fork (leaf 54696447) (leaf 4407683)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4456905) (leaf 57629541)) (leaf 49272681))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 451160662759)) (leaf 419078710031)) (.fork (.fork (leaf 53017886822) (leaf 35738356146207)) (leaf 4571537))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 34638307647519)) (leaf 52822711)) (.fork (.fork (leaf 443643552467) (leaf 141304358904033)) (leaf 50255841)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 416125559561)) (leaf 66526426767385)) (.fork (.fork (leaf 44535388905489) (leaf 4424089)) (leaf 4268551))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 70926620958809)) (leaf 131407277777123)) (.fork (.fork (leaf 4538777) (leaf 66528305913909)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC false 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(incC false 23 46 9 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC false 18 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 442032743119)) (.fork (leaf 4555201) (leaf 4489665))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 55237185)) (leaf 47601309))) (.fork (.fork (.fork (leaf 467537224469) (leaf 130305886871629)) (leaf 58384717)) (.fork (.fork (leaf 53008689) (leaf 68727732084829)) (leaf 428072395559)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1064700371882249584611865968686)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 42334217674757)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4407727) (leaf 72019286777859)) (leaf 464315605771)) (.fork (.fork (leaf 4424133) (leaf 408339981045)) (leaf 61028197523471))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 51878055)) (leaf 52883652708)) (.fork (.fork (leaf 424985010975) (leaf 5218508)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 48682785) (leaf 66527500738633)) (leaf 70926621139049)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 53331750412305)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 139104933028021)) (leaf 62129453998121)) (.fork (.fork (leaf 57662313) (leaf 457335431929)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 132506789388489)) (leaf 461765157637)) (.fork (.fork (leaf 70926621089897) (leaf 54499815)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC false 27 9 (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 51140685)) (.fork (leaf 55073325) (leaf 4227381))) (.fork (.fork (leaf 4342109) (leaf 58384753)) (leaf 400957104865))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 128108474425541)) (leaf 46732801122309)) (.fork (.fork (leaf 70926889607261) (leaf 55040553)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 41743278143)) (leaf 54532587)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 48934106488855)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 51809779796) (leaf 46977351692)) (leaf 99509896388659)) (.fork (.fork (leaf 408071512821) (leaf 120406926254107)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1228113899115955198964373520496)) (leaf 4440461)) (.fork (.fork (leaf 397735486167) (leaf 1257824460501553204927940493436)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 475188568873)) (leaf 56171187)) (.fork (.fork (leaf 96214716899371) (leaf 106115557138605)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 43354087511)) (leaf 5014110)) (.fork (.fork (leaf 4522423) (leaf 4366867)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4456951)) (leaf 141303419347153)) (.fork (.fork (leaf 4473335) (leaf 423642669853)) (leaf 52346716252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(monoC false 23 8 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC false 11 23 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 134702322065461)) (.fork (leaf 138003407855771) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 44535523156041) (leaf 57072417)) (leaf 4456953))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 70926084087873)) (leaf 55253571)) (.fork (.fork (leaf 51353703) (leaf 53025075)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 56335047)) (leaf 35736342732817)) (.fork (.fork (leaf 124802288099427) (leaf 469148033815)) (leaf 4522465))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 42280214599)) (leaf 4407719)) (.fork (.fork (leaf 4227405) (leaf 4473285)) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 4456929)) (leaf 68727329169461)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1267728283084220674327277469824)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1138976170883411369896697168012)) (leaf 62129454227497)) (.fork (.fork (leaf 22541129293829) (leaf 4260167)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1134023806189564056888371396682)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 140203907735727) (leaf 827006209981051255601953849414)) (leaf 4506063))) (.fork (.fork (.fork (leaf 58384741) (leaf 57809787)) (leaf 405252596461)) (.fork (.fork (leaf 53959077) (leaf 418944475919)) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(monoC false 24 10 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 28 8 (by decide))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(incC false 23 46 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 131405532487823)) (.fork (leaf 1030033819615609698666218127392) (leaf 106115288703129))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 762606125262424593148619816980)) (leaf 58383297))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 54893079)) (leaf 4506061)) (.fork (.fork (leaf 64328477483107) (leaf 40134926082057)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1044890913106860332580175134758)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 107212249784323)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 123708011454623)) (leaf 43432789811215)) (.fork (.fork (leaf 4522497) (leaf 53762445)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 466194883345)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 70926621089889)) (leaf 4325755))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 48933703852041)) (leaf 53332690001951)) (.fork (.fork (leaf 56187573) (leaf 48158433)) (leaf 49895349)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 62127843418185)) (leaf 48174819)) (.fork (.fork (leaf 141302345474209) (leaf 51550335)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4587983) (leaf 53385567)) (leaf 130304007577645)) (.fork (.fork (leaf 4227417) (leaf 118207768879239)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(monoC false 7 2 (by decide))⟩,(monoC false 16 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC false 7 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 136904835899593)) (.fork (leaf 4497955) (leaf 114912724082765))) (.fork (.fork (leaf 52617515) (leaf 119311441764563)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 52828443) (leaf 69825498701903)) (leaf 132505178546321)) (.fork (.fork (leaf 117111747322053) (leaf 1247920940039705221737177874552)) (leaf 40134926016521)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 53188935)) (leaf 49633173)) (.fork (.fork (leaf 53205321) (leaf 114912724066501)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54712833)) (leaf 4325661)) (.fork (.fork (leaf 130303739076653) (leaf 47380054034)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 97318524526737)) (leaf 473846227747)) (.fork (.fork (leaf 22541129293831) (leaf 127007486189767)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4465183)) (leaf 45501833335)) (.fork (.fork (leaf 127007083520135) (leaf 113810124972175)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 29140078338053)) (leaf 49305453)) (.fork (.fork (leaf 55528894341157) (leaf 96211495673871)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 48934106603545)) (leaf 141304224555201)) (.fork (.fork (leaf 11545476112387) (leaf 132507057823917)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 478410187567)) (.fork (leaf 56908557) (leaf 473711993635))) (.fork (.fork (leaf 4506083) (leaf 55531042054213)) (leaf 55958169))) (.fork (.fork (.fork (leaf 50223069) (leaf 4473299)) (leaf 52229017165851)) (.fork (.fork (leaf 44) (leaf 112706183602251)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4440549)) (leaf 56531679)) (.fork (.fork (leaf 134704738771141) (leaf 792320313167227029817276104736)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 58384681) (leaf 4424137)) (leaf 123705863954577)) (.fork (.fork (leaf 29138736029701) (leaf 99509896421429)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4522489)) (leaf 136905372803273)) (.fork (.fork (leaf 55614063) (leaf 49125207)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 414648984323) (leaf 1143923699357457876775989264462)) (leaf 47978187)) (.fork (.fork (leaf 136905775308983) (leaf 51484791)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 54628696190)) (leaf 421897626393)) (.fork (.fork (leaf 96214716899367) (leaf 2163392811492445440261135065858036871672676356)) (leaf 55433817))) (.fork (.fork (.fork (leaf 55941783) (leaf 4522393)) (leaf 4210999)) (.fork (.fork (leaf 57727649128457) (leaf 4571567)) (leaf 72022508003331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(monoC false 18 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC false 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(incC false 25 51 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1030033819615609698666218192928)) (.fork (leaf 4506001) (leaf 4407779))) (.fork (.fork (leaf 56122029) (leaf 52642485)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 112706183602245)) (leaf 70926889607285)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 134705544192197)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 26941055115281)) (leaf 24740152582149)) (.fork (.fork (leaf 4227457) (leaf 53221707)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1158785629216065251710269030484)) (leaf 4260161)) (.fork (.fork (leaf 95117218521101) (leaf 130304812884013)) (leaf 4555265))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 817101480593356630685620125706)) (leaf 4391263)) (.fork (.fork (leaf 130307497500845) (leaf 1138976170440675999679115264076)) (leaf 671))) (.fork (.fork (.fork (leaf 470893077275) (leaf 455858856691)) (leaf 58006419)) (.fork (.fork (leaf 31339638497305) (leaf 4268551)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 51132995575837)) (leaf 4407703)) (.fork (.fork (leaf 4530727) (leaf 85221748859011)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 101717107974297)) (leaf 1188499817268446144018875940960)) (.fork (.fork (leaf 458543538941) (leaf 405655298797)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(incC false 14 29 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 931005867666333557036501631032)) (.fork (leaf 583) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4571585) (leaf 466060649233)) (leaf 50993211))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 1247918824308831417896466317432)) (leaf 40134925950981)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4563499)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 50386929)) (leaf 51861669)) (.fork (.fork (leaf 72022507954179) (leaf 4211019)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4563499) (leaf 123709622395033)) (leaf 439079592649)) (.fork (.fork (leaf 4374813) (leaf 61029271330831)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4424081)) (leaf 70926889525345)) (.fork (.fork (leaf 50599947) (leaf 45099130993)) (leaf 4555235))) (.fork (.fork (.fork (leaf 4424189) (leaf 679)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 113809185431687) (leaf 53332287234073)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 122609976631495)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 404044489449) (leaf 53332287299657)) (leaf 4309293))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4489647)) (leaf 51944013910)) (.fork (.fork (leaf 423508435741) (leaf 112713163448397)) (leaf 4374825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC false 19 6 (by decide))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 13 27 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 26 53 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 35738221977645)) (.fork (leaf 4243835) (leaf 47832447000599))) (.fork (.fork (leaf 57056031) (leaf 85222151577731)) (leaf 4489675))) (.fork (.fork (.fork (leaf 4506095) (leaf 53328528793617)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53332689936415) (leaf 97318389293101)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 57252663)) (leaf 50370543)) (.fork (.fork (leaf 469013799703) (leaf 454113813233)) (leaf 51894441))) (.fork (.fork (.fork (leaf 57285435) (leaf 407266108143)) (leaf 120407194820635)) (.fork (.fork (leaf 413172409089) (leaf 132506252353737)) (leaf 69827109511255))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 89619526868995)) (leaf 414380516099)) (.fork (.fork (leaf 107211712913411) (leaf 55630449)) (leaf 56138415))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 118210990497927)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4473319) (leaf 403641787113)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 827006209981051255601953849358)) (leaf 50796579)) (.fork (.fork (leaf 106113677861009) (leaf 15971647750865510403)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 52418793) (leaf 16084238292916330507)) (leaf 4473241)) (.fork (.fork (leaf 85214097530891) (leaf 1188490447982663666200514658400)) (leaf 48502539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(monoC true 25 7 (by decide))⟩,(monoC false 19 5 (by decide))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC false 15 30 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(incC false 20 40 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC false 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 70926889590897)) (.fork (leaf 123709085196433) (leaf 585))) (.fork (.fork (leaf 134702591025205) (leaf 4473337)) (leaf 53942691))) (.fork (.fork (.fork (leaf 4309257) (leaf 50467438656)) (leaf 464718308107)) (.fork (.fork (leaf 4522451) (leaf 990414902064898750246649167888)) (leaf 400554402529)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 69825364353055)) (leaf 4424161)) (.fork (.fork (leaf 42334217707533) (leaf 103915728511021)) (leaf 4456945))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4211043)) (leaf 4456961)) (.fork (.fork (leaf 137997098901619) (leaf 4506057)) (leaf 53957525620))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 64328208916533)) (leaf 35738356211759)) (.fork (.fork (leaf 53565813) (leaf 4489645)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4571553)) (leaf 51320931)) (.fork (.fork (leaf 4489725) (leaf 56302275)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4473271)) (leaf 139100905971885)) (.fork (.fork (leaf 457201197817) (leaf 58219437)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4407775) (leaf 53331750363153)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 62127843385361) (leaf 89619258433539)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 39192829977)) (.fork (leaf 593) (leaf 50042823))) (.fork (.fork (leaf 35738356211743) (leaf 4489711)) (leaf 50010051))) (.fork (.fork (.fork (leaf 54139323) (leaf 26941189365801)) (leaf 98416693764227)) (.fork (.fork (leaf 4407767) (leaf 4505991)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 1010224359954776731096469012504)) (leaf 434515632827)) (.fork (.fork (leaf 106115691372719) (leaf 822053844696854088489839919116)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 56367819) (leaf 135805324288227)) (leaf 114912724066449)) (.fork (.fork (leaf 68727597867061) (leaf 414246281987)) (leaf 52074687))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 792339658304644129070137147424)) (leaf 437603017411)) (.fork (.fork (leaf 7194383321030331514884) (leaf 22541666164743)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 66524816023605)) (leaf 127008023060679)) (.fork (.fork (leaf 57613155) (leaf 54091759734)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 52238547)) (leaf 645)) (.fork (.fork (leaf 47421063) (leaf 400688636641)) (leaf 54335955))) (.fork (.fork (.fork (leaf 49993665) (leaf 1238016210762704572061983604852)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 112711552868493) (leaf 70926889590881)) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC false 20 40 6 (by decide +kernel))⟩,(monoC false 28 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC false 29 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(incC false 11 23 4 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC false 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 57728185999369)) (.fork (leaf 99517816021045) (leaf 657))) (.fork (.fork (leaf 50075595) (leaf 708149458509379421723259224078)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 132506252353681)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 54430859288579) (leaf 99509359386645)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 95119232573485)) (leaf 123709622493385)) (.fork (.fork (leaf 49665945) (leaf 4243741)) (leaf 4473301))) (.fork (.fork (.fork (leaf 56679153) (leaf 132504104607917)) (leaf 639)) (.fork (.fork (leaf 4432411) (leaf 69827109511223)) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 55530236715013)) (leaf 4432411)) (.fork (.fork (leaf 4440533) (leaf 56154801)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4506029) (leaf 460154348287)) (leaf 34638307680279)) (.fork (.fork (leaf 138001260109979) (leaf 88521357615247)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 125906229502117)) (leaf 132507192074449)) (.fork (.fork (leaf 444985893593) (leaf 128107668906181)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 405118362349) (leaf 396258910933)) (leaf 413038174977)) (.fork (.fork (leaf 123709622509721) (leaf 633)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(incC false 8 17 4 (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 871577492225609515379708264480)) (.fork (leaf 130) (leaf 112705378295877))) (.fork (.fork (leaf 112706183635021) (leaf 411293131515)) (leaf 52435179))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4407687)) (leaf 408474215157)) (.fork (.fork (leaf 14844279480323) (leaf 72018481422339)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4334095)) (leaf 4227373)) (.fork (.fork (leaf 4358513) (leaf 43435608825863)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 132506252353741)) (leaf 4292939)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 54843921)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 4276531)) (leaf 4424149)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 53286355050)) (leaf 44535120437257))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 945862961526514563876414799934)) (leaf 123710025179297)) (.fork (.fork (leaf 53823291506) (leaf 4260135)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 66528440148023)) (leaf 58186665)) (.fork (.fork (leaf 48895803) (leaf 50960439)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 417736368909)) (leaf 423374201629)) (.fork (.fork (leaf 70927023611969) (leaf 4260113)) (leaf 130305886822477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC false 11 3 (by decide)),(monoC false 22 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66526963769431)) (.fork (leaf 4227429) (leaf 103916265447477))) (.fork (.fork (leaf 55220799) (leaf 451026428647)) (leaf 4456927))) (.fork (.fork (.fork (leaf 50198970428) (leaf 688339999733882083300511727622)) (leaf 47235773)) (.fork (.fork (leaf 140204578660475) (leaf 1109271653573455062323789299776)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 24740957921293)) (leaf 80814775779332)) (.fork (.fork (leaf 51407077454) (leaf 123709085556937)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56695539)) (leaf 106114751766673)) (.fork (.fork (leaf 4325697) (leaf 426595820325)) (leaf 415857091337))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 70925010083873)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 42682916941) (leaf 57990033)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62127843434569)) (leaf 105015105675311)) (.fork (.fork (leaf 58022805) (leaf 68726792429613)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456855)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4276505) (leaf 404984128237)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 123709085573325)) (leaf 67627683438675)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 99517815234611)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(incC false 21 43 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 134702322573365)) (.fork (leaf 101716973494325) (leaf 95115071037483))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 911196409186092210183895384112)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 673) (leaf 131404458745903)) (leaf 124808194449539)) (.fork (.fork (leaf 131403384741935) (leaf 69825364418639)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 51517563)) (leaf 615)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 67627817787491)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 50436087)) (leaf 114908697059469)) (.fork (.fork (leaf 4276535) (leaf 1158785629363652716749034913876)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4342033)) (leaf 35737953558581)) (.fork (.fork (leaf 4374801) (leaf 4489713)) (leaf 4505997))) (.fork (.fork (.fork (leaf 4424193) (leaf 1084492905179650891422031331382)) (leaf 4440573)) (.fork (.fork (leaf 48731943) (leaf 4260223)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 99513654517813)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 34636696870935) (leaf 131405666967751)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 441898509007)) (leaf 445254361817)) (.fork (.fork (leaf 655) (leaf 7129)) (leaf 51714195))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC false 19 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩,(monoC false 26 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4522487)) (.fork (leaf 52615425) (leaf 402030977763))) (.fork (.fork (leaf 49796268086) (leaf 881482221023039860632889884708)) (leaf 114912858284231))) (.fork (.fork (.fork (leaf 4407763) (leaf 226)) (leaf 99509627953173)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 34636696870927)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 1119166712108022117865006071876)) (leaf 69826572574767)) (.fork (.fork (leaf 52232775720983) (leaf 87421577420827)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 4260137) (leaf 52058301)) (leaf 48699171)) (.fork (.fork (leaf 120406926319643) (leaf 22541666164741)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 139105066262651)) (leaf 85214231748619)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 443375084243)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4538837) (leaf 96216999387271)) (leaf 35736342749201)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 62125695688749)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4260121)) (leaf 141304358772929)) (.fork (.fork (leaf 58203051) (leaf 461630923525)) (leaf 50403315))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 141303956250849)) (leaf 454248047345)) (.fork (.fork (leaf 56482521) (leaf 48497367)) (leaf 408205746933))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(incC false 12 24 3 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(incC false 9 18 1 (by decide +kernel))⟩,(incC false 16 33 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 49076049)) (.fork (leaf 49527799858) (leaf 4276581))) (.fork (.fork (leaf 70926889525313) (leaf 134702859460661)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 911196409186092210184164016176)) (leaf 98)) (.fork (.fork (leaf 53330676293663) (leaf 125908377215173)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 851768033450251791294456725528)) (leaf 51138609226)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 625)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 95118829920301)) (leaf 45631544647683)) (.fork (.fork (leaf 52212482138) (leaf 836910939368709853920291733522)) (leaf 40133315338245))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1129071441200555326253214793800)) (leaf 131407143526567)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66524279136309)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4506097) (leaf 53689057392)) (leaf 49239909)) (.fork (.fork (leaf 55761537) (leaf 124806046703747)) (leaf 8246941245443)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 472235418401)) (leaf 54494462076)) (.fork (.fork (leaf 68725718556701) (leaf 4571575)) (leaf 51533949))) (.fork (.fork (.fork (leaf 388607566527) (leaf 55974555)) (leaf 140200686117039)) (.fork (.fork (leaf 16079734143533146123) (leaf 123709085573321)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(incC false 3 6 2 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4227433)) (.fork (leaf 935920755438411884356153589818) (leaf 138003542139035))) (.fork (.fork (leaf 40132468775) (leaf 26)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 116008879808643)) (leaf 54876693)) (.fork (.fork (leaf 411561599739) (leaf 4358443)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 767577834835439091427274178582)) (leaf 114912858284177)) (.fork (.fork (leaf 623) (leaf 4358445)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4292929)) (leaf 136904298930377)) (.fork (.fork (leaf 4473255) (leaf 464584073995)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 470624609051)) (leaf 402165211875)) (.fork (.fork (leaf 4424177) (leaf 4522453)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4571565)) (leaf 138001394393243)) (.fork (.fork (leaf 50763807) (leaf 4366867)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1183547452611514839356069363806)) (leaf 54303183)) (.fork (.fork (leaf 647) (leaf 53332287348821)) (leaf 48317141))) (.fork (.fork (.fork (leaf 53926305) (leaf 478275953455)) (leaf 469282267927)) (.fork (.fork (leaf 100617059360903) (leaf 51129505521691)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(incC false 12 24 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 431025546033)) (.fork (leaf 6425) (leaf 4555257))) (.fork (.fork (leaf 4424097) (leaf 66526963769429)) (leaf 250))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 51337317)) (leaf 4342025)) (.fork (.fork (leaf 68727060930605) (leaf 35736342732825)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 5014111)) (leaf 114912724033613)) (.fork (.fork (leaf 42686259806) (leaf 141304224686305)) (leaf 54680061))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4260151)) (leaf 58384685)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 52480950366)) (leaf 4473289))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 132506252353743)) (leaf 397601252055)) (.fork (.fork (leaf 4489697) (leaf 4374835)) (leaf 4456865))) (.fork (.fork (.fork (leaf 51910827) (leaf 48715557)) (leaf 53554823278)) (.fork (.fork (leaf 132503030833297) (leaf 456932729593)) (leaf 57730333745161)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 59930430972003)) (leaf 53778831)) (.fork (.fork (leaf 464852542219) (leaf 139104664461493)) (leaf 49436541))) (.fork (.fork (.fork (leaf 122) (leaf 99517816152117)) (leaf 62128917192777)) (.fork (.fork (leaf 401896743651) (leaf 101715631349911)) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC false 31 63 10 (by decide +kernel))⟩,⟨(limitC h false),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(monoC false 10 3 (by decide))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 17 35 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 12 24 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38de6d48e35947a38ce55e824c9c63311c6268c5118a621e2717cb831c5b1a5c5e44e2b956612ea632cc650505350670c83fd01be238441686970e6e2f246a08e29854637da713c6e50d3e1424663846306cd38962ef824c9c472c14393830a9bef2cf46fb8c4118862a442d880970a9937de6ee8a33024624a404b8a91189216c2710ce191c42186c06f8df718f60c126fbc7a70c362e0c34b80df13ee37da710ce190c36037c63f83049c3f1e9c70cc25b1c3b270c1518b3d1c3638746218c491c31387670e832d1146270c1dc82a31746025c68c85b09c3b048c2a68a331bba31045488d111a2616c45d187630772228a70dcc45189638665f48ddd1522385e4948a329c2b32745d44e1386ae118c2844e119bca094c06989ef148e22f45f28b9f0c62383424986f50aba209446c815f064a369c12683670d020bb46d1817308da383e2ef89349c1b379428d84131bf605cc176868106cd382e13e891a9c13311c626887903e9381e6a18e009c0713fc51686390a3e350c0c680770df625447014e05947a1b9455e89351bf1380e60680370e32380639b8c7b060937fe6238c4d17d23774548806f146624a46fec4bb0b6137ee0d585550eda177c6fcc46d1b4209326fbc7371bda35045e485b10546025a6fac2a500e137ce59c8dee9be31d746f7c8bf09b937b66f68c7b060937b639b8d3f060a31f45d14deb89de33ac4694de999da33bc6f3c4ef1b9e234a6f2cb711bc72b6c6f0cbf707c1377e0768b0d140a10fc6104ddd8ffe1ae26edc3e50c7d3766570863e9baf18fc3a481fe9bab18fc18b81fe9ba718fc08681fe9ba318fc51081fe9b9f18fc21481fe9b9b1ac43a34dcb84e61d1a6e4c4910e8d371e5f187469b8b29a44874dc38d22243a6e0c251121d36fe237890e9b7b01344874dbb9782243a6dcc7df121d36de1d8890e9b6b26ec4874db38b9a243a6d8cb33121d36be3a9890e9b5b24744874dab9092243a6d4c90f0e7614ba6d3c90f061214ba6d2c90f01fa14ba6d1c90f174a14ba6d0c90f134214ba6cfc63f044204226cec63f087a04226cdc63f003204226ccc63f183e04226cbc90f1232109a6cac90f0a6e109a6c9c90f022a109a6c8c90f1452109a6c7cb5d0e8d363608487870c7d362e08483470c7d362608489490c7d361e084855f0c7d36161bf87469b07261c3a34d818b2e1d1a6bfc2650e8d35f643187469af712143a34d7988ca1d1a6bbc74700860c4a6bac74717660c4a6b9c7470faa0c4a6b8c74707460c4a6b7c747135e0c4a6b6c7470b860c4a6b5c747032a0c4a6b4c74715360c4a6b3c7470d920c4a6b2c747051a0c4a6b1c747110e0c4a6b0c74716520c4a6afc4270186243a6aec42716de243a6adc4270f1e243a6acc42706aa243a6abc6e30211355626481089aa72d1c0844d518ed604226a7c10901e6287a6a6c109173a287a6a5c1090f82287a6a4c109071e287a6a3c109132a287a6a2c1090b56287a6a1c109030a287a6a0c109151e287a69fc1090d66287a69ec109123e109a69dc1090a76109a69cc1090232109a69bc1091456109a69ac3fb0e8d34ce2138619021134c621381dd021134be2138af3021134b62138717021134ae09084269a5328c42134d278caa109a692c01b084d348e213817d000134862138a830001347e21386a900013476213826b0001346e213886b0001346621384890001345e2138065000134562138bdb0001344e21387f50001344621383c90001343e2bc81fe9a1b05440ff4d0b849207fa684c46903fd341e02281fe9a0b2ee40ff4d038fb207fa680c3a903fd33fe04281fe99fb2cb40ff4cfb863a07fa67cc91503fd33de29981fe99eb07fc61c863e99e707fc427863e99e3107c0ff4cef83fe149431f4ced83fe0e6c31f4ceb83fe26a431f4ce983fe27142974ce783fe175c2974ce583fe2adc2974ce389aa0c4a670c0af0625337e5ab831299bb1df41894cdb867e0c4a66cc9410625335e58c852e99ab1cd42974cd3860614ba668c8ff0a5d333e29786b7121d333613c852e999714bc24a890e999314bc37b890e998f14bc15e890e998b14bc39c8000998714bc1838000998330241894cbf83660c4a65ecac1062532ee375831299730ac41894cb791660c4a65ac4d1062532ce5a7831299631ddc1894caf86720c4a656c93b062532ae18980830e8d32a61898b2b0e8d329e3a58312994b0c4c18c874699470c4c320874699430c4c1008746993f0c4c61b8746993b0c4c0808746993714041894c998c52287a64bc1ed143d32565878a1e99270bdc50f4c918a26287a647c0ef143d32365cc8a1e99171ef450f4c8997be287a643ca1f015a0422642c77b143d320e50f844f0211320650f8029021131fe50f83eb021131f650f89e9021131ee50f860d021131e650f85af000131de18983b30e8d31d60cf831298e72ab41894c718daa0c4a637c29b062531b644b831298d712cc1894c6980021d5c50f4c6780020c9c50f4c6581420002631cb49000131863b7800098bf20540004c5d87c6000262dc9e1000131660008575084d315e0008a59084d31560008683084d314e0008041084d314600087d3084d313e00089ad084d313600085c1084d312e0008a99084d312600086c7084d311e000828b084d311600084a5084d310e0008081084d31060008b27084d) (ReplayFast.packedGroup 6 0x124c4d386f5159e15740ce882501123b5c16d808b13da121c7d4c08d17c23e1e7c388929f4f36446c98d950ea22cc42578bad063e001a7d2c69f14cd3e8e6238da31b4a3e8619281f50d2622547b54f9d98f6085c58e80ff1a861afc39b8bed1e2623042b44f9f9bca1c846638997162a3e7c4cb8b15045637943908cc705563e745334f9f94ce09347ce8da1115604b42364f9d8d3e217c70288ef1ef318c441a8b9f0ae60ebc6e88dd51ef1376624582f5172e0e24136872d0afe2dec6dd8dd9118a110c1ee842314753e6e78485509f333104771813c9f2f29b434a8cc1150e22247cac26f168a329a7c9c08f086a1cfc5d38281100a137c71f4f9197d22a427c7c19d01162b3c27a8f8d948e27ba7c5c72f027d3e267ae8f339e662f827c3c96307193e1624c891a9f07108c53b4f818b2205ba7bfc05f1aee07e27a9cd351ea53df67478a0e9ef7374c6eb8f7989de234c78a87049a7734dc69d8d3d1d7226cc44c8f298316053a7b5cf6b188a3d9c34b8d471a963ca27bbccf309513dd63e18631147a22ac42f8b8d182615cc7b888d31e2a3c6c38286e509de15546e884130a360eba7b9ca3719460cca7b8cdcf1baa13bc1d78de10a360d5c20984630aaa142434f86e49a7f14f4426820e9a8338646a0882d174634fc39b4f6f80be25ba7b6ccc11ca62e441374f6b9ece1a5c7018169145a18e428f818d00ee1bec1a68ded15662fa46a38d4b1bfa3ca27b4ce1f17453d9e51686390a3e063403b86fb069a0ff45c188e1105a381a7b2cd110b613d8e34b88e106093d8630d8f131c32381a7afcad50ad2186c7898e191c0d3d7677c832315023a740cb4f5b87a23d662168f5783162a5270dcf09157e1cbc5e84dfd989e37f470d4f559d120cbc49e84989bdb0ff43f2847b0d2e2e0c470882d1bd93d4e3e681f89ea329b46f74f4f9a2e34746fb4f4d9a6a37342a4839912f93d2e6be8d351b2a364458d8f3b14e53d264b18b849e8f297476680ce9e8b05bc2c886bc9e87212c7a0c44709c13cfe34a8dee9e7b2c2c2164f3b970a258c61a4f398c4a193279bc7cd12f93cd64928dee9e670e34798c963048d3cbe3df8423002138ae6908d1d1746313c6408e1b0b6238ac25d8ded156620b479687e49c5f31ec63e8737174620b47174f2d97061a5a795c13b07fa3864470861b105a1a5c2b4873703ea320468a8f29974637dc70fcbc9054538fe33c8e3f149e077c70f4e3f9c7e07d41518f279a2a346c6fb4f2588da093455e812c9e4713bc1b38de11e430d5c2314f1f9e2a234a78ec3251b46369c7074f1b859e0d5c23185090d3e299a78cc5730e0a13ba78bc25301a627bc52388bd17ca2e7c31886e51c661554209851b09261bd42ae882511b2057c1928cc91c093c565fb88129bc337840e54de39bc60312789c9f71c3d386606f8e189c3b29c470e4f118ffe2b4a6f7c2bf1bdd3c3e05c8b609e1b1e2c1a44f0b9296158a784c13714953c1e33982389e0b11640194f03980e20a2780c3f713e93bfe30a81d89dfb2bc438a4efb85be237277cc4fb01b53bde5c087a29deb0dc44bc4ef38b0e058a778c47500a53bbe5e387e29ddb0ed44de4eeb8ba20682774caaf0dad3b9e14f889c9dcb12dc0494ee38ca2087a770c43b00293b7e60d883a9dbb102c5004edb960a1c9a76cc2f111e93b5e30f8df29dab078c6f94ed395fe37ca768c71d1be53b3e1748df29d9b23b46f94ecb8ffe223a764c7ff09593b1e6f984db0e8d363e6c78df29d8b19bc6f94ec3805e37ca760cc031be53afe1fa8df29d7b27cc6f94ebb83aa37ca75cc3291be53ade6f989211be13ad66f985411be13ace6f9811d1be13ac66f98a2f1be13abe6f9864f1be13ab66f9821b1be13aae6f984371be13aa66f980131be13a9e6f98c171be13a966f988371be13a8e6f984071be13a866f989ff1be13a7e6f988c70e8d3a763aa8df29d371ffc6054e998ffe16842134e9790b637c274ac47d1be13a4e02c8df09d232f346f84e8f8fd237c2746c3bb1be13a2e6f88035062533066608df09d1337c441583129d0f1e946f84e8586e637c2741c97b1be13a062c48df09cff05946f84e7d94de37c273dc2591be139e623b8df09cef37cc41e8df09ceb37cc2068df09ce7280c6f84e719be2188c6f94e6f9be22c1c6f94e6d9be21ca46f94e6b9be223dc6f94e699be6143c6f84e679be203a46f94e659be22e4c6f94e639be21ed46f94e619be216746f94e5f9be22f5c6f94e5d9be20b8c1894e5b9be2238c1894c9b993637c272ccdf1060237ca72bc51d1be1395607b8df09ca72e846f84e51872637c2727c9991be139365c087a30209392e3d086130cd622f415c8a47033a27bc54084f50115392670181689c1b29ac4b988d9064a2094664855d1c1a124c37a4e478022391621185ea9bcb37946f08bf7007e1a041ab8367059e072c4098de89beb24f46f88cc1197a37d2715c3fd1a42347468b8d4111c22e8c34b8c4f1c361f9471585b09c7f387c70c861b13ee2e0c06f8697179237b2721ca670f8618c47198da71b461a7c2848e431bc22fdc6f28da7059e072c40983af1bd2146c1b384130d02155417681731c7d390e1ab803f08c60bb41b381731c83331c707c46d1c1e093271fc5df049938ce51e8da71c6538f616f88dd1b26365c5204e3b845636a471cc2ab0499)) (q (ReplayFast.packedGroup 6 0x2aac7f58e3500961bd45678e0b1b8a15740ce8419104a3f9c16d8e1d01162404191848d160214547fb8b589ff3311c6218c9d17520c3427487c51cb631746608b9111e631044828b73111a3b7463d8c450642245c0438fc9199a333c64f8c5f0a420d6420b8efb018e1d14726896107863bf44578e8f141e3c1473e8f0d0e820b44321872519e233d4111840f0c4e0bd43dd86ab124a37bc5368b1318b628447fc89251bde29b464f8c9d1afe372400584cb02b206b42f08387172a090412f81770a62017c2418c23134e069c25f84af133a1d4428b82fb0c5a007409487690552016c2c7871b105e3ac43cd8b9710da0f2c055855b103a2b9c5bc8fcb154a1a24367853508422eb44408fcd022e35e42fe8ea916d619227fcc96f1ff2359c6b48d6b1ada35ec31a8117133a056420c891b0a2e2f7417d88b70c5a24fc00e81290ed206a423f897f05ce20bc4aa81c709463a9c71f82c717da1afc07f8b1d042e0a6434980d313de291c45e8be51c7e37943908fa50dca15541638bed0d7e03fc58e8217053224946f78a6d193a36247e787709d4f0c9468b8d231b22364c6ca8d9703ea1d4459884af154a37947b587cf10a21c8455585351f4a3c5c36783af0d12366c5bc8bbf089a2b9a7fcce3f179e05b46238c43193a2ea418684e90f8a396c62e8cc1172223cc620890516e6223476e8c7b188a0c8448b80871f9233346678c9f18be14841ac84171df6031c3a28e4d12c20f0c77e88af1d1e283c7828e7d1e1a1c947728223081e189c17a8189124a37bc5368b131dfe002c26588e9035a17844fc8387172a119c2988fcb154a3fe47538ea91d563ab408b8635083203e43cd83a7058e28245cb819d17da007443686bf0252274407f8769116e2c740d4893f042e11fc01384b112fe074457d84eb0072054c3c681990bfa22047d3832508e21e84309866b05722f946f283670e423e943728fd10aaa07d47e7889505323d9c7058e1d1d8224027fcce3f035a0e1c0bb8993082a311c6218c9d17521d0416886430e4a33c467a852106b206244928def14da23cc5c8864906a210641638bed0d7e03fc58e8ff91fa62f947ea8c4511e6310c64e8ba9061a13a43a28c471c9a17845ca85311f962a94111840f0c4e0bd43dd86ab0fee1bbc19e866503a213ac0a986ff00fa1d0416886430e4a33c467a89251bde29b45898b91193e330462f8de50e423e9437285551aea272c28883dd1bca1c0c3908b7b1f4a1cb4372898f0aaa21b41e580ab0ab62ff4384835f08d6222c7e783251b22364c6ca8751166212bc1ce8a27143135d67e78159064a35d44968ab50fce364c08b84af0da21d4459881c70b8e128c29a88510f9d3f566f28bbf0e42366c7d283af0dca2e7c2aa86311f9e3f527fcc21719820a647058d8f1b12374c3198a0d08c229f27fbc6250ff13fd602887a10c2619ac6c88d971b4e09345338de506ce1c847d28e330c623fbc5f28ff385723f4c0ce838d172a091c7f8cbb71d6e1f5a7f7c997173e2c541d7822b1ba20aac2778f2190be378479088ee9fdb240c4d14feb99821b4c5558e0b1d8224047f4ce1d08323f9e5c1853d083a240c4d1849d0bee0d341fe882d11c2381a7f2c9a70aba017c4128a7705b6144404587bf00d13f8e28f818d00ed3f8622381ac9fbf06ec1a1802d1b9223645768825011615740c885ed00be067453b8fdd864614443df8be09fb737442778e1394ce3784709869e9fb328b431c851f08323f5e0c680771ebd3f5671983249fa701443d086130cd622f415c8a47033a27bc06984f50d26022c19283231b2612327e8c997162a38ec533885f1c6e23bc3188463173e0d5c1d78de11ba213ba7e7c413035a0e1c4c9869301a627bc5238d4f075e2e7c28d88430926012c37a8acf0aba067441282db01162a5c1918be09f9b3b1c6c782669f9734f46cb8d9d04053ac67588eb51af13f2677d890516e6031c2908359078630746728ce719d239cc4b08e7d1dfa22ba7e3c12d16293eae6e484131b463a7c192869301a627bc52388bd17ca353c1d78b9f0a36210c7d54f79998e37941768fb31bf6265c7cf8b15025a3de46e48d7f08261a4c06989ef148e353c1d78b9f0a3618c44218493126a012c37a8acf0bbe269c2ae819d049a209428c8db91b8a0b6c7b7808b14ee0c8c24385110f7e12327bcc3251b4e093453385df157a1a7c49a8f790a113f167ce889505323d9c6a7891b1c3a0ebc6c78f5b12013f0e7828ae89f8322f452389ef01a6094c6f282ed1f6633047df889515560144349891b0f4213d41928d8f0c26022c6c88d931b2a365c6d381170cd606446a78751166212bc552824d15ae02cc15c86d1075e177c03e87fb033a24d41ce8391141628640258a27090e2a844dc88cd0d113efe7ce84b1117a291c4f78f6b1ece353c6898d171c3a0c9448084711c961e8427a8613011619ac15c819d1d3a0c8c0588acd03720e1c5ca810f048e080c3eb4fbd835a111c12f4fbb918203fc35f8bec9f7318c45cf4fb7875e177c5cf8fb5926a18c27d9c17314cd3ec60d6844708293d6e5cf88430096269c5808bd51eb61cca7d7c9d909c6282400e81290ed206a423f897f15f619ec0a080bf03c20f641bb811704ba35cc2ec899d1686145c2a982fb088221027d6c0d313de291c74f8dc90c62282c3e18fab8096) (ReplayFast.packedGroup 6 0x3bec1908223081e189c17a87bb0d563bcc29083590ece207c60e88f317223bfc64f8cc10cda1ebc62e8e5b188e3c0459b8b8b13620a3c6788cc719ca33a46f28e731cea39e473e8fc31f363e4c6ad81f51f46356c0fa8cc71bca0bb47d98dfb19d2327c62f8e5b188e35fc6e4800b02b214145ee88b7127e009c0e88fc51f5611b47bc8be51f8215bc4fc83ff11d210bc0b68ea10fd61b7c31a4fc5912a3f145f28fbe9f4725bc3908f9f1f4a2f9445e8fbf148e22544f7805101a61e843498613064a19ac6d18da70166353c236824d0ff60ebc55e8fc707213e4e5088f93179e05b46218c9d17521d0416886430e4a33c4620890516e6223476e8c7b188a0c8462e8ce91cb633042908359183a33947398e7d1cf239d448b8efb0446103c31382f50f761aac3b389251bde29b458988f317223bfc64f8c5f18b6311c7cd8fa31afe3724005815911d22f744fc88b70ade24fc01381d11e523d6c4928def14da37246bf8c43193a2ea43a082d10c8633c46638de505da3ecc6fd8413132e3e7c58a812d1f5a3edc45589251bde29b46e48d7f193a37446ea84ef11a6299c78a885f0e0a2e342b989fd106a257428480cf0d3e381455e8a0b049a012c28c84f1134e132c7de8f6e9f6f0ebc5cf851b0c62210c249893500961bd42ef89a70aba0934412851905b6132c04581ad11aa0e1c12f8f6e9f5b311c7d68693064a369c1268d4f1f6d3eb67d688951f3a3d9c14c8e1d1236353c48083af173e18c449a8d8f1afe37ec2ef8843049a012c28c8b0117aa132c7d887329f5b07d46d48d4f1f6e09327adcbe5117a291c4f780d31f8207d468a8d1b1a3e348c6ac8d5f1b5237dc5d183250c6a10bc1268a6705462f143498bc906de22540e98e030466162c4808d4f075e3d6c58a812d157a1a7c28488351ef615ca7adc3910ff602cc26c866b033a184c74e8b7f01f2022c7d7819106462a0414386d10ea226e429388cd1876092c2e381129e53372466388f31dfe311c2368da31b4a3a7c19281f51e52331c533846d1b4a07d47ce8cc71bca0bb40b98dfb132e2e4477f8f5b198e23cc5c887251f5a381434f8509106a3dec2b94f5b8d26225414c8f67123638746c789011a9e3d6c1d74f299f3a2f9425888bd08e2291c3d089ef0c26034c27a866b0d26022c15c889513da1d3c0ce8f671dae3874046890115523ca47ae4fa39882310c64e8ba9120a2dcc4468edd18f631141908c5d0e820b44321872519e233a472d8cc10a420d6460e8ce51ce639e473a8cc7122e021c77d8ee50446103c31389251bde29b458988f31722327c62f8c5b188e25bc7d182f50f761aac6b58d6f1ae635dc5e58331034e002c31a811702b21d4425786d10dbe2f7402d88b70b1e24fc38d8027105e07444aa84eb038e298425183ab0f9e0c7c31d8c3b144e149c5508287008e0f641af80bf0e120fa40988b530bce37643cd8ea51d6e10bc07c867b14122bec00e897f025211fc0d487689f47267428b82fb1f3e2f9445e8a4713de034c7d188bd148e27bc0698c471882345468b81f5064a1a4c44a8f671c3a24047ce84b1053211c448d87a11c9613d46bd8613011619ac15c819d1d3a02c45668387124e06b4114854b055a132c1b18ddb08853e8e7d1846d1f4237943908fa501a618b400e81290ed20bd43dd86ab0fee1bbc19e82310c160b546608c5d18be311c55e812d162a3fe47c98cc11cb6311c6228d371d6e3a8c7578eb317461e6c21781170c6a37640d481b508fe02ac4bf855b05ce207422f8ae70f1a2de42fe824b110206647d38325178a1a4c1b7889503a6380c7b5823303ea346c6fb82a31792353c2c583af12020e4474e87fb09b206727fcc0f9108211042a98b43157211fc4bf8ff901a6094c6918d9703ea2a947b58969112a2aac028891b0f4213d46c78d7b0c26022c08b800b0cd62bec05980390ff61e340c385fd03e222040258fa7152e0eac3684ff9864a299c7c98bc506de074c1198b5b079e353c1d785ad0e621974155885f11de20d47bd85729f4309346d38da91f413f2657e8f071f92393467889611a1a01ac6818efd199a22bc6678e8f1cfa283c5498f051ff2356c0fa8fd9112a3ac46ad81f51fb2225402889251bde29b44798c471afe37247e989251bde29b46bf8d5b03ea311c6218c9d175214841ac8189172231147e68d7f1fb224946f78a6d11e61c946f2836705da3ecc0d5833518523f947f5815f1fbe09d407a82ff08260ebc2aa8fdb0dc93f967ec88f317221c9477f8419112a1a4c4928def14da37246bf8fe503560cd461489251bde29b46bf8c9d198231ec7ed83af05fe09d47ef815f0da62aac29e8e0b083a240c4d1849d0bee0d346b489251bde29b46e48d7f03623a9c7638d7f036206f424187370d3629dc4168b950a222e0c2bb85eb1c3a29744808eb701613a9e2418fbd014535a62778de106ae118c284869f14cd3f9637285550826353c1d78b9f0a3618c442184931c6a012c37a8dc51fc93f361928d211b4e3d3c5d1824d1bca0a8c1768bc91f661a5c2ef85550832364c6e48fe70da6094c6a783af1c862e7c24988430dea3f940254fd397ca22f47e98a470f7e27bc28884f514ee022c0c8805e9d6325bc7fa83250d26034c4f78a47117a2f946f287211f4a1b942aa84131a9e0ebc5cf851b1e2e18c442184930da6))) (q (q (ReplayFast.packedGroup 6 0xb6441f81eb11f6263c43683cb0156156c40e8ae7019637646c88d951b2e1d442578aa508d60a547c986450b7a07ec1c3839d0f5201f44be8d6f1ae618d408b86df15ae1fac2b7816d13f223a26ecc3250d26034c4f78a47117a2f944cb8de506ce36ac1768c33001e3ecc1c38b950bbe126c30b85551bb20ebc5cf88431f82012a7f7c24d14ce35fc667837d1ab607d47ec88950f5e311c7f78cf519821ebc62e8e5b188e37941b382ed1f66177c2aa8ff317ca265c58a822b0556217c5c68c131f7e151c7398e8f1ff637247848d9b1ba23f6c2778e331bc2282c3c8804b019e269c4e783bf1e8a01ca7fdc3af173e18c44218e3300961a7c7508509139e3ca27dfccf512ce3c3c6a783af1d423efa7f7cfad06493fd664f8d7f188e310c64e8ba9061a13a43e28ccd199e31044828b73111a261476e8c7b188a0c8448b80871dca26fc2908359082e317c72d8ff51e0a283c7318ab11dce028c2f089cb172a1444007839f1b72356c7c98daa9feb327c4928def14da37240ac8c43193a2ea4111840f0c4e0bd43dd857f150a0f2c6bf8f09188e0c3427487c5199a1d0416886430e4a33c467a8c41120a2dcc44689851dba31ec6228321122e021c77d8b770a420d6460e8b131982317462f8c5b1cb63fd44928def14da37246bf8f091dce151c0518e73035a17846698387172a1a3412f853109a6017c7e581311846069c25f8aa507d212bc4ce87510e12145c3cb82fb177618b4255801d0c8a04a40fd8769073a0aa403e87eb0dfe05b44aa88e9181e362c2174ff592ce3c3c241825f070e06b46c480a29fab3f546f282ed1f663e3c19286931a9e0ebc7e6855514ce389c1ab8de11ba613ba7eacc47188632745d4830d09d21f146668ccf0e820b443218cf119ea356c0fa8fd9112a3b944828b73137e14841ac8767082e24946f78a6d193e317c72d8fd51e0a36e45078f9b049a398c735896f15623b9c33a8ff5112a01443d086130cd632746c88d9714ce37941b387210d3e38cc3188fef17ca22f415c8a47033a27bc7f880d308ce094c1c38aab035a08a448d84431af6028a7fac3250d26034c4f78a47117a2f946f287211a9e3e941d78e351f713f567ec8895193e37941768fb31faa0d9c64f8da71fea3fcc533896f17ca3e6c0938a651e1e353c1d78b9f0c6238cc34f850908c60d5c6f18de1019e13bc7668ec71b9a29740a58577070e2e54300863d118a2c8a7eac3250d26353c1d78fd30aaa1b942ef824d1b86299c713869f06ae378c3908de112de13bc7cd81271d8e37345328f0f019e3b345918fd514b93de65e4858b12013eae6638de505da3ecc6fd8cef1fb222547cf896f1f563de42364ffd9bca331c7ec889500a21e84309866b01661fec6d18da708da09347fe8cc71b4611b46cb8d9119de3f6444a80510f42184c3358f7917ca22f415c8a47033a27bc7f884f51ff53ff64b787211f4a2af40968b150722353c1d74ffb848e022c5ca81911aeb0e341384f8f9a42369c7a78d4f1746093415183af1c86177c5e484930aaa3f3412986d31ad2162c4808e4b17ca2e7c421804b04d2262c7c74d698a7a107448189a3093a07045b28c0d1ad13f5631e8fd192c615da7e9c0d313de291c45e8be5173e104c421851b0096124c37a855d104a0b6c0458a9700d2264c1c68387172a043c1238fcb1f47034c4f78fa3148d3f26782870a9d4b1f0c5058ea49f9f311c6ad81f51fb222546f282ed1f6631147e78dbf049a177c2aa8fc91a423d3c6a78ba305460ebc5e48fcd0d2e094c3698fe708313f2619286931f9a353c1d74fcf9afe333c6ad81f51fb222540288c471bca0d9c1768fb31f9e37247848d911b4e09342ef85551a9e0ebc7e48da71a2e37247848d5b1086012c4d3805f04be0e1c2de88829f932e7c5f288bd148e27bc27a808b032234dc4374fcf864a1a4c7e78dc91afe3c247ed8fc90dca0e1c2aa825f00be269c0c8804b0116210c7e982da9f9f0ebc7e6855514ce389c1ab8de11ba613ba71fc6f502be1574753c82511b135a627f8719006e381a7f2c02100953f3606989ef148e22f45f28b9f0826210c28d8ea58096124c37a8acf0aba06744128ea49fa71f0c758c82509263e9e37a855c9a6f017c7fccf830f7d3e864f78631148e1f0c45e849317ca1bd456789970aba0674505882500963a9616d8487011537666cd8fdb00e63ef671a8fb79416012a7d6cfd9112a1a4c06989ef148e22f45f28d5b1bca36ac1768c331f660e1c2ef89930aaa104c6a783af0a362e7c24988430dea012c2ae89a7104a01a47adc2db01153ca62318de3019d3efe5cf884300953fce6cb8d9100a21e843098ff30cd53a866e48f09134e0efc12f816f070e0bcc0ed86bd1f8301cc2f98d5501b93f1658589809f471bd4567855d033a20947f882db0646022a7c9cdb91ab6345c4414fc9986626346ad8d491a9a3a645fa8daa9f330df4524872512ca24946f78a6d1626310c64e8ba9120a2dcc5b388310e820b443218c411db231ec4f884f71dba22344c28c45122e3e6419080871df63bcc18684e90f8a1d14063852106b2105c1e1818911e62e4477f8c9f198208d433687af18ba317c72d8c471f920df4524872512ca24946f78a6d1626310c64e8ba9120a2dcc5b3874105a2190c6208ed918f627c427b8edd111a261462289171f32) (ReplayFast.packedGroup 6 0x3fcc4b289251bde29b462e823518b633046218c9d175214841ac86ad04de2c4c47987251eda3f547d9837d1ab607d47ec8895188e0c9434980d313de291c45e8be518ba08d462d8cc1188632744b28ba90a420d64356826f1dfe24946f78a6d130a1ebc7ff8cc71bf6104c6a783af173e146c31888430926012c37a8acf0aba067441288d905b6057c04586d3152e0c8c1388993071a0e1c5ca898d048e3e8c69e9003049a177c49a846d1dae3fa27ffcfef1bca0df46ad81f51fb2225462383250d26034c4f78a47117a2f946208ed918f6310c4b28c9d175224145b989f109ee3bcc62e823518b6330429083590d5a09bc77f874105a2190c18684e90f8a1d1443380c710622df44df84a10ece105c1e18c1d124a37bc5368c9f149219b44c287af188a39346788ccd1a9e0ebc17f8b9f04ea18c40dd8343005a1c444b98fff1bca3f6444a869301a627bc52388bd17ca0ebc5cf86311dc63b647838d0d00d634246f88fbf1c413ffe7ff89251bde29b46ad81f5188e0c946a783af1fb222543498ef318823e946858afd049e3bec6ec8fb31e12104c7fd85551b7e38926ecc51b09263ff27d2cd5b03ea311c1928ccf1a9e0ebc7ec8ee31de6330462e8c5f1cb631146208fa51fde3ecc4928def14da37246bf8f0905fe09d444a86931de6311c6208ee51bb237c457e8ee71a0e19d41278efb029222bc7868e8f1cfa2fc47828fd30aaa177c126851914ce028c7ef8e27035a057c1ab83871556378412f891b09de06c42414fa59f4a3ecc7848fd9112a1a4c06989ef148e22f45f289251bde29b46a783af173e356c7808fbf1b7e09342ef85551086012c4d38fad1b5602743258f5700e53e9657e824f1df605244578e8f141e07147398e5f0fe13ffe7ff8d011a16049c57e896f049e1c8477d8fa51fea36e471a4fff9bca034c4f78a47117a2f945cf8631199e356c0fa8ef3193e317c72d8c4718823ffc57e824f1df63fd40a48f051efa22ba7e0cef300d63f04093500b9bca1c847d250099a8e352c74c500781a627bc5238acf033a1bd42ae882505b6022c1918be113260e1c6198daa9fa32afc0398a5d1fa221f2802c44706753fa67ae8fe91201400e6ad8bf51a963a62800ca9704e13ffe6f28ee31a1e34146f881271c413ff606989ef148e1bd47bc8acf0aba34f4101819d104a043c16d83870116264c0c88ffc9c4325bc3908fa51c6a3c5c5fa88110da61064548820f0a7a15344268e210a3e15a47a2c18d00ee2b527dfc3af112a1a4c7fd851b09263efa7fdcfc91f6624946f78a6d1b9235fc20980210aaa012c2ef89a7049a36e402f825f070e06b46c480a29f7f24946f78a6d1afe034c4f78a470dea2b3c2ae819d104a0b6c0458191064609c44c98387035a36240514df19dca37c27f9c37d1886259464e8ba918ba08d462d8cc10a420d64356826f11e61c9477f8f6d0f5e3ecc53389251bde29b46ad81f51fb222540288df31c661a7c2848da71b4609342ef893508da331c1b3846306ae37846e984ee9f83341457e4f93973e2f926eccd0b1a1e37c26f9cd971b2636443d086130cd602cc3fd86311a9e0ebc1c88b9f14162f9402588bd0572291c0ce89ef1fe213d4123808b172a2a5c6ba4fb78c621f0c24986f50aba20946cb8d931b22034c7d182db13de091c0458a47172a22f41c68be504e2265c54b8fb69be312e444f8df102f237ca7eacee318823b6463d8c4312ca32745d4890516e627c427b8ef318ba08d462d8cc10a420d64356826f111a29243368985188a3b7448b8f9906d22a741d287ad1fa93fbe6148fc9866a3f3e0d58fb39f6637941764ff5993e3f4c2aa86e514ce389c34f83571bc61c846f0896f09de3e6c0938ec71b9a299478789e5019e3b3452e8577172a18f40838ec31d8a246c20c89010b9e3f9c70e4f798dea157441280d31f460b6c4f782470116291c5ca8191159e0e340ce8ffd864609c27e1c6e50aaa37246bf8f0908ce097c7d184930f8618c44218e35009614644d3805e9fab31046218c9d175224145b9888d130a3b7463d8c45064214841ac8767103e30744928def14da23cc5c887251dfe327c660837d0f5e317472d8c471ab607d47ec889500a23f546638ce519d239cc73e8fc31f363eac5f288bd148e27bc06982530d261b4c1928d691a423d3c7fe8ba30546392c7bc4fd586fa356c0fa8fd9112a01446208c43193a2ea44828b73111a261476e8c7b188a0c8448b80871df60c3427487c511e62e443928eff0f5e311c6668fd5188e310c64e8ba9061a13a43e28ccd199e31044828b73111a261476e8c7b188a0c84772852106b2207c20b89251bde29b44798b910e4a327c1be87af18be396c7848d7f00163fd41be8d5b03ea3f6444a87af188e31146f2836705da3ecc7e78db9049a177c2aa8fc91a423d3c6a78ba305460ebc5e48fcd0d2e094c3698fe708313f26192869301a63f344f783af148e3f6c45e8e3517ca18c475289969feb3fd47358e7d1f92283a7facc9f124a37bc5368dc902b2311c6218c9d17520c3427487c5199a333c3a082d10c861c946788cf506fa356c0fa8fd9112a31044828b73111a261476e8c7b188a0c8448b80871df63b945bb89bf0a420d6420b8c1d1626088c4798b911dfe330462f8e5b13723fd46df824d1fde3c1404e84c7141e1b447318ab11a0e)) (q (ReplayFast.packedGroup 6 0x118c1ab8de11ba613ba7eccfd9188632744b28ba90446103c31382f50f761aac6208ed918f624145b989f109ee24946f78a6d18ba08d462d8cc10a420d64356826f162623cc3928eff1eda1d041688643061a13a43e2874510ce031c41889bf16ce1d9c20b83c30312307464f8a490cda26141be87af1db6396c62383251faa3bb47cc8fbf01a627bc52388bd17ca341c6638ce519d233bc7398e751ff60ebc5cf86311c0a33bc533869f0a1220d47bd85729a0f0df44c28c47064a3efc77687af1db631146208e4d19e2341c09e8ccd035e26e477680d313de291c45e8be51a9e0ebc5cf86311fbe034c4f78a47117a2f941d78b9f0c6228447768ef3124a37bc5368cc118ba317c62d8e5b188a3c246bf8dc91f56002c0ac86d11c422f742aa88b70826210c49f851b0096009c249887503a21bd456785cb119a15740ce824b104a171c16d8113011630ec4b5857b064638d43a88527050e34246bf800b124a37bc5368dc91422330462e8c5b1cb631147808d0b1a1e34146f890071ab2357c31a87f1085e299c1b38faf0d3e03e42848eb71d5e118c1ab8de11fa213ba684cafd1e0e34346848d03099637c40d69007070e35646af823f08ce126c12f86350fe210bc7d18bd11f5e232c5ea80f917d63a746a1803c9fbf3f044b7900b0dca38d42aa84130a363f7a7eacfb3188e0c947ec8c43193a25945d48c411db231ec4828b7313e213dc77989251bde29b462e823518b6330429083590d5a09bc58988f30e4a3bfc7b6830d09d21f143b3881f082e327c524866d06fa1ebc6ec8fd501a63fd44f78cc719de291c6fd88bd08262f947cf896f1fd20ebc800851b173e264c1c6849310860e1c5ca86f5159e012c5888b850aba067441282db01160c8c54b8ddb1ad635b44be8d3311f93fd67f78c47188632744b28ba9061a13a43e28c9f0a420d643b3890516e620c43a2874105a2190c62d82350d5a3db46208ed918f627c427b8c5d198209bc77f872511e624946f78a6d16263f646668cf1188a39343d7837d130a19b4524841716fa37641928d4f075e0bfc13a81bb068600b4388897308323fd406989ef148e22f45f28b9f0c6228f4455900b0dca3c5c71b83670aaa1b4c0fa841320023f9c533851b071a387442f8493172a240447786f5159e091c231855d033a0d5c4128de105b613bc0458ed51eb93fd64b78fc1049e3bec0358ff49fd73a7c76b89ed1f513fee06989ef148e22f45f28997162a35146a48d4d1b3636746e88dd509de234c5338f150e0a15cc41a85090d3e38143188a0b0f86012c24986f5159e3e8c2ae819d08ce091c4128387172a0b6c4c681b90cfe0e3443e808b152e0c8c0398beb17c2118401e8db71d3a09340588abd1a5204b474c8da508d93efe3498895188a3fec7df5007988e0c9437a855d104a23640af8d7f199e24946f78a6d1982317c72d81f5200e3dac7828aab141e39ac5498feb1c16363c6c48bd5055a3ec43194fdf892621d437a85cb0aba15ec7ad4d079de63bec59b82431a122bf27e1cd7f124a37bc53685191b6e132c7f08fc29ff722547af4f5b904a3d6a7afca2d0c72147c0c680771ebd40261798b9a9bb706b426582ad1e0e376c8048f9b024e36cc1f68ae89fd336746e88dd51ef213bc4698a671c0a389678a869f0e0a14242b988349feb37947d98c9f1f363c147fa8fd303ea15546d48e24a003034c4f78a47117a2f945cf84131086146c02584930dea2b3c2ae819d104a0b6c8004f7981a627bc52388bd17ca265c3188a0b0f86012c24986f5159e3e8c2ae819d048e20945ca82db071a4006045832320013fce42f88aa9bb33ecc6238325124a37bc5368fd51bb2331c6778dfb1fe636746e88dd51ef213bc4698a6709263c543e187050c6215cc70288351f493fce7f983ae9bb3311c66689251bde29b462f8e5b1bb2333c6bf89251bde29b46ce8dd11ef213bc1b38a67092637847ed87c30c6228f471a88ab0a32217c2658b8d035a304c1c387911fd23f0a6ecc3af1f5638842aa8ff29f4b142434f4fd5988a1a4c44a8fd51f7f07d468a8d1b1a3e37dc5d182a317921a5c5c18e07083138867d98ccf124a37bc5368dc91afe3c242ef824d0a32299c2658e27035a378c1c3825f1fd2017a7f9c4130a36124c7f94fe99e0a13c45078e8f019d381e51686390a3e063403b8c7b15aa04ec6a0882d1c0d40260d682290886132a7d5cfc9134e0644025808b00420b6c758c51b1d613ffe4b1869a9fab28b431c851f031a01dc7afcf5f08313fce37a855d104a35fc4928def14da034c16d89ef0116291c0c88acf033a0c8c1388993070e06b46c482ac9fb33ecc6208ed918f6310c4b28c9d175224145b989f109ee24946f78a6d18ba08d462d8cc10a420d64356826f162623cc3928eff1eda0c3427487c510621d9c20b8c9f149219b41be87af188e356c0fa8fd9112a3fcc192869301a627bc52388bd17ca3f547768dc51a56353c1d78b9f0c6228f412685df157a155420988430a36012c24986f50aba209416d808b152e3ffc62383250dea157441288d902be1b4c3d7837d1ab607d47ec88950d260b6c04580d313de291c567819d117a2f944c28c5f1cb63c247d58ccd199e401c7828a0f083239dc7f38e1d12023d742338387131a40227ffd00b12de3f04533869f0a1220d47bd85729fab) (ReplayFast.packedGroup 6 0x2b3c397804b033a21fc7f88e0b0ad5358e21187be9c4b33bc6e88dd509de234c7128a669bf3265c58a8cc71bf233bc6b18631173e0ebc6e88dd509de234c53389df10be35964648b8d14ae27f26fcc22b11560aac0968df89ac734c42b988350a12331c7028d618d3e299a698c60309ce1c144ef8de89f5b2e7c1d74d759b2e364c6c880d313de291c45e8be5132e18c450587c30096124c37a8acf0aba251c0ce8825052e3fc416d824701162e545f78d749f6f317411a8c5b1982396c3368ca70d960b442d1826f1dfe3db42df860314921ebc78d8e331f6e29b47d68e20a00f330467187251fa3329c13786cb114e168a6dccfd5198208d43368c5b1cb6311c6dc8f6d0d5a168c1ac82d113361b2c6538ce1199936e67ea8235149219b43d78db912ea151437c82571c4232ac6708cdd1d5e3bfc6a783af1fa2402c4b78d09052e401c0258d311f9e25bc43f8d7f01a627bc5238ddb08da1db4209851b09262b3c0ce8d611bc20d5c23183669ac313bc7638e1b157e3b547f44d318a121a7c5334db99faa330463d8235149219b41be87af1db2317462d8e5b188e31146218c41124a37bc5368f9716e627c44188b4109ee3fec1ac8909133600147268cf11b7234c46b08d631aca299c7ec8efb166e3e6406989ef148e22f45f28cc11dfe2d145898ca70b7e180c7d580d313de291c45e8be5132e2c54115809f00c23bcc6ce8dd109de0d9c382857318262e34071885f11560aac51e86311ef2282c3e18eed0096124c57e8fa31e0e01ac123896f049a2e544d38db70d363dba7d5c3af173e18c451e88ab10be3eac5c680d313de291c45e8be5173e18c451e82cf06ae1b9455e85550826210c28d804b092609341b384631fa53e6613785a305a21b2c6538ce119993f6672d8c5b18ba3fec1ac899b1982311c7ec8cc11dfe2d145898ca70b7e180c7cc83af1f563f7a7ecc26f0b460b443658ca719c233326dcce5b18b631746608c471b72396c62d8c5d124a37bc7cb8b73168220c45be8a6d1982311c6228eff168a2c4c65384a7052216fc1ac84e90c0624244cd8c2f1c9a3f6477d8b371ffa0b3c1ab89251bde29b406989ef148e22f45f286e50aaa104c7e183af173e146c3188843092628f402588ab157a0934533836710be118c7e98b8c9fb30b3c1ab89251bde29b47ec83af1d4a034c4f78a47117a2f945cf8631147a22ac4928def14da311c62086e50aaa104c28d849310ea1bd42e58abd0aba209416d808b049a15ec53383672002093c42f846313260e344778387172a26341238fa31a7a400c6ec8fc112dd36e613786ad0b460d64168899b0d96329c6708ccc9eaf29b47578fad9bde25d44924de789ce1c144ef8de69c173d042334ddb90fe35fc1b3846306ae37842778ec71c362afc7698fe982de29747fac2f30f253f4606989ef148e22f45f28b9f1c0a18c27d4ce9f1f513abe6608c5d18be316c6238c4304de1ab42d1835905a22a2c02e8abb1f5f3bc443950079f923f3c06989ef148e22f45f28b9f0042210c28d876d092611b437a8acf0aba067441282db011601e47f5cb2f1fd5342e5558f5e9d37108c5a84d2d9a5a3a6a684cfef1f923f3c17f827501a627bc4a386f50926146c20980210eda012c684846c9c43330462f8c5b1cb6329c7108a9f1de22b7424086e09a1306ec06989ef128e1e142f68825033a0b6c0458b2f17563faa710ccc118be316c72d8c471886329c2538a9f06b22b74545848110e61b827d5cf1b06cd3f7e06989ef148e22f45f28b9f0c6228f477986e5157a155420988430a36012c24988750dea2b3c2e5855d033a209416d808b06462a5c126857b2002264c1c68387172a2c445c288fd12f93fee66086ad094e3e52683cea501a627bc52388bd17ca2e7c71a86309f3336647ec4ffd9e360d9a7e9c8ef182615cc38284ef1fa633d47798eed1b6e2bf4035896f1afe2afc7504fd39fa63ff4782896f00d63e6a7e1cef3124a37bc53680d313de291c45e8be5132e2c54115809f1b3a3744277836714ce1c14030857318262e34071885f11560aac51e8f791dda2bf4035896f049a37147e14ea59e360d9a7c7c8ef12dd3f6606989ef148e22f45f28997162a35246a68d9d1ba213bc1b38a670e0a15cc6098b8d10be22ac71d8a3d0c623de43e1849310ea1bd47d185cb0aba119c412838705b62634045896b1d313f567d98fd51a4607d43d78c5d046a316c6608c43193a25945d4852106b21ab413788f31a2e3dac44a80511fb226146228f6d1f1d3f567d98fd918ba08d462d8cc1188632744b28ba90a420d64356826f11e61c947b6837d0f5e311c1928fbf01a627bc52388bd17ca265c7ea8cc719de37ec7e683af1ba2375427788d314ce3c543828573106a142434f8e050c623a927eac37d046a32744b28c43175214841ac8fd918ba316c66086ad04de23cc3928f6d061a13a43e287af188e33341928fbf1faa3f6c1d78fcd0aaa299c71383571bc2374c2774fd58dca15547e68d4f075d327e093896e9c830d344164df3833a022c2f682db0aba20927edcfdb06cd3f667d98965124a37bc5368c5d046a316c6608c43193a2ea429083590d5a09bc47987251dfe3db43d78fd91a2e348c6d18da703ea3dac44a80511be6390453389251bde29b469181f51a2e3dac44a80511be638cc34f850906ce)))) (q (q (q (ReplayFast.packedGroup 6 0x104c3e1851b0c620ebc51e8fc311553df606989ef148e36746cf8fc3115628f431887c309261bd45678fa30aba251c0ce8687104a0a5c28882db01c2022c19185f91f6716346bb816a9aeb3be46ba4fc99f9200826f2cde50e4137ee7d98dfa9fdf3fbc17f4fcf9f9e1db27e0cfb30bbd3c966d28da91e49379e3018de69f573eac52b4dd9971a304c1b350039b4611b45338367025a304c4558b8d10bd38ae12986d30a7a107448189a3093a17dc7eb8fe7069a225434b8693064a3d3c70f8e2a9d4b0c94683c69311293c767638dcd1daa29747ae835b1c1f108c3434fff9a3634546fb82a31a3e085c58e80ff1a861afc7178bed118204ea682cf03104e341411b4e219236073c24c4f3387aa0a5a7dfc0d313de291c567819d0dea157441282db01160c8c4eb896f1f7e3e6c77b8f051e663e8a7dfc0d313de291c567819d0dea157441282db01160c8c4eb896f1f36049c7828f0f17c2264c1c687bf070e2e54288810f048e09fc7d1807308f23f2a78dc3671ef3299c2318fa49da7317c62d8c4718863db45c886ad0b460d641688a8b00ba3ebc2ed4f95891e049a7fdcf0f0d453f0e6e8900789de0d9c533870510be3d5e2b98fd398262e32800ccc71c0a33bc533869f0a1220d47bd85729c7f124c71f4e0b81a627bc52384130a36124c567819d0dea157441282db01160c8c54b8ec71c162afc76a8a5d029615dc1c38b95021e0e3443e8fcb2002232c0394db990be299a7eacfb3149219b41be8c471faa36e47e98f571fa636e477e8e5b18b6317433682351faa401c660898506fa1ebc62f8fc303ea3e742588ffb19ca3e546fc8be51da63be44798f669ff7396c62d8c5d1ff60d644cd8efd1982317c6238f791cb6316c62e8ffb06b2266c6238f1b19c2333278dce5b18b63f0c0fa8d4f075e3e742588ed317ca2e7c3188cc1188e329c2df86031e363efc1924f5794da37bc7ab892511e625d47108ce11ffe18c470781f51e3a1a4c44a8d069c1f3ecc6d28da91c1d3f7e4f784f49bb706c47c24fff930a1ebc6238fff06fa311434988951a0e07d468a8d1b1a3e37dc5d182a317921a5c5c18e0708313ffe1928d2303ea3e746a784b1075e3e4c7694f67987a09bc18a86c303013e566608f949e3738cc78d83669da7094c3698d69188e3114769869308e222547258f669da70c9468b8d211e9e3dac5d182a3112a2f24028858b1c9624027b3cf671c3a24027e1cc471a463efc1924fd39f6636e472d8c5b18ba19b411a8fd5200e29243d78fd314da37bc49289751eae38845c888f319c23e847e18fef1f9e3f247e98a6d1bde24944ba80d313de291c6dc8e5b18b6317433682351faa401c52487af1eae388477f8b911956338466e8ed31f423f6c7024ed3875e3f3417f85550eda09d4372846d20163a7c4b78a6706ce35fc34f850908c60d5c6f084ef1da63f9441282db011627b47ff8ddb090e0a5c7ef819c9fff012c010851b09261bd45678947033a0a5c597872f00f202347ff8f6e9f8737ec7028fcd1c4a0eba7ffcfff11253f7e2f689469fcb3fbc7e482ff04ea06ec2ae87850dea0a5c2498ddb1fca146a7d0cfa101a53f4e06989ef148e22f45f28db91cb6316c62e866d046a3f548038cc10f5e3f4c6fc8f958d8a16fc7ca4fd39cb6316c62e8ffb06b2266c77e8cc118be311c7bc8e5b18b631747fd8359133633046238fd318b6311c36585bf05a2180c2d182cf1eda0d5c6668d4f075e3f342aa8e2714cd3f4e6538ce119993de677c88f304de06042748315187a3a5c6664fab91a6277c4644db99cb6316c62e866d046a3f546608c5f1b723be4479826f0d5a06042d1835909d20b444cd83150d96329c6708d75188e33326bacce519ce000a7abc23514923d5a6dccdb904a61b4c1be8c47188a35d41928d211a463d3c5d181f505462f2434b8fe708313e661c8866b0ff602ca7eccf411325382e76388bd159e2f940ce8b9f1fe23b5442186870096144455f835b14b935d61be8c450d2622546ba8d151a36347c6fb8ba305462f2434b8b831c0e10626bac1f51a0f3f5c20c4fad97863abe77b8fca9faf28b431c851f1fad3ede2a286f904ad36e672d8c5b18ba19b411a8fd5200e33043d78ed901a627bc52388bd17ca36e46fc86c50b7e09bc6538b45195633745368def124a25d47b68fb319de034c4f78a47117a2f947cf896f1afe331c6fd84131f6e38941d78b9f0a363424318884309260a5c02586f5159e1cbc43f855d033a209416d808b1fd611b449a85df049a298c46a8f6f1ff201a27dbc96f1afe034c4f78a47117a2f944cb8b151c0a18c450587c3173e012c24983af0dea2b3c6cd8d9f0aba251c0ce8825052e0b6c397887f011604fc7f584e108da0e1c096825f157a3dbc46a824c9b73034c4f78a47117a2f944cb8b151cb6316c62e866d046a3f548038db91b460d9c7db8ce114ce11b409688ab10be2e3460985731d5e3db436286031e361c1471984ef0c6237447d64eaf9f9e396c62d8c5d0cda08d47ea90071b720d9c7db8a6701a627bc52388bd17ca265c58a8da319c211b409688ab10be2e3460985730eda33746558da71b2e36546c98d9114921ebc76c8eaf19822d1413786c50c061c1468384ef1ba20eba757ca6d1bde24944ba8eaf1dfe35d4719900b1fb625bc1d78e431a122e7c24982971086) (ReplayFast.packedGroup 6 0x36764128c0111b222440af83251b22364c6ca8fb31b3a15aa81ac785128e209437a88d90926057c7218324a067067454089011c3a3f9c20c5031870e2e545888b851f6634cc77888fc9f7f1b4c4c589011c3a3f9c20c502d823e172a817cfdb075e157437a84930a36104c2aa8fc1204209d40dd8785052e17b48058eff198225bc6bf872f205e0e040ce902d049a299c1b38e271eea3efc1ab502f9fb60ebc2ae86f50926146c20985551f9e40bc7f28fa4a05f11b45338e2706ae37846e984eea05b3f6c1d7851b1bf6104a813d02712dd33f66f0835708c622f45f28997162a08ac04f80611e063bf407188ef1826217c2b9879111561c1451e8f150c62234c3e1849310ea2b3c67e819ca05738cc31850298dca155406989ef148e22f45f28d4f075e2e7c78b88430da6012c4c589011c3a3f9c20c4e3f9c7e0c92813cd9f1b3635fc397813f09c20e1c3d4825f1f662b1c02f50258dca155420989470dea124c28d8d4f075d408e372855508260b6c412855d0dea124c28d8d4f075d408607a8fef08260ebc2aa8fdb0dc9407e78588c4a03b3fbc13a81bb01a627bc3c28947104a1bd416d84930116146c54b8fc90095406e37a8947052d3de66f18f7906cd3e967d28a669fb32f5458085f29fbb17cc64fcf590e6534de3178d7f1a6d376e06784ef1bc21e4269dcd3b1bc2374c2774d61906a14246b04feb80e611845f54d3b86ae3c6a6b9c4ef1bc20d5a7c5cf0919822f447878bd5093210647c5891a9f533b3c4118fa89a170ebc06989ef1a16022c6b981910bf20a5c4a386f50926146c20985550dca402c4b78cd91bf535ce685808b01a627bc52388bd17ca0ebc5cf8631147a22ac7298c7119821b141378eff176232ac6238d7319b234ec4a382971fd634ec2ae882511b2034c4f78a47117a2f945cf8631198235fc3978d371c6a09347e085550826146c2498acf1f460674288832301c229dc7d98bd11b2a3c3c1928a670832057c34f8fd70a122aac6ed835708c60d9a7f5c96f06ce299c42f88ef08c60d5c6f08dd309dd35ce685808b01a627bc52383af1ca631c466086c504de3bfc50e8bb11956311c6b98fef04ea06ec3c28947104a1bd42f688d909260674721851b06460c94209815f0aaa3f3c80786d30dca11b41ab900b08323b5c7f58de11fce3ea44b784ef1c3a3c144808f731e1e3c726b9c2971ae6327c1ab8de11ba613ba64fc36708c6142434f8a669bb737846ed84eea033226475c4d3794c6235469b80689a773fbc13a86f50bda124c0ce851b0646104c2aa86e51f82402c126896f0a3223546bf805f1ff22f827d1c0d313de291c567819d06461efc489868704e23e8c3458eae9ae722f45f28b9f0c6233043728f171c6e38cc2aa89350da6104c236851b1d3e1d3c2498acf033a3b5c20c8fd71fce2aac70e89011eba119c1238687070e2e54288898d071a03841388fb310b205546998d731d3234ec73a8ec10d76246a685c3af1fde09d40dd8343005a311c16d8aed104a15743c286f5052e124c721851b064a104c0af85550dca402c68583d512de33646fd4d0b8aba1bd4249851b08261554372900b1f823fbc13a85ed033a06ec3c282971ca631c466086c504de3bfc5d88cab1a163364126896f0c5e35fc53383671c4e3dd41ab8de31f7d342e2ae86f50926146c6fd84129f7f37842778ec71daa3efc34d8b950aee297445881b1019e342c7104fbf9982017c5e884f11f7d3fa67638d7f157e3fa470d4f8b95563f5a7dfc1b10832033c7eb8aab1c4136767a087a89a133c3c7c24fb98d0e108c0704fc39c76299c7e18ceb19da404480a8509075e1a7c7dc50179c6e18c27e1c997162a38ec3018df91f863ff41d78fb99c6e3ee267ec6ed0d4e172c067811f15ca30127beceff0c060b3c1ab80d31efa33ac67680e705de33ec67e90172022142430182cf06ae396c68480d313de291c45e8be5132e2c54115809f1b3636746cf8dd511a60d9c53389df00c2139c2b98c13171a038c42f88ab147a18c450587c30096124c37a8fa3128e119c14b838713ae3efc2708f8a9a130ebc68482972032333c5078f05193e1a7c5334c9f81a627bc52388bd17ca2e7c3188a3d11561b9471a85550c5e104c4218a670a36012c42f849313ae23bc37a8acf193e15740ce8f091afe3724412805f05b629dc7ee808aa033311c6665017912230042ae86f509261f0c3188a3d115640541d7851b201e104a7bec60301a627bc52388bd17ca37e480684930dea1574600889101a627bc77f8a47117a2f947be901701a627bc80684930dea251c14b855d104a0b6c04585f9148e22f45f28997162a08ac72d8d9b1b3e3f0c1559019199e3a5c1268a0f0c5e298c782834f1fb201a280ccc471999405e1d78b9f0c6228f44558a6706ce217c5c68c130ae61c146e984ee9efb3ff437285550826034c4f78a47117a2f947be83af173e3c5c28d86310da6124c51e86f5159e22ac55e855d128e0674412829705b6022c19185f908323f9c70e8901049a298c533836704e2217c1c68b8d172a304c12385731eba1c1476a84eea02b37547abc8d306ce299c4ef885f09ce3d5a809c57311a6277c27350118c060b3c1ab846306cd403e2aa8f1b0dc9342606989ef128e1bd4249851b08261554372900b193e37246848e2714cd40367fe86e50aaa)) (q (ReplayFast.packedGroup 6 0x234c0ce8609205933f637285550826034c4f78a4719fa408413a81bb0686209422a855d0f0a224437a829709260f543e1851b12de18c41d78a67147a374445584ef1e420d9a67ec2db0116409454482970bf201e4448896f1802157437a84930f86146c42183af14ce012c6e88dd5070213bc67e8366a047034c4f78a47188e408c7ed83af1ef23efc7ed83af1ef2408413a81bb068600b465582db15da20942ae86f50926146c7218413064a057c8178cd91bf53efe0458fbf19b240d47088a66a06b22f45f28b9f1dfa311c6fd84131086146c2498875159e40d4369898b120238747f38418a06b012c1c0819d0dda1a9c2e580cf1486301408f903c9f7f27bc7ed83af1ef2402c77f902104ea06ec1a1802d0e2232ac623896f1afe3efc533869f0a1240d414b872f1b3a157437a85ed0926146c72184131c1a15547e08fcf070206740cd824d14c623544378ff91edd3f3e2ae86f50926146c20985551f823f3c7e490210d6a25bc3978d7f1dfa32ac7f2804b08da262c2f2859f19ae334471389010b96033c12683571c3a298c46a8de106ce3dbc2778f7504be05bc7638fe9157e1eac1c382f31d5a01ec2708009039e294420c85671fce1ccc81b4fbf93de291c45e8be51fb60ebc5cf86d31f7e40cc2aa8dfb14ce389c1ab8de11ba613ba819c4131086146c025849307022b3c819502381a627bc52386e50aaa104c811808b20520e046a783af0a363c5c24986d3159e067454089011c3a3f9c20c4f7d9ca631c466086c504de287465580d31a9e0ebc7f7827503760d0c7be83af1ca631c466086c504de342c1c08f87203a0a5c2fc89d70116012c16d8fc91d613e1e7298c7119821b141378d0b0702034c4f78a47117a2f941d78b9f1dfe2ec46558c471f0e33647c58d3b1ca631c466086c504de0e041d78fef04ea06ec1a1802d1dfe2ec462382db15da20942ae86f50926390c28d832508263f240af855500961b94805896f1afe299c1b38e271eea0d5c6f18de109de3b1c7f48e1b157e3ab4766816f019e0bcc0048f5f155638847748d890c6534ee0458d3b0c6228f44558e3514ce0d9c42f8d3712de23bc23183571bc2374c2774f8b875e3fbc13a81bb01a627bc14b8785128e209437a88d905b6124c0458e430a360c942098fc902be155402586e51f82402c126896f0a3223546bf8a6706ce3e2c7138f7114ee05bc1ab851105e637843df86bd09de01a455f857b00e63c047504f87875e034c4f78a47117a2f945cf8f8714ce1a7c284836708c60d5c6f08dd309dd3e1e70286309efb224460084550aba1e1416d86f50bda0a5c04584930a36104c7e485551f9e1b948058f7d00f2183c5f7896f009633641c0846d033a3a7c76b8b2f14ce0d9c7ba86091ee63c140468f8709193df62aa86e520163f046fd8cab19b2093469b896ea08b180c7fe9043208a3df466c8d4f075e2e7c70286309efb3bf4069900d09261bd42ae882505b6022c7fe8c711ca633046238f7d13de403424986f5128e0a5c4b7872f0aba300444885f9148e2b3c7fe86e50aaa22f46558be51dfe409c6ce83af173e210c8234f7d84de1ab4543835916e600142b08cf11a0a40a2822c0d313de291c45e8be52086180c80684930dea251c14b855d104a0b6c0458ffd1956411466c80d30c063ff44f78a47117a2f946a783af173e3814318504b83ea034c4f78a47117a2f941b38a6720961a7c284846306ae37846e984ee9f87034c4f78a47117a2f944cb8b151faa1a546f7892512ca19b46388cc11cb6329c2df8fc318e2396c660866d1faa1a546f7892512ca329c2df8603059e0d5c72982350d960b442d1826f052213a4617888916e62d0425383591336181c4ba8a491db226141be87af18be3df482c8ceb19da039c1778fa1147a22ac80a83af201e3f3282ccc5f0f5e0df44c28ed90cda292411a8fd50d2a37bc49289750c0e31c472d8cc112ca329c2df84a706b2266c4448b7316820a442748c2f1ca61b2c16885a304de3df4301800501a627bc52388bd17ca37e47fe8cf1201a1b9424988750aaa1bd4567855d104a0b6c0458d4f075e2e7c78b88430da641641c0804b1316240470e8fe7083141663d7808b1dfa394c11a8c7119821b2c16885a304de3bfc21c888916e61584253835916ea24243ce8fd50d2a37bc49289751492311c6228c41081239340ce8f030dda172c08f8c051a022584776868e9f873f0c0fa5057988e311482b8c471c56106282bc1f51a2a346c68f8d231bee2e8c19282a30d262f2444a86971706381c20c50559b1e41527a3cec71f0a38847878f46a0ab3ba434e8a0ca0a736446c9886ea0a34044284869f14cd37a61678de11e2a37a27d4c74f1f51413e6638dfb08261f0c28d8631075e3894702504d998e034c4f78a47117a2f947028631173e353c1d7504b9c6e18c45cf8d4f075d412677c8c3ca08f1b4c7df804b070240ca822c96f180222442fc89ef148e22f45f28d371a9e0ebc5cf8e350c61410e3019011132e2c54115809f11de410c6e884ef06ce299c38280610ae63cca821c3af173e18c4820ca3d1b7222aa799cc1301c540fe069903f0686209422a87851e66224281fc2db0116064403c8891052e1e14600502d8dda40b4602503d999a33c43e286c3040940ee312820aa0731bd4249851b1bf6104a81bc5cf1235) (ReplayFast.packedGroup 6 0x9d48268e37204a07d481180d313de291c45e8be506fa317c6388e531982311c54087b71ece41443628bb104de3db407383810d2a06746f785ed159e24942ae84931962209420c8e43209e23647eb83251ef2057c0678f751556388409c891a9ecf2a0445e8be519821b942aa84130a36124c5678f67033a0e0413786c50c0637e416787911fa534f66b0904d1c6e40940fa902301a627bc52388bd17ca415c1be87af18e2394c66086e520823c5c2aa84130a36124c37a855d128e300469e902301a61b942aa84130a36124c37a855d180227bc5238acf1c6e3c0c82688bd17ca261476d8eff1722039c1c08891033a3a7476a8b910d2a37bc4928cb107023bfc811902520ae26143d78edb18e222145688ef516da3e8a76ac6031bf23f4c2b9870509de3b547ae8247172a06e433f8fd1016235442014d3d84de2a1c3628b731bf240445f388ef1a7a38ac65d891b15563f5c20c504d9a9e38dc81187af075e413471b8d611fd63b4c81180d313de291c45e8be5075e2e7c6c78e37147a22ac4c28c711ca6330437285550826210c28d804b09262c045678d7b1b123f5461685110bd63f440ce88f304de1b143018df91eae33ac803504d81160b6c412855d0dea124c28d84130aaa35843724feb9da6408c06989ef148e22f45f283af173e38dc51e88ab1af63fac448904d2046034c71b837d08323b4c34a8def1fd622444928cb120ae3b6c6388e53198222143628ad104de408c81281f5130a1ebc6b08eff1dea35ec06989ef148e22f45f283af173e363c3728f17208215543698413108614f428d804b083a124c580898b1fba240c37a89a3128e12742fb834d1c660bbc2778de106ae3e7c64f896f01820a5c82a8d471a9636246c68e2f1faa0a8c20a8c2d1bee0e1c28882c502aa06b42f587bf16b201a46938f590dcd38ce06989ef148e1b942aa84130a36124c5678e33033a3e8c1918fd11de62b3481881b8a09b180c6fc90511fa61b942b985550e0a210c0258b0113162a5c7ee84ef19d63d5a7f5c3af1802157437a84930a36104c2aa8d610dc93d666d98e34a0ab35ec0de816720aa3d647f54c9f96023ba46c78bd5193e3f627cfc8ef08c60d9c6778f9e9da70ebc71b8a3d1156408c06989ef148e22f45f290570f5e317c6388e531982311c6208f031da60ebc8128e372046415c4c287af1db631c47298cc1110a1b141378f6d1dfe0e0434a8def124a32c45688ef516da35847d14ed38c0637e48089051059e3f4c37287910ae6155427387050826277c28d84930dea2b3c2ae8947104a300416d808b1ece3b4c07390069da709bc3568a870b460d645b982d10f3a10045f3856100ba41044778d3d1c562b646518ca9197e1314769896f1de606446e4904d19d634144918f21006206746818adf0a0e3bb4127504da09a234a790c4ef0ebe13bc0d88f1ca09b3ba46c785ef014e0bf43198bd11f973e040044d3d947a2af476d8695112237bc4928cb115a23bd44068b6d052e25bc6e48d3c9b6f15a478987369a7b25bc69b824c9a6739146164fa381a627bc52386e51c661554209851b09261bd4567855d128e06744128c01052e0b6c448808b06462a047d1851101c23ecc6998d3d17c209c46db8e349a7b3a744c9838d17360e1c5ca82f3131a043c12389d31fe202c469e8ef71d322f0c7e550519bf241426fdccc71bf53f767748d8f0bc615247ee4f6799823bf43db8a81019e067474883811ecd3dd682783671eea299a71bd02301a627bc52388bd17ca18c45cf8d4f075d3896533869f1c4a14226fccced1bf13d1628f8f450831409681180d313de291c45e8be5204a18c471b8d619bae35846758ced209940b6566900d888e035a812cb9f1a9e0eba712cdd51c493f4674e8a810f0538967128ceb19da234c1b38f151fb7118c16783569c4b38947ed4d619ac235ca7e9ca3d1156299c1b38fd310bd3e564b78cdd1f29411674a8c3c9c573b6c6388ad91eda2b4454386cd17cd3d5e6eb8f56a00f374c8034e399c7208aa811d02303ea0df46238e2b083138562b984e70e0a277c6f54d61998e33bc7028f7b0ae635827cbcedb18e2394c6608e5b188624946f7869514da3e5c70a852106b21ff435690449f2f29b434a8edb19823e5c5b98be715a2089c32d8fd0a073217c1554f1b9bae41368268f1aa07f22f409a500b86b200146784cfd947a18c2811c37d188a34546238d23064a1a4c44a8d1f1746346c6fb82a317921a5c5c18e0708313df67bd8572a04329b434a8edb19822214362904595a2089c1374f358d2a3cd2826c35711a63c54167504b829a329a6b9cdd31ae63c6a7e1ced11eb93f567748b011419415e1be90571faa1a546f7892515c6181c4ba8235149219b476c898506fa1ebc6388e531982311c7e1904b19da337c67f826f0d5a0d644cd8ccca097412c677904d1ac23dec2b9504ba096034c4f78a47117a2f94822902104ea06ec06989ef18e2394c66086c517622c94212826f1efa408c67e900b1fb60ebc81f896f19b240e4412855d0dea124c28d8dfb082540e616d808b207215744a38c01052e17e44484cfd9dfa408413a80d313de1b942aa841319fa336481288250aba1bd424987c31c0a18c2812c2db0116409454482970bf22244600855d0dea17b424986b50f86403428d88431e2a0ebc0258dd50702))) (q (q (ReplayFast.packedGroup 6 0x291a6f3cc9b0505410e131837d10f13ca679483669f1b034c45e8f8c9b733bcc6c98d95069d3cde6e48f36a08301443d086130cd602cc3fd8391162a33248208631173e2f9445e8a4713de034c34983251b4e36e471c504d945a18e428f818d00ee1bec63f8c831a860c148268736a04301542ea81a51bfa350623d8ba29c0f39740fe8c5f141d384e091854d14662a446208ddc9ffb331c7fe8e131e3d34c66598a1d032639742be828305a61542808cd31202137b651686390a3e063403b8e0302d2346c56a813b1bda2acc6fe8a2d0c72147c0c680771a2a346c6fb82a31a3e2e8c5e486971706381c56a8d4106093e5e1298aab1ed6380c0fa81691a463ffc1928f5f8d260a627f1cfe30df53b367778be09acb13bc46989df1ac9413670c882d12a20d3401b88e10d2e2f241518df71a2a07d26f5cd8f1dd2283278acf0710e2028a716cd171ed607d271dcd231c6238ec1928b1508e20e443d087fb0c2602cc3354fff9ffe3d62717cd4d1a9235141fe8ded1c5e2acc1828dfd11c238b45d14de19baa37441678de11e2a37aa7acc217163a03fc35f830517da23046a04f579fc2212a7ebc5910865350670c861b027615a46f681f51566345468d8d1f1bfa3cac6438d409ac314ac7568b22a04b3ba474490249f3f31945c7827a9c0b3c246e482fd169a2f42812ca351d021aea71bcdcd1e5e388a631cedf18c60d827a8c9251ea1401e6a7902301a627bc52388bd17ca1ebc1d78b9f0c62401c71b88a518be1ebc1be8985204640940fa8ee1097a322405a8e051f3e012c1d780d313de291c45e8be5173e18c463884191ac23f5a803c08b05b620942ae86f50926146c20985551ac21b927eacaab12353c5e16787909faf3f5c4f78a47117a2f941d78b9f0c621b9478b85551556104c48d851b09261bd42ae8c011af63f5c1d78f171556246c3698a3d115633b46758fd5200e14b47ab4f9f81a627bc52388bd17ca0ebc5cf8631108615546b086e4a00f224467184c49c0b353c81180d313de291c45e8be5075e2e7c3188e051ac23c5a6e6cd911b2609c2763cec70a92373452e4e05a046034c4f78a47117a2f941d78b9f0c6238dc05a902503ea26141be87af18be31c46b08e049fcf0e1c6198daa9c0b1b4c06989ef148e22f45f283af114a322425e8ee10dca1554209851b09261bd42ae882518020b6c04584191fae2aac48d8d7b075e2e7c37285551086012c31890411c0a28f44558fd511223f9c5d58dd3200e13bc3018de10a5a0d5c2628f9f19ba25ba7eaca971fcf3f9c70e89011316363c29e841d1206268c24e85f7069a350c6a38d4b1b1236347178fd5054610546168df7070e14440d685eb0f7e2d646938d251a521b9c7ac80689c6f353c71b4fd39dba25c2721c1c116c938de81180d313de291c45e8be5075e2e7c3188d61075e0df44c28e371202387481281f51e2e1b4c7f384189edb3ba46c78a0d08c218ca71bce371ac2408c3d78f6d01160b6c412855d0dea124c37285550826146c6a783ae9edb353c7b68d611c6d34f62118a1a9c27373c2778e1306cd3db67b68e371c0a408c06983af0dca1554209851b09261bd42ae8c0113de251c5238acf1a7a22f45f28b9f1086012c78b8a3d1156390c77f8e371c0a3f4c2b9902301a627bc52383af0dca1554209851b09262b3c69e88bd17ca2e7c421804b1e2e413481281f520ae0df476d8c711ca63b3439288f304ae089c0ce8f5f1f2e408456886032086379c43b870515ba13bc1538f1d1e1e2afc7ca4ecd9c6e381451e88ab1d9a1a546f78925196234f481180d313de291c45e8be5075e2e7c37285551086012c77f8e371c0a3f4c2b9898b1e2e4104826902503ea0df43d78cc11762412c17784191fae2aac48d8de31f3e38d47a38f7a9c6b262c4b78d7f1ba613bc6f08a97198215cc3c88e351ef5412e82b8edb0d2a37bc4928cb118e222145688bb11a7a408c06989ef148e22f45f283af173e1b942aa88430096104c28d84930dea15746008891152e3bfc5678f171c6e4104826902503ea26141be87af1982396c0ce84191fae2aac82584091f46246c34a8def124a3bfc66084091f3e20e41ab83591bc237a400284ef19e23c7409c8d089f4720e41ac8909000a3e8c48d80d313de291c37285550826146c2498acf033a0c8c45e8be5173e210c0258a97131633046238c451b9240047e98e4d19e2382c09c84ef1c4237843c880cf08a63b447c44fa392de03047d14ecd9d9a33ac7ab4e4394da22446f7872511e624940ce8e4319621c9471b8e051fa6262c820904d204a07d481180d313de291c45e8be520ae0df476d8c711982396c44285bf17622b4477a801f0392050c6538297029a10647eb8aab12363e1435d8f0f1d06374c2778de106ae1e447cf80cf12de3b446bf84531ecd390e30190069edb38dc7028e5318e2330413786c51c6e28f44558ecd19d63d5a828c8a7072d3d9e39781070fda3e0e7c18a1a9ebf32ec48d8aab1ebd3b363018e37147a401c4554f47827227947c24e05998e381271acdc9123604e47c28e211e1e033c22983bf14ee14443df8a1b00d214ac6e08e349bc7246c1ab8de3059e378478a84ef1b9e373446981391e8e3e1471085771e1e033c5ca8ecd0c7a041c3878e34a0972ec42df8cfb19fe412c7c24d3d875e38dc69e83af1fde) (ReplayFast.packedGroup 6 0x3a2a869cb5f054d43465af87c8a19f191c4af8d78a19b191c0f48e98a197191c4ad50c98c8e2bba863c64717a54316223858102b5430e223892718a943062238600a17f111c11450bd888e076a85dc447021d42e62238b10a16f111c2794ccd8f2a266c6664c878f2a104464350b58f2a1002859c795121142c63ca85d2a15f1b342158cf09ce71b3400b8e72a15b1b345438f76a1571b3460c50a98d9a2442853c90105c20dd2852c90109fe162a851c901170638727b2cba30f8e11ec0d2504b97461f1c8258f64a143258c0078daaa13f258c59a8eb8a13b258c3428d78a137258c3dc8e98a133258c4e0509792c614c284ac9630fb5424e4da8e8aa1232154745508f822233c2846cc1d1ce5422e1d08e72a11316fc653508793223dda842c6ad1eed420e3628f76990b2b1464250818bd2321283fc7591d7141f625a8eb8a0f7296c6bc5079812a315283bc72b1d3141d61158b14a0e727bc06950718a7a1072837ca2d0c7141b609d83fca0d713fc0b4506994c226da832c5d520c9419e55990658976385a700cf091c0138de7778e369eff1b046c28edb1e121cbc05e8f7e9fb33c0c7ec4f4b9db63d2a7d4ceef199e372c7d44e0799b6333c2be8e931c0d3f4676f8fd0a08b3be482250639df2000a830cf0917a1417e784885ca0bb3c243f6505b9e1e099a7e6cf0307a13bce779834ea02b3bcc2b54fa19de6254a82ccef314a1411e7708832a04f3b6c31b4ea19db62c6a7b8cedb0e79386e76d8a149a7732ac5464f8b9e0a1e02758cefd055d3bee77d8022a03b3c342fd4f879e1a242a685cef9136540a677c83a6a0673c0c40050379e0627527f4cedf09ad389e76f80b099a33c0c2f94fe59df611227e4cefb04593fe6777848c9edf3bbc5f04fcf9dde09c2706ceef00d1367676f878298ab31542a54e119e1a2fc2772cee5034540d67868106a05f3b842014fbf9e063012790cedf06c140c67818236a0ab3c0c3384e339e06115a7eecf0d07ad3b4e786880a9fd739dc4fd4e2b9de6141a7aecf09024d3b5678486589bf33c3c53e4f759e1e21927bccf03104d413e78180309ecf3c244974f85999e283a7c4cedb15a1321e6438a069c433bcc57e4e0b9de623aa726ce9f01194006777886e9a133c2402f4de99db607e2792ce891e4938be6c78e2e9c77366c78088de9c533ba47144f77998209ba829ceef20a537367778dcc9beb3ba46fa4ff19df23fc26b0cf0d1ac138d676f8e349d173a2c7bb4f739e123dca820ce3b208135ce78d8d729f3b3e7424b4ff59b1e3b047174ec79e120efa7cfcc9b1d0a3e7a7a6c19d159e291a679ccf31b2a36447a68ec71fea140a7d1c5910df93c96774807105821aea6a0cf051289403e74e900e9bff3b944bb504d9b0a1f3469a8e2298a33b942c24fff9b0a3b6c26383370e7937866e48a729bf7108c46d4e13949a32bc8124f918b96291c43a88bc98933a64223898c9ecb1d8c196854d1eca31246218f909ecb3d947094e439206268c24e8e429fdf09d47f780f5082637ec1ab8de1075d3d867b08217163a03fc35f8bed118204ec1fe84ff1ffd3d860fa8217163a03fc35f8bed118215a47b04d118826146a62bc7fb1a0f02cc7b5c66b1c07184c626c7a11bbb37742588c4d00a222547018fff82d23ffa626c1f51bba12c410b8b1d01fe1afc5f688c10ad23d826eec051112a11c46ee4e099c1222543498d21189a0c92704ce091a263daa704cd1f03e937766ee8e09188e2fa47b54ddd9c5a0c92808c835202215ca68ecd1d1a0e377268ecd1d18ae0c926eecddd1a223daa6eecd1b03e9385e70b8ddc98a7314c626cc47189a314424b4c57988e31340374f599eb2315c8264e1f9eb2387c62b8c431ad13d666278f9d174535a65f48df6a08338c469183249c5b348c7164f9d9f3a41040848ac9084d41068208a1f13d60422820c00115d6109a7cecf9d208200043868426a083287c1f781089f3b04240db84269c73299c1b38c13171a217c6a78e39162a265c5f288bd148e27bc0698f9d18b2348c716889520820eba7cec99717ca22f452389ef01a6353c6a58d471f3a094c3698e031ad222543498e0906493e760b48c53064a38ec6d5864b16161cac74c8f9d096211c43d086130cd602cc3fd8391075d3e7668a81f51f3a3d62629cc5118a635046ff4e0998a2314c7044e3b906a14246a78fff14ce0ebc258869f08e238ec3d0885f0c262e343358c1301660d9c3fd8cc71e493cfe786830e9bfb3d3c1518d211a3a1f945e48ab31bfa2e8a789c32f197612645268c99124a3c4c79f4e2f9dd21cca79bcd951b223cda789c92b15b200c2807cef91b2e36440bd8ed1136537ee6fd900e9bdb37b420c4e019b0a3b6c0088a770e7a0cdc02f4f2b9e1e22d270cce190609352676f82b69c533a2409c8caf04f9353609d83fd09fe05a46a68e291a2a07d46a68d491a8a15a47958f131c0138a67178e289ef729ec5c78878a04332bc74489e5091e24bc13e9051a0a213027cbcd231c620c9468d8d151bee347c3498f97112a246c7018d8102d240843e34f479f8a085278dcced19d63c6a71ac8bb1d562d626f1ce7f1e89412e5e486dc9bdf2dcc4448ca69f331b0c2dc50039dca1b626a0cd4115654106028869320821e84192861320062c547cc4f2587223c9458a4f9591de15f44b74f1d917a)) (q (ReplayFast.packedGroup 6 0x37be6ca8d911b9225f2789cd931b223fe264ac7af0d42419a86acf51190631bc65d8e8921aa3d446418c8118de32ec7448c95192e09548a1827b03120e5c8688e5b22b6329c3c491d4a1ab3e243fe887717ce435486880b7228a3c4c7338b451bdd47565a2904ea3a73e4c7c6cf8d04a547166418c811a42345c8e28f3518de3e244c28c6198c2419a8e8cd951b2237244d3897ca39f34847a78d17239b3d946228c4b189e41928e5ccc71f823ed28e4d0091b99471e7c98f6aa38b320c6408d211a2e470463591c390c2419a8e0ccb102c23e228b8d17f1b4e368c8b851bfa2fe369c8859106a37b32e42768ed49ca3348468b8f211ca205d483351bba0ea369c81c51b99b423ed28dbcbe900de3e7486651b58f62198c84851b388b645027c1d0351f063b1a8d8c72f20c146be67d850d2282293479a51ad9fbe3c746a78f92a167465c8d34eb1a092418c7588529078642cc66251aba23e36246c5901f0fc237fa758d04920c614a475851a99a8637767208e189be7194c54b83231f9e3fc44b58eae9c07380c33588bd057204d40ce8297147e166449186709fdf3fbc10888471be5392e7258ddca34f37647f951a59e3a40fc0aa8fdea3473bf471351a1931609a47a68fde9bdf3d4479a915b013637ba8cfd1231ec5467666e9088a2db350c2a784bd23313c6e6eb8dd31e3645b46b9519b9a8631f46409199a22a3d8a8cbcdd71ba638528cacd431a2a46168919184a327350c8c8cdb7224231ec70c501fa0de3f8c8918d43230b38748c290a29a57375c6c58d891d8a1edc70683631a5625ac6948e271bfe3adc80f8f86a31f350c6298e43231b41ac606911518f6446a8c5cc4518962fa48985189a302412c6228be8a30f41bc7f191231a863cb47b1918598f639028c0cd4b1bee351c7249181188a3d928c0cd4b1bee351c7ac8e4920ca312c7b251839bae374c8c18dd719d633b478f8ff31fb63e3a8c1d1831e323c7c6778f232301460e41a8f8f1fe546067c78ff2a2ff353c62b517d94ca45628bdcd4322293a2e3928e8aa2f341bc7968f4520da350c7b18c7b222d45de74b9158a2eb112c8484e158c0638528b9cda91b4a45c6663916fa2163f1a8b6cf1919de3c7a8b1cd151c3e458c6228c4b226145ae8838da9221545a683a8da92071459e7a880571e69459673c916108b606248588ee49a3337f48b190a09a273e3c7ed8dcf9e46373c78f51639a3e458a825d04b1a261f1c3f281a49a27344c68c8df6a2c73da47934f1184f63c42789cee91e063c4a69bcf091dde34da788cbe900de3c4264fcd831e06327a833c06f0b622a445d1847b20cd419603785b115221f1c02a9064a2c33a24774845b0d753fae2118c111fd5397e72f80fb14fe1fc28afce5f16be1a943f84c9d993a2d7c58f8ba8a2bb397c3ca80630fe1456e64e87950a422ea269dc9630b5234ea7c2ce5d041a3e128acce5d03fa3e128abc03b1fd538164d38d7f1c09455669c8edd06d93f4e69c8fd2a2a734e476e815ca2a33c2c3814eed9dda364c4684c65993631927aaccbd1dd23d528a7cf011b3603728a6ceff03cd452e77f84089dcf3b9c05d51499dfe366436d51479d123ba443d51459d123ba403851439d123ba424c51419d123ba413e513f9d123ba435d4d8f9dd2363c319513d9dd2363c58b513b9dd2363c0f951399e0e110a89bcf011b3613f289aced91a5e17d27a9cd851db63d4a899ceff1b320a826cfcd991dfe2282778cd951de2367c47e4c799b2a3bc46cf82f8998b331477b8c79175d34b663b85910cee34b2898c06f0b622a443f29066a25f31dc4b1845d1a593b2e7758d911d953b267758d911d91385e5f48a91167a385a726cccf03162aa4726512d999e258c4498e4ca257045c3248bf3059544a60058a530c39449e31a89c7098544963ee89e709d5377e5df8a450ef22b0c0338ddf02fd3fb620c8fed093a17da720c1f51c821cda6dbcdb703e9390e72181f4a24707d41a683fca24307d42b4861aa23f083c5168a16a23b0c1448087190b153876182890111c2387288dc3050e3205a2799c3671e6625ba7edcfdb06cd44661b3840506f53d7e236804b126a282a7dacfb508d93f1e7e3846c9a0f0ebc2e58d07173e01b2688c3af0aaa34427c9cf93075d315e62b8391075d3dae7b582b9033940fe14b903f1c053d86192891b1ebe3d82753c3251d4e057a88bc737027620b288ac0370e6d444e27780cf0e0a25727d5cfab09dd3c5e78b80cea223224460080d2989b31341f988909fbf022c7ef8ddca21f03e46128931044940e6533903904993796533896f1bca1a7a7f9cff314cd44365338061013d442e55e824c9f833f041265109809615544215107809628f45054ca7914e1b2c6535105914e046a881c8a70981440645389a4a1ff1b0c3a250fd8d860eda87dc6c305ad36ae0c5864b1b5540660c59018a1f3062c3d950f7831630fa87ac18b0e2543ce2c8879f02b543c62c882131b5535e62c881471af131562c88b3b18a93a662c888f91d3143be2c8812aa1db164437850eb8b221142874c5910091439e2c883c0a1cb164428150e388460dac0ad4eb98846024475c50e188461d8462a50df884603ac74c50dd88460f7286dc423056943662118bbc9eef03ec1c58f76a1af03ec3e550d581f609da678cb5f144a33c2745cb5f0b8a) (q (ReplayFast.packedGroup 6 0x35146cc8d9b23de44548358f65128646b48fbcfa71dea364c6c891f720e63bd48bf91bb0392050c7c7901b1b2636443978db90592358c7e751f7a3ba03846b18fcea44b35cc81551e1976232ec63691e12289486e6c98d91243548869098c0d223648846fe8d23233e488c9128f631c5a47dc914902b23f547de78e907304a61b4c7ea907102e20bac88a911d190647dc7f65229a44635ca912cd4f1ae640ac6fe8d23233e45fc8dd8dd9232e2ec47749213181a48247c98f1d20e6094c3699071244a46fc56581d7235a48a490481d72426303488d92211bfa3d8c77a8efd04c2373488a851523be3ce47a88f351a6a19f46be9227207d48a688e8e81228a32d47f65227817a37a2912d213181a446c91092091dea1c7c2c9916724013ee67a4887ca40f481c7dc8ff0a427484c8b88f1b106a3e92910d2231bfa348c8e7919f1ec6484c9108d73205641cc8fd8f1ca443094c36990711a86488488a5223a2e23e9478d8834a443485c7f6521fa2fe46ec6c98d951b32366c8f791dd1f1e1ea43978f411de5486e90d80e0a43b3e84164921b9ac63f3a90ccd951b223ecc62651dd9b2a36448ee4c61a2fe46ec6308dd9239e32ec82b8885232d485e6418c811a42345c131837d20cd38967128f92a42b402405452139a46390c83886d31a9e35cc129902b241f41cc789cf931e3948268bf91bb241231846ec8d231e26465c442920f04a61b4c8388e4322f6473c9099057196e3fb2909d2091e26483c12986d31a4641c4721917b239e37f47b18d4323364454909837d1fd9484e6418d211a2e419c1318feca4231a843d7827aa2f73034835911b18f645ea907d0731e3a47ec6308d732055470e4c291c2a41b1cbc80a520b90e23d72789cd4323f931868b88fa51e3620d282bcc6d18fe31f46908d171f12415c6305209a4123e9478d88349c1f03848e38e0f1fe1475e39292049bdf1c7c2c991f4a3bb3ecc88851e79bfa348c89191fd04c24292904d02b22e24824815917f237645c46ec8e2d1bfa348c8f38d991dfe350c8fe8f931e3a41cc12986d320e2390c6e98dd72336465c8ee8fd505d647d48f28f63222a3fb4641907304a61b4c6fe8d2320e2390c8cd8ca0a41346fc20d871f03ca164c8b392009d2b143474a9090a40347f47f1917f237637647168dfd1a46353c6e98dd7232e3e4c5d88f1d20e6094c3698fd520e2390c8fa8e81240247ac9048e811f263c7483982530da645fc8dd8dd91dfa365c6c884cd127211148e38d071fe2297c0a790e521ee481c8a291ff1e1e37bc6578f2522c23c7c69f91d71e2d37be6f78f50a41346b49048f931e3a41cc12986d320e23f8c7898cb51fd93c4e7408f931e3a41cc12986d31dfa365c6c891451e4a3c3c78f8f19004a3c5c2298f13071a03c47988fc521ee3fc47638d61238e37244f18f511a0e45841a98d3ea41347fc65e8f8ea40f45fc8dd8caf197a3d447c78def9a6a37ba8f5cdd71ba647aa8ffd17f237647fc6ec51678b2647f40f2871f083645fc8dd8dd91dfa38b46fe8d231b323bfc1618f931e3a41cc12986d31faa41c472191f51d0236346c38dd31bae465c5d89203235a24e48e386531ea2313470991151ec648167278c752105480e90090711b2636449018ea9240a480483891671e3e3c9465a8feca2cf3aa48388fe322fe46ec6ec8fdb1e3208bc0128f8f1e2e114c75f8f131a7e3fb428a8cb522c2459a902d145195e459c28a8fcea40745fc8dd8dd91fda32d48a28f251e3e3f6c78c822f004a3e3c78b84531e260e3407890991f8a43dc76390351b923b446cf5201a2fe46ec6ec8ca91b0a47fe8a28f251e3e3f6c78c822f1f1d459e7a891671a6a433a8fbcdfd1a4641cc12986d320e2390c8cd8ca194f62e3c13d51e59a4641cc12986d320e2390c6908d1718f631fc7279115210641ac638906714f63fb28eecbb123b6477488a8f6323ca450c8a38ca123c339a484151e7a3ce094c8398f1d2056353c7c951ef9baa37448f5cf231fb5479e8b891e71fb6374c6eb8f22a3cf1b4c8bf91bb22e237648158d4f23ce05c417591971a4641c47218c0d1dfa37f46cb8d91032647ac8919115190231ec641911d025e2d2c8e391ad1fe2297c8048f131e0a47bc7a891f11fd9479e6a78d230da641c4721917f237645c46ec8e2d1bfa3f546a18dd31bae465c5d891db23ce45fc8dd91711bb2476c5d8902b1dfa365c6c891dd0216471c7f88a5f21ca477c7a88f351a6a1ec479b8f191f1e478478f51e7a22a479c7b14f23a3ee3c8a8fecdfd1e5a348c8fc51fb9a9e3e4a8fcce4118f6467a6edcddb1e2e47de6758f1ea3eb303488e90a523e731ec88a51f1995a3e7a8f7c5bb1b9947b665c8ed4a3d73e4c78e8efd1bfa365c6ca8d91214a3d8c0978b4b1c9e471c8d68ff114be43948f48c4d0b763eca8f4cc751722420a8f3d1e52286451c6508caf1cd2420c5c88f34a3cb476c5d891e523b62c945d88c751722420c8278e711cd2343c8a28f1f194646d478c51e59e6a32bc09c91451e3e39ac73491e39e3232960739083194a42428f0c5651ea9477e6578a4d228547768ed8b251762413c3ad8c991e3e450c8a38f19194639ac84851db8cc60f9c8eccf1f1e313ff68df8fa520222ec48bf8da71b4632f47929145045e3ff47e08f5ea3af3afc1a98ed11e7d472e6d38da32395) (ReplayFast.packedGroup 6 0x32046504c99990632040ba80e504f53e7e6fe92231ae63e7c8df8f63244a32646fe8f63242647fc6a191149933350c8bf91bb244637648cb8b251762484c88a91eb243e3262689d17f23760f9c49e86631a2532667c791df1eaa3cd464c87011f7d47fe8b392231ae63e7c8df917f237637648cb8b2518c248948ff8e25195e3d4479a8d351a9e487c7a18e511de538969118d731f3e46fc8bf91bb1bb2465c5928bb1244a38948bf91bb244637648cb8bb1243e477a712cf511e6a487c8a18c991f7e089c7194e51865619f47df51ffa44635cc7cf91bf22fe46ec6ec9197176231843e68f51243e477a7cfd22322ce31848bf91bb03ca47ec7cf91ff197a47ac7c751ffa2ce31848bf91bb244637648cb8def03ca47ec7cf8bb11d02374c6eb91fe9927320c640817501ca09ea7cfcc611bfa45fc8dd92231bb2465c5d88def22ce07948fd92131ec6164c88a8e131ea234d46418c811d02106c1449209244a364c6c88f9f1e1e06fc161914723a2324c0708e511ac63f3c8d64f9f9bfa348c8cf8c611bde459c0f291fb24263d8c2c991151b0a106c90492251a9e3e4c78e907304a61b4c8389025196a3fb2812d17f2376488c6ec91971762384c7a88dc91906320474082891b2636448128f9f19263b1c7288a77235a358c8004f9f9e0a320c640917f2376488c6ec919703263e7c7f64ef39f2640fa910c18921a21e247df8f790eb61ec48055167a056472c6b9520d9b26365405e920c9e8736146c98d95017a1cbc6f48f432029486e6578e812289378669a8d951b221f346f04c619a86318463f8c7b18fa484c6fe911520d6473c90d91671e6a484c6308c7b222a41ac8e78cb11a4637f47968e4122fe46ec9118dd9232e221482b922118fe31f47798b011c4a094c3699071204609ec1318fec9de7459c79a921318c231ec88a906b239e32c48bf91bb244637648cb888520ae3bd49108d7323f63bcc8b38f352426318463d911520d6473c658917f2376488c6ec9197110a415c77a92210de6353c7c99231182a46b2779d02f237e05145b690e51f463bcc6e98dd72432476c77f91e0a437470c8fa4f4f9ca6420a90fcdd31bae476a807cbd91c7531866a19209239e484c6fe8d23233e3d8c88a9217244231846a78f9298c33c7483982530da641c47f651679a86459a8fbce5511e6420a8b3d16718fe31ec63e9221242637f488a906b239e488c6b991f722ce31ec6918dfd1e5a3904909911520d6473c63f8c7d2442318480782cd244635cc56c91bf0de647bc916500fa38647d28fbd1fb23ee2b648df8b01238647d28fbcc7b1bfa45fc8dd92231bb2465c4429213222a41ac63f8c7d20ae32a48fb917f2376488c6ec9197164a35cc9128b011d8246fc8f48b911caa3de46828f0f1a9e471c6c48dd31bae363c78f88451e323cc45fd900ea3ef470c8fa500fa01e3c5a8f7d1ad0f86124c8398f1d1f2636646cd91ef23ed459e6a19166a3cb16648244ef38f86124c6c98d951e3a406c7c98d9b1f42200c7795167a44248248e792131bfa348c6a7919f1ec644547c992171e3a41cc12986d320e23fb28fdce2d1faa094c83991fb1e3948269098c0d2235488681591cb1ae548ce7c48c692387348468b91c29ba332046419210a44b38b49128dd124663e349119221246637449048ef50e3e07942c99167240148868bf91bb1bb248cc6e89225244231f490492131c5a37f48fe919723ca48cc83991fb1e3947961298d4f1faa3e4c6b982eb1e3a46fc8fa80d923c93e366a281711f1948ce81591cb1ae537466e891711f4a3c6c41a4dd1a44248246e89233243e350c63d8c7d242634847a7911520d63d94712922ca43f350c8fe4e258f86124c7d38ef520e63c747c98e25237e2b645b6880d243e406a919cdd122fe46ec6ec9225244231ec63e92091dea3bf49098e2d1bfa34846cb8d911e9e48cc88a906b232e3d94636921b20e647ec78e521b84a6353c7ea8f9316023c748fa8e4f21063bfc4a191ad2392486c52f92191fe223cc7b552339a8a260c7c6cf931f1a3f526e8cd7320554896911920922fe46ec6ec92251ae646fc0eb8dd104a61b4c83892331e6a32bc8bd91971762451473f8feca2f7350c8fe52339ba2094c3699071244248cc6a78f93241248946b991bf03ae45ec8bf91bb1bb23bd433e903f1aa2465c5d891e91cd2451465a8fec9aa33bf46c98d9523fa479c6a88d551aa62fe47d08d0705923a6c71e4dd1a44248cc90492251ae646fc56591ad03ae1f0c2498fa722f645fc8dd8dd91dea3bf46c98d9120e63c747c98d991ba237548f78e15176247746cb8d911cd239548a292071e9947768f491dd01c2358c7e75225a46645ec77492091dea1c7c2c99167240148ce6b9902a9bdf484c6f78dfca2f745fc8dd8dd9244231f49048d211e9e35cc8bd8f6524664884912917f237637649048d4f1f2645ec91591ad18fa3d3c6908f651dea3bf49189221244a48249148d4f1f2645ec91591ad18fa3d3c6908f651dea3bf40a1903f243a48b48fe5233a37e075c06c91e1232d48c678e8c4d18da465c917921b243148be77f8653210639547b5522d84a61b4c8388c7f18fa408c13d82631fd948766c98d951b2235546a9921ca457250c904517ba42645ea913cfc520c148a63e1849318f631f477e92131a423d3c8398f1d1f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48b466e8cbd2122318c8a5922d039229548fd8cbd19ba2ec477a917f237637646b991bf204a48448a291431d1604e47be50259762318c9098c0d1bfa364c6ca8f632236473c8128d451de62d8c0b38fa103863ce47dc50919ea2089c51c90912106484473750919bfa3d8c6a18c6323f632f45d89213222a48448a291431cd615948488f7c9cdf39a48a24fb998c235f47b8502598c647ec90991152422477a916d14b1dea318c630921322fe46ec6fe922d22fe46ec6ec90251f723edc63191d323f62ec47378f7d1e763fb2812cd4323f948b67a88227245a35cc8f591bf1f1e409463d92051a8647d488a906b211a47dc63187c309260b348d0508da39e34d47199225235a08f49185025a2fe46ec63191eb1f1e2ec46ec91fb242630346fe8f63223640946a19213181a446c6fe8f6318c644548e992171fd940968e78d43222a474c8128f0f139e2d348468cb51fd948b66a191fca34346848f7922c9f7337f47b18d4318c647ec6578bb1242644548e98a4d227e39fc7f6514ba2fe46ec6ec9197229645fc8dd8dd91a862ec463191fb197a47f48e99211228a39fc7f64e8b8e4a31d47358e691d16421a795ce81227d47462be916ea42308bc4f28f7ca29745fc8dd8dd9232e350c8a54ee79b26364477352339f1231a46319213181a37f49199211223a3c048d6514b910a45fc8dd8dd918c647ec63092131bfa35cc8f591bf1f1e452c7a889a71afe474463191d323fa45fc8dd8dd92296484c5d891fb181a31ec88d8f2b239e409478789cf169a423465a8feca3a344548358f6318ea48bc6cc8d3523a20b9479c8e229b3715648a74d99a39e32ec651508da28645142b2908ca04b3d4463090251b32366c7dc502598c6474c8fe8f51176247ec7f68cb51cfe45148fe8dfd2426318c7c98f1d20e6094c3698dd71ba6361c6c68c0d18f6446c6bf89a723a62ec48bf91bb1bb247ec8128fe31bae31844d38d35244a318c8e98bb11b26365c7a1913f1e4a08ec7be8f1f1a7e009478b83851a1e02a41fc86bd206e453c027917aa04b447474090251dfa48049018c93235945ee1a98fc89e8739fc7f64f2ba426303463d911b242e3fb28a5cfb718c647ec8fe91d31bfa484c5d88e5f222a3d8c7378f7d1e763fb2846ce831e3e3c5a917cd991f2648ba72fcc6323f632bc5d88a4d227e39fc7f64f139e263132847ce37235946d6380893d197a33748bf91bb1bb22ec450e914522863d747358d0d236a3df2780cd931b222a5c773c98b1f9d478e7a88e89110a2ec47c48ae312ca478a79dccb51cfe3c92631d02b239635ca791c2bb1bd53f6e7ed87750dd23c8a82bcdfd20d6415c7b150fb8656413a90dc9231f7d344e88d91ce9e4335ec6ca8d911b9229cc913c2e511ca40ec7e2913d126e41827a5cfd71c3537866bf8dc90f9a37847a588e5066e489a7feccad18c943fe87f85a6990b43fc6424e4f9d1e45627c6c9751f11354e88a906a9d1b1ec46718bfb1d1a42428a3ce8d228d415e8e78cbf0392415a8b3cd951b22459c7d94fb99a6a269c79b8fb91f99479e8e782cd1b9d47de63a91f69b9f473c6588ca29cdf31d47a88caf19822ec43928ce3210639bc7349089029a44fa651d057239d343e7eb904ca28f206c8484e33920e36146fac98b1c6d48966c2920d017a070c79c8ea0a3ff47fc7ed4f9f99b2055c7cd51ff899e178c7914e2d91e23fb28f1d13f1cce42228b3cfb919a13186630916718fa31fc8f191d31c5a47fc8fd8f9f19423fb26f7c60908963df28ffd16723c638b48e98c7f18fa47fc6508feca3ff47fc8bf91bb22ce488c8f58f8f197a37648cb8bb11ae631846f791bf243e48946fa91431e6a39ac09c8f7d01ce336c8485225a2ce45fc8dd92231bb2487c8cb8b25176247fc91291e9172239c47348e331bea451c8a28f8f1a1e328c7ed91b51b9d38b68f191ff22ce31fc63e8c61244a45fc8dd8e2d23fa479c6a28d530b263e347278f931d023c747fe8f211e6a31346be8d351a26486c2d9899f21f6318c13d8c7101ca42b48d68eff0b76486479d8de89a2724f46898de522e13c8672791e91e42404449e8f8e9ffb46fc7fe8de4a3c740ac8e58d72a3ff459c63f8c7b18fa31846fe8f2d1c5a348c8ff91d323c632847738f011e6a45fc8dd92231bb2465c5d8828922ce478c7278f0918fe31f466092251d0232bc90d8c63227e4584792921f04f6053472d8c712112420c67f8cf1211e402c10e8e5f056642348a58e911e553b9e7c68fed1c813c068b391e31c9e31f463f917f2376488c6ec9197194247fc6b991d318c231ec6fe8f2d1a4647a48df85931fda3902790ce811c9e31ec5c88c75210e3ddc85690d11e422d7c2f84f21816e11cc467921b228e3de47198f211a1e19f47808c2b1dcd3c06780829ca3c7459c8ff8c6122fe46ec6f78f9f23f6488c6ec8d73232e46fc5d8921f23c6459c8ff8c611f3e47ec8bf91bb244637646f78d73237e487c8cb8b25176248948f48b911cd23de48a28ef50cfa32bc7a88d351e8648c28f1cf35195e45148a18e6b1cd204e46e98dd71e3e478a918cd4f1de547fe81591cb1ae53e7e9098dfd02e20bac8fa516798c2484c6068dfd1a46459c8cf8f631f3e47ec0b882eb222a44748ff91d31fd93946304844b23b1389605381b1078a376a8e9d0710da6353c8e951ff9906) (ReplayFast.packedGroup 6 0x31cc84451f79ae646fc8f58f431b9e36048bf91bb18c247dc69a83991b3e3e3c66e8ead00123f5c7114ead98c647f48f5917f23763e3c8e98a1d1e8637647568f0f0fde133c2f191ed1bb53ab663191d31e86373c6c0917f23763764630913d1c5e17bc7568ec319e63fb46ed8cb9019a3b54383881b1ef947de63191fd1ae646fc8f591d3143a3d0c6e78d8122fe46ec6ec8f511c5a3e3c66e8cb323ee3f3490c800920123e8c67a8f9b1e0a366c82991aca3db47b47f64d9f9b9e31846cf80091fae41326cfcc611e862f546c08d892279366e8bf8da71b46055c8b74cf59b2636547838871246202f480a4fcd996645fc6d38da31e1e1fbc26785e31daa376c532916ea4333d0c630917f1b4e368c7178e751fda34c48858fc6a3ef3d44659917f1b4e368c0818285235a48c44388f9f22dd38b663191fd23a6373c7a18c61242637f44838bd5194600244228c2d082a40ec7d18e45217a16d49068e2d1e862f546e789071bfa484c8bf91bb1bb231848fb921923ea48148eb8eff1efa33447e68cf51b3538b67b191151902320c7168c61120e3d0c5ea8dd71ba6426490c8ef91b3e3f647e683c7229d38b68fa8ca11fd948667a18c6318c23b046a791c704d23a746ce4ca39b02362489e51ed819a47b2715c0d51136060c7154dcf9a863d0c6e78ca318c647cc8e78ad91af62db491889db235a203477a8f0318c245fc8dd8d931b22474c6a791eb1f263e3c78e872f1b12374c6eb921923fa484c6fe8ec11c5a47d290ccdeb0012211420a90e520123e8c84c90bd243236e48a48e3b0dda3f3a8f9cd4323e5328e6a1917f237637648cb8c6323e6473c9098dfd110a47f48e98ca318c6474c8fe91f3239e485c7f64ca3a22a3d8c6518cb71fd9470e304844b201548be7878e250ee63de2904c7731f7d489e304848f1eb939963b98ae51f7d373e6a18dcf1ae646fa6e7d17f237637648cb8dcf18c647cc8e78e651dea484c8bf91bb1bfa36546c892272412489c8f991cf1cca45fc8dd81c923d63e3a904d1eb1f1e0f6c8d68345241231f463d8c7f245e44547d980e11ac6470c78090a4a413318c8e991fd23e6484c6fe8f63222a485c7f652279b9e39947a18bd5244d373e7328dcf18c647cc8e78f1303923d0c8bf91bb23fe48226e7cd73237d47fe8ff8bd51f1d39966a18e651e6a45fc8dd8dd9232e318c8f991cf242637f469188851b9e3d8c8cf911523a6485c7f64e659cca354c8bf91bb1bb2465c63191f3239e3d0c909917f237622148e491ff17aa47f47c791d320ae445490b8fec9aa735cc8df4e65a2fe46ec6ec8e65232d489e77a8c6323e6473c7a192131bfa489c63191f3239e474c6a991fca44f44546b991bf1ec631b49179227044e0b3490291ad214a3b044c58c9ea44f37247a18d8318c236546c88f35244e3eca790cf4318c23c8479a51c9a2fe46ec6ec91c918c647cc8e78f4318c2484c6068dfd110a47ac7c78cbf19463d8c88a91c51ba235ec88e91ad1fea397c78051c9a32e318c8e991fd23e6473c9098dfd110a472463191f3239e269c44291e71e6a31bc8e991fd1e86360c6309213181a37f46408c7b246600247fa911d1fda32dc8e251c9a22a3d8c6518cb71fd948ce8049233196e3fb28f3d1f3239e3d0c63092131bfa373c7b19115238231dc6378f20a41345fc8dd8dd9232e3bd44428c631e263d44909920918f647dc88a906b23ce46b46a78f431af6318c63091c7090e362489e91c90011482690491cf18c648249098dfd23fa3d8c8e98d53222947ce909906b23e6482272fd0090011354e90b8fec9ccb22146318f131ea2484c6fe8dcf2412473c63791c1222a3d8a733ce671cca42226e7d21318f6354c6e74f439e8633b467791711f4a3df441a4f439e86397c8bf91bb1bb2318c8fd90931e6a32bc8cb921f176245148a18e6b1cd204e46528f7c9e87350c72f8c7b22fe46ec6ec8c6323f6424c79a8caf1d12484c8fe911520d635cc8cb91bf17623d0c8e78c6d23c2318c8498f1323f6397c8bf91bb1bb247f48cb8885242631ec88a906b1e86366477a8d951b22473c636922f1f663d2443e88e51f8a1ea485e91eb18c23c3c90891671f9a3e3c2ac8d7f1b9238148d8914ea3c345148a191e11cce04e40a6908919fe3df27a1d17f237637648cb8bb118c6474c84991fb1e6a32bc7a18c6323d645fc8dd8dd921263c4c79a91fb18c23c3c9088de11f1d3d0e7a191449cbf45fc8dd8e5f1bb13c4e6a78f129cbf37f4691919f1ec6350c8cb90931e6a318c909911523a6397a849d09319da33bc8b88fa51efa20d2849d0932296318c8fd91b51762452c8bf91bb1bb2318c8fd922d23d2474c734921f1a8645148fe8cb51fd9424e8bf91bb232e37627bbcc75195e45148a18e6b1cd204e47bb90852016338c849522da45a484c606917f237637f47b1911b23d63e3c6a18f512296318c6309213222a435477a8ad90cfa473c69a92252461435663191fb22fe46ec6ec914b243e3d445928c6121aa473c69a87cd244a353c69a8c631b2e3644779832b209e3efc77f85991dfa383c79b522d9762452c8bf91bb1bb2318c8fd8caf245a47a4734921f228948b68bf91bb1bb2452c5d88d43245942467a38ec6a45b37f47b18c6323f6484c88a921f23bd452e8bf91bb1bb2465c8a5917f2376376463191fb1762)) (q (ReplayFast.packedGroup 6 0x41bc7f189511c42458c8cd906d20863d12710cc531d4a41bc7ac8e091a3a461c8c9918b1ad20df47a24c9598fe31f464a50798fc20f7c91790f520f1367e8088fa5242d48167f086e69c5b44e43734c55a3e243bc87386e718aa0d8c89c51f182aa0b1462a522f8fc248ba6fac22f1ef93c865f490669b2b3a741348d9ca37f37241ea8ec69bdf39e48b0522f87be37fa90bd1070dca442c6d08f5ea1cb40441888d7520923a4479451cfa20e3e948e790c317ea442a8e7d10706c6442a890c363218533966728ce9211541b670c906d22423d8c8b14d13a27e41ae42b9140a42739fc7a2518ba3163da2825d18b209531366268f1d1a9e3e4a630cc611b9e484c6fe906b1b9e484c6068c7b0cae344a835d11520d63d8c3b291ce98c331848f991cf1b9e484c6fe8f2d1a46439463091f3239e474c8fe92171fd9439688a8e41214a3d8c8e98c7d18fe12f48fd8ec1200e09ec1318feca1a73c3c76a4c61a056472c6b94f4399c23f1a650c96d1f8333848ac4dcf9b9e33b467791711f4a3df441a51f78702420a6e7cd431b9d318e8bf8da71b4647428bbcce122ed373e6e78c63242637f48fb8fc123fa474c6508c6323fa373c8fb8fc123a63c4c69a8f431b0231849098c0d1bfa31ec7f690d321ca4472650d1151ec631f463f8fed1942318c7898d351e86360463090e4994332848fa50e59d8243927e0cfc118c647dc7898f351b9e45fc8dd8dd91dea1f3440485bb246246b46b9919723d628747c78871245e37bc7b94fc19b9e318c8fb8f131a6a3cd47a18d8122fe46ec6ec8c61242637f46d38da31f8247f48e98d73232e47ac8df8193143a36546318f131e862f547904d959f1e36548d68df523ea3fb486991151ec631f463f91d123e143967118fd721c9365663191d323fa3d0c9098dfd245e36548728ec11fda2c0c8fa50e580123d0c6c08c611b1237aa6cacf351966318c7898d351e8636046308d951b223f5c8728fa31d4229cc67a80bd195648c44ab8f9a9f8345fc6d38da31dea0e643e688090b7646fc91891ad1f4a37944389011196628747cf8fc11ebd47de8bf91bb1bb2318c9098dfd23ee47f48e98d73232e38b48df89c91fda481463191f71ae638b48df867d246247ac8bf91bb0e023e3c77a8f431b9e36046308ec11b3e3e8c9064d9f801236246f55205a3ea48147b191151902320c6504e2da2fe46ec8fe8c6323d6474c8fb8ef51e86373c6c08c61242637f47168f8f118629548d692311b3e47d47f690d3222a3d8c63e8c7f1941434e6418c811941367e4c58dcd0a2a3ce405e8f709c5b45fc8dd8dd9232e367c71651c3a386434c7ae522fa2fe369c6d1815722dd47de8bf91bb1bb2465c7a18dcf1b0245fc8dd8dd918c2484c6fe91f71ae647ac9178e211f1e423c7a88d351932373c631917f237637648fb8dfd242635cc8f58e211f1e423c7a88d351bde48bc5928f431b0231845c891e91ce248147bc8e59246247d477e80bd1d8236747238ea099333d8c88a8c9900123f5c7114c999b9e318c8bf91bb1bb247dc6fe92131ae647ac7108f8f211e3d4469a8def245e2c947a18d8118c232646e78f431b0231847608d891bd532668fa8c99235a38dc77e8f791f7e1ec43ad8f7ca11f337450e917f1b4e368c65992271efa1ec48ba910b1d263f1a710cdcf18c2388484780091fae4132847cdcf1c4234d491791f7164a3d0c6c0917f237637646318c61242637f48478dcf1c4234d49178c6323fa474c6fe921323ee32046418ca3164a3d0c6e78d8122fe46ec6ec8c6318c23fd47878e251d1a3df43ad8e651f7e46b477e8e36994747d46508feca11f44547b18b91240a47d47fa8f0f1c4a3de477e8773211d38869178c6323a647f46fe921323ee064c6e78f4318c23d44710922f18c647dc5928dcf194600247eb8f8120123e8c90692310656414c6318dcf245e47dc8fe8ca300123e8c9069231108a3d446cb8e2aa0a746b47a88f431b0231846e68e231ee23bf46bb83371f7e3c3c8304e21a22a3d8c63e8c7f172247a49028e691ca647d413d8ec11c420024804905318c6474c8fe85951fd9414e8d68fed20a63c147fe4e219b0236246f54ca398f63d446318b251e86373c6c0917f237637646309213181a37f46518f0f1c4a3a347be875b1f7e399477e80a5235a44747608deb1b9a155c28a8f391ee148be63191eb1bfa484c8fb8a1d164a24346e7917f2376376491787cd101216ec7c79231235a37bc7388f63222a0cac7df904f0f622c4c7be806b1c423dca917cc6323fa47ac6b98dfd242647dc50e8b250a5a373c8bf91bb1bb2369c6d18f51245e33746f791eca45f3e3c3608523246246b491788451b2e38ac88a8f63172231d46828f7d19c613140fb910b1f8d48be6318dcf0a4646b48fb8b251e8636048bf91bb1bb231849098dfd245e31ec5928f431b9e36048bf91bb1bb2318c6309213181a37f43608523246246b41958c99223a3fd478792091c4948be88a8f63172248148fa922f1fe938864108e209ce337bc66e8b25172247a48278e71124645d47be4e2b98c6474c592890d22fe46ec6ec8c8119060cac81887b11efa38ac553827b0a163fb26cbcf031dfa19846a790991e62365c6c891c71fe2374c8994f239d763c8a8f6ccb322fe369c6d18f5d1daa21c488592311f8e127c0ab91ac9d5b) (ReplayFast.packedGroup 6 0x41bc8c9837d1e89410e88e8e34994f06241cb915b194d42662a7913ea187338c84452138286160c7c450679d7a419a638cefd0f6e41247488ddaa3b300948ec50678fc235228edcf1b207b20d47d24e219c4241cc7bd8f1c9c2b32cc70a8a1d1ca217fc81e4cc19c2a2ec466091da9f973f2c8304cc1925622948cc516f86ca45ba7b2ccb11c2a28744068e51207b3b547b98cdb19b2123c81e4ca39cf6328a7e5cfcb1b1d328e57a8de69bbb0a941978ddc989b153c25e8ddca303372488dc5191a1135966768cef1aca41d466390391fe6446a7bdcd4f1f2546268b19189222a3d8c63e8c7f1ef546266408c831ef5455685b900d22a93a8e092809923313fa66168e451bf63fa4751922ea2c3331c90b506b88b641ac8b04e499d5e40a27b4cea70da5462e8c58c4f1ed1446e6d08fc69c43094c36990711c4230344a88fe320de3a947188e429c43382468e8e21223631f463f8e491c42311c5c78ea51cca45e48b14e499ad2462c8c78e311ef63a948bc4e65a0de3d148c9518f84a61b4c8389187231e3a9288dce211c12347488d8c531d4a41b47ac906f1fc62544732911b18a63a94710906f20da2e3c7a24e659ad2462c8cf919b1ef63d12890cbf522413bee8088fa4a2ab31446ff80d122a937ce2438df2a1fb43f44cf4fe59fca288c77d4e2184a61b4c8388d43214e38847328e491d4a38c48c74e49a2fe39246c48d8d1b0e374c6eb91891a2a458c8209181232e3c6c8b991eb22f2392479a8cad1762313469a8d7d22fe45a46ac8da91a2a36946298c7d1c12328c8d68fbf1ec239fc7b28cad1936064c8bf8c7f18fa33046558dc91f1e47446328de720ce091463890889ecb427461a8e711fea3b848ed916aa31341bc6a78f9318fe31ec7048d1d189a36dc8c39189231635a47b28d1d1c1231fc8c3918b1bee253c6b48c711ca634d46be8c7b1c9236dc7dd8d8b1b0e36346c48c5320de45fc63e8f350b763efc6f48f61109630d400882151fae32bc8068d631e8a484c861922f223e116c57a90991dc21c7c89f8bb1072e16cc88090ad1bce3c148478f6b0702367a84ccd891b1a361c6b190c31c8a42647a490bd1e8242e47f08dd71ba6362c7e8904322ae262c5ec8b55158e38ec8a48fb310b23bc46e590590c5e3f9a7b2d1ad0a163d12732cd43214e38847048d1d2236314c7528f5920de3f8c4a88e651a2a458c6fb8f651ec64454820916318a63a948378fe312a2466c6268d7d1e6a3d2c6a78c571e3645cc8f58ea51b1245a46ac8d5d1f7e3d846f68cad232e2ec46c38d35149a39fc89f91411dc239c461a909d1b9239647c74f4ba35a328c6f64e6598a63a947ac8e091a3a31347328ec11af636248c39189231634d41758df71bd6253c7a54e6598a63a948378fe31eb2382468e8c4d1ec246a48c991872312462c6b48e651a3a38247ac918b1bee253c69a8d7d1f7632046c38d8d1b1241bc2dd8de9109630d40088d6324263d148618d1d1c123d648c58d6918ba317c62d8df7129e34d46be85bb1bd208540088d63186a212c85c900d1fc23f5c72d8d4f1f263cd45268c811ba6362c6c38d8d1b1232bc917911f15ea3b3479a8af51f8a34f46b18e45213242e47f08d4f1f2629346408dd31b16361c6c68d89195e3474770832f192232347e88f6b2086262c8a48f9521c23c146f3818f1f3242ac4cf91af22993e566a78f931fa23dac8bf8dd32292441c7ca8193031e42a46ba90b29f2b3cd457a90c1201a375c6c38d89195e379c7828d2b1f2a3cd46578af51bce353c7c98fd11ed642c485e917f1d123bf45ec90e51c76377c892906922561d34103512ba25614e43a189aaa25744ac894910f07e2473a887cf051e6a2bd46a4910f1a4e34a48938a11171229d2893d001224e1d3c6b88f5ea1630e544ce81ef0a2d3b3689f83972202379c78291570e3e423c7b58ecd1e6a2934657913f031242c45d890110b662bd48bf8d4f1dfa2f640158d07239e082485191651be226246748af9215d3b367668e0d0e9e0d8c68c4e65a35a142c7a251dba3b64512723c2eb1c8e386a64ccebd07be253c69a8d7d1bae362c6c68d89193248ba6cfd1071b3e331c8594ff59a6a0e6438f8e22994734546298ea51eb238248324fbf9a6a0bac7388e479fae3b040048dea9cb308bc4f28f7c9e333c640128f16a0cb165428590669ecb3d946228c4b20c939c62dd8e229e973d2c0044c99a0f20b747eb90e721de37a47a986e7101236f489c50c39fc23aa484e8dcb1a322fd41b186e7218636cc88e508f95020c8c76651579ac6391484c8fd1208643844c59148a1c339146b190431fa243843db8f491a4e34a41f886e720021d3c8ab8d1920fa18bc6b8908ea1c3352475b8e4d1a322fd41b190e0a11f3bc434c50439b3a38d47598d271a5242743738e0d1b9636cc68c4f959f2a38d2811d0a30412341a726cdcb0e9e393288ec6691f2b34a47064f5f9e0a441c79a845b1cfe32bc7af85b322823c3c7d28ff31d8e3e5490b4f5fa15241247d28e970dca3d7a851c45b195e44fc8b285b31cc642a482450a7a14e428c6298ea520de3f8c4a8911d18f639048fa9162a23b407c88e91629c43350c7108c7d18f631fc8118e3122c63a94796906f222e410c7a2502398fe094c36990711c1234748c78ea5230e462c8118d689c43446c6298ea51eb2))) (q (q (ReplayFast.packedGroup 6 0x2e3c7324e19967e46a2889cf1f222547666ed8e83228a3c948ec4fab995a39fc526913e9acb469c6388e34a2af3fdc713520b99ba32cc9054f8d9962050c7c64c8d9b3e45fc64691571ba635928abd1571f563d4469a8e191b1236346c391971b7d32366a58d471ef632346fb4d9f9a96351c7bd8c8d1ad136de8c58d68991b3c748c59073231d38667d58f511c32323463d8db71f7645fc7298e2118e6311c8ab8ee105d61c7c7bd8d9f1e3a2e4483990ad210a3a947b085b31c7641bc64c911f1e8a39e46d8ccb522893eae8ab8e19191a45fc83a8c7b1b6e394c7108c73188e180c6e98f7b21663c74886907322323a948378fe31f5636c47b08e391b3e41bc8bf9075221a44647bd8dd31f7635f47a28caf22fe3c5473f8ebd223e142c57a911d235938e65c88e389f5745fc83a910d2232374c77082eb0e3e3d846cf8fab17223dda71ccddd1f563dde85685b31eed38667bd8c8d18f636dc3e184931f4e311c75386d320e2390c6068f1d20e63a94853906f171e3d12646cc8d20e63dec78e51d599ba230c8de4c8da2ae388468e8e09231e462c6fb917f191a3d4469a91d51c3236246c68d871ba6465c6b28dbf9afa253c70d884b186a3f8405182ad1b7e38e4653ce9f194d38667a88c471d4a45fc8378fe31dc20bac38f8f6120da38646cf8fbb1c82374c64c8d65223e3d1473c823b196a44fc8a190d1201606228eacc471d4a41bc3e184931f4e3a9c36990711c8630348539193171e3d12653cdcb2139450e7448c731cb6310c8a150d19d123d446398e5b18863c943ad83e721a2329c3c4865b23a9450e6718663194e45128d3d1a7220d32366238ea522fe353c8378fe31a3a38248c7918b1bee455c30191db1c4232346e991a923263594859914322fe374c6b29075221a44648599193232e311c752906f22ae388477082eb0e3e3d846cf8caf1f56477c0c48397220636b46c28f45199a3cca6d6cc4705d63d848bf9075221a464c68e8e09231637dc6a78f931d4a41bc7108dad1a9e3e4c8378f55235a142c7a24dad9b5a311c1758f6123263eec752906f1a3a440438f82eb1dc2464c837915d1e8944067a2894f149a32bc7708dd91b16361c6c4917f20ea39fc89f8189072e38ec88090b91ade321c83c8dd91d7a0d045ff911f19463c147068993224240e283cd07921f6447c0088ca31e0a436287dd17f20ea37646438397220644044a78ee1221a41e488f8ca31e0a436487d862b059229dc63c8f7f202a3ccc7838fa0a1f740fc33e90fb2442274c77e9058a1730e5c880894f0e3e3b846c58d871b1a36246f4884b186a004480690b91e8242f47228d6318f246947548ebd06822ffc84e911f2242328c71c8f051b5e3dba6d6d1ad0a163d128a1cdb11ec2450c8c98fbb1ba6353c7c9906f1e8a45fc83a910d223235f473f8caf22fe3c5475e911f15ea447428591aca2873d148378fe322fe367c6ee8a4d195e374c6b29075221a44647d59143072e440c8808189232e376485991931f763e4c28591ad1eaa321c6d68f331b0a315c7e380111d7a39146b1911f1946317c62e8f05204638342cc8e4a9f8f45fc83a910d1eaa41bc7f18ddd149a32bc8a191931f76362c6c4915d18ae212c008894f201a42e47a090bd1c8a358c63c91a49b5b311c666511d9d8a040c4c58c57002239146b18ef11a5244747e78f051dd636b46f38fc721ae33847c28e8f1d26444a78ace7f195e45fc78a8edf0206262c62b884b002240347228d631b2a3bc47b58d271a5200348d58e0d1f9e2bd47828dad1bce3f1c86b8ce11d2e3e1278ac50b235936c68bf91971b1a36246a78f931d8236046f580091fae36c462b8103235a142c7a24db19b3e3d148bf9075221a32b46d88d811d8237ac0048fd718ae3bd46168e4521ce31cc7df8523093e3f44799903f1ed6253c66e8f15001a166426283bd238612026d8c50b2359333666e87011daa15f46664fab87ce198c7d550d9a1b2358c70690011b6204cc75c4db1852636c47644fa199ba1c047ae50fba1a21e2487d4c8786c640e28d2d0d10f120e5c880922f223e328c78291a521f743ec64385991d3a3daa8d2ceef207e46947d0900f1c19321e0c4867d190e488476e91a2a2bb34d45268caf1d12464c7dd917f20ea443476f8e7f227e06241cb85b321a238ec880878922ba42d476c834b207e19f4195904f16261ec47058183201545766f4884b0022085480690c11c8a358c69e8fc521f231748ae8eef1ba63c148478d2b1ed6416c2cc90fb207e46948df90011e661d3c2be8fc6a2bb328c88f8ebd23263eec72d8c45223e45748d58e731dc601fc73b8de71c723c1472650fb8cfa43ea7aacef5149a32bc291849f1e6640fc66e8f55127a21c482850239d8a2bd422d8e7f195a45fc3019023065e322c88391611fe637648098f17039e2e1c8a090fd1be1408e57a845b1cfe32b47778f93227e0e5c8808de71e0a447471a8efd17b2408c7255051a0a23d72646cc471d4a41bc3e184931f4e3a9c36990711c8630348538b8f1e8a464a643c0d50656321a766c7011da937b64a78de898af253c7b84f4b85ba41668048e0c9de3262c71a4fb39a4e349415651499d7a41e28abd15720e63dec78e4e3b87ce198c80550318a862b7c81851579a3a38248c7918b1ad2310c8258d1d1c12462c6b48c471d4a) (ReplayFast.packedGroup 6 0x332e3088ec52069313e38f8c56a0e336ec373517d99b23a3c8be520b94aa482a8e9ccad06ca328a70fcec30fde38ba825ce1f20953fce6888fa50dc946ee8bf91bb1b3e3fcc67e4c4b9896466e8cd8e43a07a3da472151f3a3e6367a7b4d13109263e9c7b491d323b640aa7b4cc591ed241c2898d1db0dca353c6884c4b989631145f48c4f226131666648c591b3e33f46658d231ae636843728fb49a47332c6b9910aa07b40f478d8d22a07b40f469150179f4a348e69190171b3d464e68e8e091b6d372e74f8dcb1af146267fc8aa31c19367e6a18d9e9c633a7484f4d9f9b3e38c48c48ea520e63dec78e4c47a0c2379c78780c9228146268c48c471fc625446cf91931a36388477d8f971ed6367c8c99163188e3f8c4a8919b1eb2469c68d8f971b3e45fc8c990411df646246238e211a9a2ec48b58d7d196a39fc64d8d351d123ba46eb91db22e647ac6c38d891762064c7f1895122d235646d48d5b1aba3694738884b186a3f8485f909d195637247c791d118ca379c6408c73211241b45da9141204237d28d3d1ad234e35327b5cd4d1ea232bc744917f1bae476c8b991eb2082458c8cd8dd3222e3eec5d881931ef63d648b48da91b4a39fc8b591a7235a3dac73f91db143a3bd4081849f0a46485c81f8f8f243e482a7b5cf6b1d8a3af463d8dda9ed735f47a88dd723b645cc8f58dd31b12445c7dd8425032645a46d48da51ed6326c7a88dd723b645cc8f58dd3032645a46d48da5212a35d46bb8c771c5a3e3c7a18f511b4a3c147008e451ac63f4476490ea9e87379c122910b1e8642226bacc9b1afa3d446eb91db1ba6361c0c98d591aba369484a909d1aea32ac69d89d30a463f447118ec90022358c8758c651bce32041228eac9ed730d40dc84f90d36388c7b88fd11aee31dc19b8f6b1c5a3e3c684906108a63c3c6ed8cad1abe36a46ad8da522de3a447088ca31e16314488f5199865e0a948cc4ce399c63a52716cc9b032633748e88feba11209146f350eb9b523694782916f1ede1edc6ed51a79a3e3454832506d855a22b405e9138a2d732d473f91db1dc21c7c8a2921f22d53e5e6cf8f7b1e3a41cc8c9904122c6311c7f189512336362488b8fbb1df6064c7ac918922fe346c76d8e311a3e34547108f611f2e0bac7608deb001221146168d4d20da3f5c6ac8d35234e388a836d06d1ea232b46fd8e4521de402487590e921ce3f5c6eb91db1ba636246af8d591b52356c6ae8da51fa23b246ba8feb1c5a3dc405e8fcf0f6e0fc46ed8dff18f53f3e6568da91a2a38d47b78fcf1e0a3bb4651804f223d3fae7228fd11ba6361c6af8d591b4a427c6ce87b71fd541b683291ac98f745bc651911e9c5b375c6c485b7093e148c7164d759fae374c6c38d791c46148c69d51899a86311c7f189511b3e458c8fa8d4d188e3f8c4a891891b3d483e65e8f251bea45128ebcbb11d0232bc70991151ec62cfc8eb8f251ef9445e8b191171e5935366238d9f22c638c47a291791a9a483c7524d1b9a86346a8d9ce792365346e6cf8d1b1a2a37dc68f9193239a311c7f1895122c638c47bd8d751e3a41cc7529178a22f445c63d906c992f32fc7288f89192e413a6bac37d04c63202758cd751d61464e6a18c471fc625448c64c81a2c6320488a8f6318fa31fc43c4c819902320c43c4c479b3e38c48378ea520e63dec78e4efb9b3e45fc8b48efb22e6465c6ec4d9f9bae367a835ce7920d532360818f709b3f350c6cf4d31934e3b1a90bcef50a463e3c66e8d31242d367e6cf8c8d1c42311c7bd91931e3a45fc8398ea520de39948538e591fbe3c748398c471d4a41bc8c98f4523263eec6238f1d20e63a946c48d8d1b16352c6a3918f231637dc7a88dbf18aa447c7778d7d20de3f8c83a8dd31b0e396c5d88193195a44347a88cad129e35f47608deb1c8e00244228c2d082a35dc6b78fd721ce43a480490ef1c8a37ec62b8fd1245e148c24f911f19463c146a48d271a521b9c89c8da11d923fe41f887b71fd63ae2886cf611d1239fc886845b1bde41ac57a8ca32282317c62e8f0519ca44648838c571096004480690c11c8a358c69e8d2b1c963c146e987d11aca322428691a9191637c42b68d012225392e7b58e4b20863f427efcfdf0a163d1272ccf7b1e3a41cc8c791931886412c6238f1d20e63a94837837d1e89429e6238f7b1e3a41cc752906f0f86124c7d391931d4e1b4c8388e43181a429c5c78f44a20f040c2918e59220d31564a78d7d1d7a1f841ef922f05ba3f5c62a852318ad352671a91211a9222e48788eb7225936fe6238ea520de464c6df8f44994f33848444e65988e3dec78e90731d4a41bc7f18d4b1a8e463c8c58df722fe464c7dd8d871b1a36246218c8d1c4239947db8ca7188e3dec78e90731d4a41bc8c9837d1e89329e8258d35193235f44a78e471e8a447c7b08ca7196a3a2473d8c731cb62ec4770871f1e7644fc11d9082994f386c4258c351fc20ab45fa8ca72141469e6c38d8d156a069c84e4e59a30639648d34ee5995e37ba6b2c3110fa239146b18d651dba34a47728e0d1cc63bf48244d659de235927dfcd811f7d36fe6238ea520de3f8c6398e5b17623b84175871f1ec23a247d58e7f1e76420e8d48e53210647a467287251efa469a732cf7b1e3a41cc6238ea50f86124c7d38ea70da641c47218c0d214e)) (q (ReplayFast.packedGroup 6 0x33748154e179c2e412a884cd7f1a6135b666f91589c6f29e471b5091a122315a82fc4c50d5e22a280bd1eb202d465e6ec8d43232d483e9078dd89e333c646ec4c979bb224ac4068c969fb7347c7ed51d9a3b2376270acdd91a3e3852638cc711bb13d966ec8d1f1ec9376e6ed8dd89efb3df46ec521fa43e3762728ce511bb138967128dd8a3d7347c8f54cf19a3e33c282acd7b1b1d364e6a18d92a3d3347c01281cf19e1376668f8dd899db253c70d4cef8c0a3e4268fcd1f19de33b47be4c8f991e4512709cec502f640d2647cc8f22813e7679890971c923abc2e48d0aa2e735ec8b94e2f85d638ba70bce1704c60df47ce4fe98fc20aec7f48f22a02340445d88e12a23f447c6a191e8a167475c7ea4cc7a022064c8bc8d4d223d378e8d98e291a7e378a772d01117623b9284cce7904764262808d011198e42ca648c3631e5d3de67bc8c9120a938be6c08e2ea0bb41746b6905e99fb167c6cf4e378e3e3452724d0971e623922680d01d1a023f728c7ce37231d42ce8598cfca36f38dc8db50cd9c6e433286fce3721bd312671b8c489b3f44246cf4ea79c6e3a9a7f3ce371fcd428671b90a09b5738dc6d550779c6e41da7dacfb51b3d3a6671b8e98a13738dc84d5183a30633f2752ce371d493d8671b8f60a21733f48088cc72165339e3878fa4a04304e48104cc38f9a4602674ce8f203941c60c891809bf730b46fd800921ce35ec15d881120e23142738cd7d1ce1408666c9020a3d33eec88b4e539ca60a948f451b9a372367a793c0091fae388a68fc835198e376268ad04b1e5a463468a8d1f239a3c9a8fbc1911f51332e1c28cca998f367c66391b99c7e46e47d250e38a322fd48714e5591e639548244eab9ac240d42b88eab1c91385e825918b06fa098c70b50f397ea0d8c87950219dd23c248104ca19d1e07dc6504c6d98da47da835ccaf20d53c867ce8f20a2bf33a48af4faf99863eba662cce719893e9667e8fa5221538fe7d286e498b338dc62c91311c7d37fe6c58d891bfe34fa797cd7d1e5d46ae68a91aa9b8f18446e34fcb9b063f2a8f1ccbb23c534de03c8d369c633a7c7184ccb9d9e332a8c0cd7f2301484e6379212a45f3af49174e479b02391a738cd351ce1489e6599226a3ef39548fb4f8d98de3e328baccdb22e946ce65791b29e4735ec7915117a22e4642691c7991a4547e67828fdc9e5b47e47965179a0de45e47a29163232134be6978e351a72349471b903d213533f667e8d9f9c6e367a8ebce83039e38a2897d12f2139465e8cb8e4323ad329e72e8ca69c6f38dc6a18c60a057072476a4e379c6e476c8154e379c6e45a47b18ef5235a45a477791f2a35b46b424f85bb24623d447898cad23b645c46ec8c631bca45c48f54de59f1e21c466e8f9b143a465a631d17118c647ac7c74f638a4647ca71bce371ec6350c6f28d851c6e472c8b48cb51cfe373c7708dfd1b4e38cc6bb8d351ea246649118d7323e637647de91971dce064c5d8851501e2358c79c8fc51c023c147ff8c469c67379471b91cb22d247cc6e78ee11c66373c6fe8da7244635cc8cc8fbc9ec73d8c6ac8dcf146a350c88a4d599a8635627b1cdcf1bfa429459f8f629bcb37948e5916918ce47cc6be90da9bcb3e3c6f2917123d547ce8f98dfd1a42345c8d68d431896419463f8c831b2744547b14c679c6e472c8b48cb51cfe3a246338d7d1c6e472c8b48cb51cfe3a246c98c771b45319e8d68da30a1616546338c4b04f5368e7898f511b4e368c9118d731bb2465c716917ea397472c6b9902a9c6f45a471b91fb1b9e3b846c28d891a86476c75180091fae41347a88cad20563c4c7118d771ee243b47d190091f0210547bd8f1d20e6094c36991fd1fc645c46ec9197164a064c6c58f091b4e345c6d1920d24620cdc32f8d0920c23c1478783c517aa3f6c6518d411f7a3a3469f8dcd0cfa3df475d91551502380a8fdd1fb23b640aa8b5cce122d53a8e6e78ee11bfa369c6f5913d1d822f548fa8ea31f7938de71b91691afa3e2c65c8dcf1dc2369c6d18d4323b647f48b8902b23a23e4c7f18dd91e3a465c8398193143a094c3698d911a6a3d447898ca319ba34fc79180091fae3e8c7b88cf5017a3e6c52a92309f1747ec8ed902a9c6f3e3c6f2917123d536468ed902b1a8636246e78ee11bfa388c6c98215235a3cf45818deb1d8247d26c9cdcf1dc2364c6d38d911b4638dc71150db9b9e3b846c98da71b22368c69a8e711c6f38dc0088d6321b640042d28f8a9fe7353c7f951999c864662751ce431d454636721918ca3a347448bf4fbd9f7a45fa8face4323e93e3e7c791baa22b390c88a4fed9ed23fb2688cd4f1a2145b6721916c9bb337648dd4f939a9e3e4a7edd1bb1bb238947c78fdb1e51356672191f51bf945a67b48fed1a8647f28bbcc3122ed387e5808e1e9a633724698514799b6451a8b9c2bb1b1d45ae7478365086245628abd1570a2935366568ca29b8f3b3c6e38f82a3ef22948fb4e319dae38c2862d0c504bd446e6c28de91aee446a820cc5f22f9469e4c490489eb33a5c66c8a131ed7055c8ac4f97908e45f277dc4311cae166474b90489e5f253c7068f2f1bd1479672b800d1d2228fc8f24e2186c63832733ccd9196628740c9857d1ece0b4c1ae8de718b6399a68dcf3f1b6a40d278dc2eb1d3a3672691c1f71f81) (ReplayFast.packedGroup 6 0x35a43508c692316466c788509999b6442c6228c431976426473c8f25228a33e47be8c9d19f63faa704d0171db6350c8b68e091899430e8a48f4f18de32ec8618feca293352c6a3916d231635a47a7837d1fd940b66c58d890fc248bc8168e34a187336c8858c9b1cfe3cec89f8f7d029a430a6d5d0170e1e208c6d54f4b8bf21edc76291eb1b1636240aa8fa50e1e01fc7a58d109e9f40cc83990171a96351c6a18f2d231637dc8988493189a3e3480d81551dca34346378f4f18b21b4c88b8d8b1b120b148a48d3f1e8934767b0901719b631647f38fd5197644c42498fa71a861b4c88b8dd71ba6351c6a58f35222233c47ad8d1d1e6a3f8c8a0837d1fd934766868f2d189a31ac8c5837d23b23b946fb8d1d20e640cc3db8edb2262124c8f58d8b1a8636241ef87e1245e0b748068f8123e22b3411f901b1c6a25d48178f89152e03048c18fa508a6460268ecd3f1e89382670b8feca283336c65d8c590da647ac6eb8dd31b16351c6a58d8917d235a484d918b09f245b48ec8ee51d8a34fc7d28c9590223442678ccdb1e6a350c8c68d471a9633c43d78be91ad232548c58d9322da3eac7f64cf18f5e34327f3d179202e461c76d8e169b8f405c8c38edb1c2e45e2839d0731ec1413680b8f0f0732375c6e98f7d1e3e08bc78c9183070a36146e4904d2122371c42584f11fcd3d3e66d9017221639fc6568f25228a3eac7be91a919f63d3a6eed01719b6350c90f8ddd228933e666d910b1e6a31cc7a88e5b188a310c74490891e4a451489f8cf9168a08ec6788feb9e9e42028ced10b1d1232f48ce4cd7a216453c66b8cd31fd5344e66d8d129ec3405c66d8f612282382468e8d43231e46348c5919318a637dc752906f1fc6391c90f8ddd22f239fc6d84e47a02e336c8378fe31c8e407c8f58e3f1bae362c6c68d891db6367c71b90ef223e37a48d9920519d63df26f4c94f1afa3d446f4884b1fc20ab45fa8fa4a40b253c8f58d8d1b1235f44f29183120e313c7d2884b17ea14649024ceb99b6405c88f91b323d638fc6cf8e47203e375c6e98d7d19d63c7c1178f192306241c6278fa51fae0e14787919f22f143be4a78d7d07be48bc8a482dd1fae439c8778f710dce241c6de4e47971e45e270cd017146a38627b0d0172282382468e8d891a86463c8c6918b2326314c6fb8ea51ec2253c8378fe31c8e405c8378fe31a863a841759185171e45e2723ce472306253c6a191171f7647ac6c58d8d1e12442c8bc8fa5237215f47338cc71e1e37ec8b94e479ea234d48bc8e47171e461289eccc923713c266a191171f76375c6e98ec31d76376c8bc9139198d3a864a78d43222e3eec8f58d8b1b0e36346c48d7d1d42405c6c491791e12253c6c68d7d22723f6c89e8009108a439c8918ccf21422fd428c86e69d433a847a88cc71d763c8c6fd8fa49d4334d43e68dc91d4230d410a909d1e7a3aa46f55139a3d60d948dc4dbd9b7a2bdc89c5141a02e350c8c68c531d4a463c70b9178a24747ac8dc4cef9b12374c6eb8cef227538560818e0c9c9b3b3c4118e4c9ee740f479a88ad09ca3c1c28c8f8f1ca2055c7b94f6397d23e9c7ad8cc91f1e1464373894f1ec6412a664ccc902ae38527b1cfa70f5e3d6a65fd033207a374c6eb8e511b1a362465f8c6b101a3e247ae8ed90c0e0ab28b4d1b922d2405c8dc8cc91c7e3bf45848869070a3d8c7529187203e464c5c79178a2d340f48b491231e1e273c7c78cd918b234348a08fe31fda41bc8de86671ecd448e8b48c590da6450480b9123229e442c4298d6112b2297c18d8ea70f3244c468684931fc634fc6a68f351ea2348c8bb8e771d563d32891d073231e464a688c95918a13dae8858cd9108e3daa8a0d0171a96351c8988d690926462c7d38f5b231d3a9e7f68d0da02e352c6a18d471ad23cb48c5516990a633244e991691a1a3fb48bc913109263e9c7538f5b108e45047628f671a363adc3d78e371b39450680b91691a1a44c42498fa71eb63fb46a180e523093d9e885903d19b63c3c4e787ef1f1e3f5466c8157197a456476a8f671cd6230c8a081cd1e693aae3298eaa9a1b142c7ad8fa72262124a8b4d01719923a948bc916919b640f48858cc91e1e273c3f78f8f1ec2336465c857d1cfe45047b38e071a1a3df28b4d19f171e407a8cfcec520de3f8c42989d31a363adc1be8e371b393d8e80b8da120e63d8c8cf9163202e41cc21891691a223d6c2858fed22463fcc2498f4d1d2e395470e519fa33e44c4249519fa216458c80b90731f4e3d347ad917718623a5c72a87991fda352c6a38d69233e462a7b1cf631fde34448888f5b0a163fb489191ad22c6442c72b8e970f5e3d648248f8f1dfe44244d38dc90d3642547a48ecb10b234d4852904aa35b3d3489884929ec7442c8398be91fe6124c7d38f4d22223d6c7ac8f8f2212426c34d50a581ca42928b4c0e51a223d6a8bccd4322f1426e80b8d4b1a8e426a8edd10b20e63d6c7ac8f4d1fe6124a688cfa71a22124a6f4cd35129e0e646f44c61884a442a81eca1d221534e6592910aa2c70c4488551918a5a442a66dcbb12215355e3e8910aa29f064c8855033910a442a79fcec5070a3cfc6688e3520662da440c8d57229d33762dd8ded9a6a37b2677c7ef1bb5426665d9098a11f3bf42498191211e38347a6896b19dd38be7608e2ea057)))) (q (q (q (ReplayFast.packedGroup 6 0x124c7d38f5b1a463fb277dd1632322395c6398c431d2e30c467085991df622a4831905f15be3ebc87f8cc49f3b405c6a1918d1a8e361c6a58d8d17d235a486f91cd1b0a34d483d4ff597f63df26bed1cd1afa3fd2665c9cf199538be62c8f0f243e38bc7ea5199a02e461c62c8d431b123b848cc8fd51d8237aa897cd871b1a44ba8edd1eb23b646e26b7cfd522f1476e6a58d47231635a48258d8923b635bc5408f9d221610c462c8ca91b0236148ad91831cda3a247e08fd50afa45e27cecf9d05d63b046f58d331e353e768258d4b1a8e462c6fb8d6923b635bc7ce910b207a2a0474e91eb1f4a338471f8dd71ba645ac6ed8ec51b2a1c3c6cf8d1d230632e42be8e511d993e768f58fa506c62a0462c91791faa3a248ad8caf197a3d448c185bb1a6a23547974d6f9ec2352c6a3918b1ad244c42498fa718b23d6c2858d6f195236048ad91791d123f526b7cf61221647ac71f8d4b1a8e462c6fb8dd31bae44c42498fa71eb632846ed8d951b3e3b440bd8ec51d3a35bc61a80111c8a389c6938bc31f3a33b26b7cf61221647ac71f8d4b1a8e462c6fb8dd31bae44c42498fa71eb632846ed8d951b3e3b440bd8ec51d3a3e946b782eb1ea6442c8f58e3f1b3e374c6eb8ca11bb63b440bd8ec51a96351c8c58d690a163e9462c8d8d1b12274c1e690e721ee43e48bc8d1b1faa3dd474484f122b63e1c6578dc31ee53d4e7138d271a4a2f0c6768f9d0c7a166c68d8f531ee935be7628d8b1b0e36740dc909f1ade253c70d4ceda21646447b0913109263e9c7ad84e51ba6375c6508ddb1da247ac7d28d4b1a8e462c6b4843119c231cc6fb8d8d1b123d442628f631dfe39242f04d959da23b1474e8d8b1b0e1c7c6ca89d303723f5c84f8d671ade33b28edd0731ec2442c8b191eb1f4a412c6a58d47231637dc6b4913109263e9c71f8dd71ba63d348bb8f0523b6442c8bb8f0523d63e948258d4b1a8e462c6fb8e3f06c63854885916320e647ac7d28d4b1a8e462c6fb83631dde45dc7828e971ad2395c2188c4120963b7c8988dd71ba616648f28efb18e2418c6ed8adf1dee33147c88b210ae22f0c8828fc90c4202a42be90092306148c7064e159b3e1c7c081898b1c2a14547fb8f391de2313c6928d6b204d476e7ad91db19421dfc8c18ddb1df636146cf871f120e45a47eb8c56a2b7405c7b0910b1fce317c89884931f4e47ac71f8c591bae374c8ad8ed71ec2405c8ad8e9d1fce317c89884931f4e31643698d43222e47ac6a38d4b20ce3d8480b915b1d3a3f9c62f8c5d18e63114621913109263e9c8f58e3f1bae374c6c58d471b0e352c85d8ddb1da23a7c8858dd31bae317c85d8ddb1da205ec73c91eb1c7e31646c58d870a16323c8bc8fed1ca6367c71b8d9503720f3471890f71f4a3ed47b38d1a9d3f3d6c74f910b19b605ec73c91eb194e3e9489f901719b61c3c7688d471a96274c1e690091d3243dc1b18d1b1ff23c3c19191b31ea144fe7e88ee1227e3c948a28ee504763df464e90809d3f3a7c7da5067a0ce336c6398dd71ba647a48c88a811d3a47ac71f8ed120323e947da870f19c2421c1b191ab13a606e41e6900921ee38347fc8f871dea0c8c2b884c51dfe39228d5ca811d3a47ac71f8c590da6350c88b8e271fa21f8469f8fe31e8a38dc73f8ddd1b3d47a66ed91d91dc247a2833cf5b0a163d147f68d3f1e5a462c6fb87e120ce05ec71383cd21ea3e9403f8dfea0cf336c8858e9d23d638fc6eb8dd31b16361c6ed91d919423b847da90671c6206e276bcfd5230e45e4825850b1eb63b5c80b910b229e2a046a58d47230e462c6fb8e9d23d638fc76890191f4a3ed4387836319c234748c1857d22b239ac6f38ee32356353467d8f50a357405c6a58d47230e462c6fb8edf1a86445c7dd91ab223e40343f08acd1c4d3b5e6ed916b1f6a3b5c80c4cfb8b7634d479750879a86426c46b81b90c7a389c7c3857112b2454a80cd0171d3a362c6a38d871a963a7e74f9019189241fa840d08119f6421a85dccdb1ec2442c89884931f4e47ac6eb8dd31e1a476477091e91eb632848dc51e9a02e442c74e91eb1c7e362c6a38d431b0e352c5408fd113a606e474c8e311f4a3ed48b58e8f22fa3fb47e091831a2a3c1468e515ba216336c7f38c731886310476f8d4323d638fc62c86d31ba6375c88b8ebd1d8a376c8ad91eb1b423e928adcfb5194e32848b5862122f23d1410c853f1faa34fc8ad91e9236540665408e9d1b16361c74f8b2f1c6241fc80c81b92176053c7138fad1a1534761b185231c1a14540788ff71e723f147138d252235323e80b8cdb1da205ec76291eb1c7e31648bc8fed1faa46a46ee8c8f1b3e3c3c71b8d95079a43dc68d8fa499773fb468a4fe79ec244c42498fa718b2351c6a58fe71faa32ec68e916d202e336c65d8dd31bae38248ec90c31ea247ac71f8d471a86352c6d58cdb206641cc65d8dd31bae38248ec87b71d8a430c7a88c6f18b21b4c898849317d2310c6228e5b2132401c8ce8c9d2102484c8fb901b1e9634fa8fbd0171a863f8c7968edb222e385c7a2519da21647ac71f919d194e460c8fb8fb49b57426c83b8df70d3636ac8c58f2d1fda39fc8a2920f2336376465d8e431981466e78791832212367a8b6cf5b18d245b48c587af1ad131a68199017059a31bc6a1918d18a6351c6a587af1f12) (ReplayFast.packedGroup 6 0x47ac65891b9048a329a671cf7d0a1a338c67b90450c0a3ac27d8cd8d1b1235ec7b68fb11f65421e71a83cd1e7a3db46778d83230645f48dc4cb79b3e2b642cc91e518e240c4770905923823fb48d4505998de405c69c90331ea2374c6eb91eb1b123fb48d48c9723063f6c6e481911f4a3f2e28c8fcaa063405c69c903320e6374c6eb8ddb226236247f691a9192e24ac8c18fdb20624704229913b1f223d44004896b032241627d7d1db1a86445c62c8fe71d123f548378fe31a1a0df47a24edba02e3b6c62c8ec11fce3a247ea91871c2e45e2693d1eb1a4e36847d24d27a02e3d848858e9d23b644c42498fa723d638fc62c8dd71ba6362c6a38d871a963e947da8d2721363a646fb88450c7a462c8c38faf202e336c6a38d4b1a4e37dc8c591871a863cb484d859b071a21140dc91eb1c7e3ed46708fa523b631646e98dd7196e2a0474e8ed10e1e421a65bcddb196e442c8b58fec996f32dc6548fd11dc247646bd8fd4996f3a9c8858cdb18c241cc6e98dd71bb63a3c54091eb1c7e31648988d89196e44e474391591dd63f4477091d91faa3db46c78d9f1e1e37e480e88d5102e3fe42bd8f909f5f3d6c0fb8ca11f5e376c0bd8ed11a3641f47b38d671b3e3a9c8cc8cb718d1349e7b0910b23d638fc7da8ce11f4a44c42498fa71bae374c5f484311f5e3d6c6938f050e1e45647478dda9a4f46448858d272012439c8f58e3f1f6a2fa42188ce11f4a476c6378edb18b22a041b18ff91c1a0c8c77a8f511a5a131477f91e32066476c6588a8117d23a746378c591b12359c75a8f8d03720f345668e491e7a2f0c8908ed91f123b848a4837d1bd635ba8f1d1e3221610c474e91db18b2375c6e98d8b1b0e36346c481b9079a427c79e8e771da23f046ed8a6522d6460c7f691791afe3d3c7ea8d790bba363a8f1cfd11f1a3b846bd91e31faa371a693cf6117d244c42498fa713a60c6c52f8d271ae23ad466a8f5b232241cc8f58e3f1f6a2fa42188ce11f4a3a748ed8c6f2262124c5408e2717863abc685902906463bfc262905f0392406c69b91829a4f442c7b0880f13a647ac71f8fb517d210c47d28e9d2262124c7d38dd71ba6362c6c38d8d1b1241f473b8ed11f82376c5328ca123063d6c54083631c4e1f846938d251786454428c8d7f21c6272c3734faf8f5e476a7c6d03320e62fd45408e9d23b644c42498d8d1b123f447138ee11a4a3e34373862f203533563d791dba02e350c8ed8f2d1fda47ac8dc90731ec2442c89884931f4e33547ad8faf1e9a2a0487f8c9b1d3a47ac6eb8dd319c23e947fd8c73086245ac8ac8ddb1cd639b473b8e931d8a1c3c7be908706c6347474e870f15023b14843836323d638fc6c58d871972456c695909f1ace3b5477a87011c1a367c28a903b1c3d34ae81e870f1d8a06e427c838d13ba18f46958d1b1dea434a68ed1831a3a402470681911ea232b466b4ffba0e63d8480b914f19c244c42498fa719aa3d6c7d78f4d150243fc6a191db1e5a3f8c8c391eb1c7e3164369918d1bae374c6a38d4b17d235a484d8e99239a06e4422838d10fa166c7fd910b23d63e94540852311aa3dbc68e8eeb1c9d3fee8c18cb91ff640f47178ecc9ff7367c38f81031fa23b0475e8ec51ff634fc6ed8cd123a6194c7a84ed5a07a3b546818f9a99ab41cc8859017207a336c89884931f5e3d3474e91db230e47ac71f8c591bae374c6c58d471b0e352c66a8d2303ee32842858fa51cee3a4c6ed8be91efa3b140bd909b1892211431e907f1a36359c7878f6723aa367c7ed91991e763f5266ad1eb237143fe7b0913109263e9c8f590ff202e41cc8c8913109263ebc7a68dd31bae44e46ed8ed102f63b147828e9d23b6461c8f58e3f20323e947da8ce119aa15f48c1908717d20d8c6398d1d2012383477a8bab0322367c7a884c50a323bfc3d890f31efa15c44ac8e1319b631643698d43222e3c3c7128de31fa9384e724863d1c2543fe7ad87992371347674e8dd31bae376c762817b23d63b447d290871a3a350c4e9814510a63f447098e25139e40ba7d7d0172216476c8c38d431e5a47ac7d291b922ee3ebc87f8ea91d663ad47f6857d2306374c6eb91391bb61edc7828da11df23164843836307a6201c7ce90e9201238347fc81911d913e7666d89d310a6367468d8ee11e1e38948a28fd4a1ff442c80b91eb237245dc6a191db1e5a43fc885901723d646e48bb8f051f4a368477c8d4323b63cb48c68dd71ba6351c6a58f9d202e442c8f591b922ee3c147d28d4323b63cb471f8dd71ba644bc6e485191df6367c78d90171a8e352c5d589cf20ba0de453b90c91fee433486e8d631a7a34aa78dcddb22d63fb2897d10b20e6464480b8c7323d646e48bb8f05186233847d28d4323b63cb471f91310926375c6e98d471a9644bc885901723d646e46a191db1e5a375c6e98f1b2216405c0c891eb237245dc7828fa51a8646346a38d871a9636343db90df03223c140788fc52301437e7b78e0d17960d8c86f8df720f636148e64f1b9bb645ac7f6512f8a3235fc897910b22d63fb2897cddb1d8a1edc69b901b20be16646cf8bab139e34247c183790d363adc8668d1d225d3e765f48d69213631248e6838d075a148c7f691391bb61edc7b78ec91b923e7287fd1830afa3fb27d7d0171ec2442c8f591b91d2e350c8ed8f2d2262)) (q (ReplayFast.packedGroup 6 0x335e66d8f0f0fde46cc7ea4fc38ca63f0a72dd10b19b23cd46598e5b0afa317c8ac8c5b1cd639b466b51d7a3b63cd462c86d31a86445c7ea91d71a7e3d128ebccdb1e1a375c6e991d69d7b336c8ed8f351a86316436991171bae374c7608ebd1d8a376c78c914f202e374c6eb8ec51bb63af48ed8f3518b21b4c6a38d431a9644e48478d4d1bee34fc8c58fe31e593c667a291791a7e3f548ebd1d723663c7c78c4fbba29e476c79a8d43222e3eec8f58e3f18b2375c6e98d9f1b8a39d47608ebd1d8a376c8359139195a379c66380c91a263f526e2d1eb1c7e367c6e28dff211e3fd47418e7d1ec241cc8198be92262124c7d391db22223cd46a18c590da6445c6c58d891fda3d148bc8fd51a7e3efc91787e107be345416e900d196231ac8f8841520363c8c5b689751dc23e227facf6120e647ac71f8d9f1b8a3fd46ff913109263e9c8ed91111a023c1476991eb1c7e334c80c8fb49da73b4c77e8a3f102e3d347c88e9d064625ac5e191571ff13b4e7b08c611e0a44c42498fa7222247ac7698fa523723c2c1b18bf514ca460c28c90c520e134068f591b918c237148f58e3f1b3e3a3c6808c6120e647ac71f8d9f1b8a37fc7d28bf506c63a3c89884931bae350c77e8a3f139a205c7a68e111f223a747858bc31c4e274c56691f1200a42f489b8fe49a03340480e506b99b6350c62c86d3222e3d148bc8d3f20d63f527facae51fe940668399131092639dc74890191e9934066808ff4a11f3d848858c6120e62fa489884931f4e476c88891eb22723a1c7d291b918be3a3c8209159230632ac66f81911afe146446a8d091efa29dc6808d63211d37fe80b914f20e631848ed8f3518b21b4c8f591311b16351c6a18d4b1b12426c6fb84f923163cb47f18fed22723a1c6568de71a9a46e47718d3f1bfe3a3c0278c511f223c2c40b8fdc9b8b3d846e98dd71bb6339c3db913109263e9c8ed911123d6362c6a18d891b8a3d848858be922a6374c6eb8ddb23d641547b08ee11ba6375c6ed87b723d638fc6cf913109263e9c8ed91111a8640bc7b09073207a44c42498fa723b6444479a91eb1c7e375c6e98ef5032217e48c1901b1ca232cc7ae90731ec234e46e98dd72262124c7d391db222206448c18e510bf2406c77a8e690216262490d8f7c9cd33d8473587b72262124c7d391db222247ac71f8e6920e6442c69c91310926375c6e98ef5032217e48c1901b22ea39447be8923209d39a67d48fa51f6a1c3c7348eeb04223dbc5f4909b071939a68b19073202e47ac3db91311f4a1c3c7348e6b1a8e352c83190491dee2b7c7c8857b1c1a485428a8bc3219948568f58fa50e1e15c470692151f913d764388f4d1eba3b4466c90191f6940be7d2870f205e3d846e98dd71bb61edc89884931f4e476c8888d891f7e3d848858d7b1ba6375c6ed913109263e9c8888f3523d638fc6a18d891f523e947da870f18a62fa41b18bf51c1a1454863903b1b1e3c3c7ed8cd91cce32fc65d502f9c4205144298383205e34d4648909b071a1a6c70691811b823dd46b050559f4a3d843db913109263e9c8ed91111bae374c6c68d890e1e41541b18bf5231214541c680f11fee431c87b90f91a5e367475b8d1b1f0e36ec3738d7b1afe3dd282ad01718b21b4c6a38d431a96426c6fb81b90c7a462c6ce8f2d1d6e3f8c7f68f871cf6256469f51539ba6375c6ed87b723d638fc6cf913109263e9c8ed91111e6a31646c491531b420d8c5fa8fb52312145407890c720763f1487c9071230641547b0910b1e1e47ac71f8d9f2262124c7d391db22223cd46eb8dd31a8636248c18f7519b2399c6bd8fbf1fda37ac68a8ee1197d41567288cb31cce3fb48bc8ddd20aa3f528a9d1eb1f49371684d88d7037213e41c6863d23123e946e28dc10af631447c391531d6e389a673d1eb19cd388680b8d471a9640247108e9898a7405c6bd8f351a8646346298dd31bae351c6a58d89213637dc422918b239a363c7968fed1fb615f47b251dba0e63d848b190332262124c7d391eb1c7e374c6eb91db18de3b6c6938f4d1f5e44ec5f48c43188a395c00687af1eb60df48038cb71cd647948398f6122c644ec89884931f4e476c76d8d271e9a2fa43d78f5b196e39ac0068e571f5e3b7c6e98dd71e06262c58090f51cfa376c6778eb10fde30b420a8f3d1dfe391469e90bd152a3cfc75b8d9ca1eb3d848ed913b17d244c42498edb06fa350c88b8fa70f5e3d6c7d78b011e8a262c62c86d323d634fc3f08e35079a43d46ff807f1f4947966cf8ad90b324794831904918e241648188adf1dc233148e08c84a27741cc80b903d1f5e44c424991db1db6349c7a691eb1c7e351c6a18d4b1b12426c6fb884523163cb489d910b206634e46a38d4b1bee462c84d884518de375c6e98d8915b231b42cc8d93192e35ec8c18d8f1e1e389451f8f78a277367c5808f6d19de44ec6548d831e1e3fb48c19139205532de8b1903320e6405c7d791310926476c76d8d271e9a31bc8f58e3f1ba6375c5f48e57001a0df48038cb720e6442c8ed8be92262124c76d8d271e9a00347d791eb1b12262c5809087202e41cc88591631a86476c5f48edb2262124c6938f4d200e0df47d78fed2352445c7a28f03001a395c7778edf18b21b4c76e87e1178634fc7c88fb119c6355c4a68af9200637c4730910b18de) (ReplayFast.packedGroup 6 0x44c424991771e9a3e947a88edf1f4e350c6a58df71ad2142c5c7837d1eb647d482586a719ce0d8c67d51479bb645f44998c27228e3b547be4f6f8b763dba735d10b19c23b7c6a38d431a9639ac742915923ea10c46db4d8fa2163b7c62c86d323d6375c6e98d8b1a9636246c78df71ad231847358e871d0a39ec6ed91951fc634fc7d291b900fe317c688900d082a476c72d857d1f8131868858f6118c2352c6c78d691bee44c42498fa720d63d6c8f58fa5237240248b590411c2e44448c18d810a4614646e48cdd11aa3d1c68450099ec2352c6c78d6923d646e489884931f4e41ac7ad8df71f4a0d8c6308dd71ba6376c8048f61221641cc89884931f4e41ac7ad8dd31bae376c67391eb23723e946a58d8f1ad232b416e900d082a476c72d857d19b2381c8bb8f7d1e9a3b543538ef51c4140266f3857d23063f6c8ed8d83001240248748f8119ce368470b85231c423b1c80086a71b923b226f3d14f195a3b7c62c86d31b1636246a68de7171e3b8c8ca8d111a7e3f8a8edcd8923063f6c8ed4c619a96363c6b48edf1a862e3c8fa4d8f9dbe351c6a1918b23ea363c5c78be89b1f350c76f8d47231647d48f58e3f231a362484d84f9108a23c48e68d811b1e3db46cf8c611e1e350c76f91f51d0a47ac8dc8ec1014a44e46744ec1a02e453c8f591b91f4a350c76f91f51d0a3cb47f18cad18b21b4c6eb8dd31b1636246ed8fdb0afa35346f38ec11a7d476e6c18d8e9d833b8c688506b9dbe351c6a18d4b0a1635a48c58b0323e93b7e7b090172262124c7d38c591a8e352c76f8f5b20d6142c6b4918b230e3b047b08cdb23b6374c6eb91eb1e6a44c42498fa71dbe3d6c71f8ec51b3e44f48c18d7f20d6142c5f4909b108a351c6a58d69231646646568e7f243e4512760cfd51d823d8489884931f4e3b7c7ad91db1e6a41ac2858be9213621146a58d691ba6375c8f58d43231a38fc7628d9f227a460c6bf8d471b1237ac1758723239941ae8358ec11ec2326480b8f611a863fb47968d7d23b6374c6eb91eb1e6a44c42498fa71dbe3d6c71f8ec51b3e44f48c18d7f1b1a362400490e71b963e947da8bf51ec532668ed8dd31bae47ac79a913109263e9c76f8f5b1c7e3b146cf913d230635fc6c48deb1ec23fb46be8be92262124c7d38edf1eb6350c17587af1a2941ae7b08d4322f23fb46be91eb1c7e3b146cf913109263e9c8ed91111e6a31647ea906b1d1232647f38d149afb405c6a18d471a9637dc8c58fed1e593b167628f61202e442c6be911720de374c6eb8f451bb644c42498fa71dbe3d6c8ed911123d638fc6a18d8917d2475c7b08be91afa44c42498fa71dbe3d6c8ed91111a8632647f687af1a29475e8eb8ec11af63db40048fed1e5a372c7d28fb512da3a3c4238f9722b2460c65589a717aa3f2a762d0171afa351c6a18d4b1bee462c7f68f2c9e8b35f47b090172262124c7d38edf1eb6476c8888d4318b21b4c6a38d4b22f23d147b09017070a3b1489884931f4e3b7c7ad91db1e6a350c62c8d471a96362466b8fbb1a363d8480b8cdb1f7631648ed8f3519ae3b1489884931f4e3b7c7ad91111a8e350c6a58e991fda3cb46788f61202e352c6a38e9917d20e14762913109263e9c76f8f5b23d636246bd8f6d185a34f46e5910899e33f547728cf123663b8468a92052099346e00488531d4e3fb4796918b1bee346c66591831dde3f546bd8f6c9a3747ac8844f45a22e34fc7538fed1e5a462c6fb8c990f5e412a6becf612262124c7d38edf1eb6476c2858be9213630d46a58d692222350c8c68d470e4635f288bcd431e8a445a884cfa5221247ac71f8fa51f6a346c73b8f6aa21313c48c14dcb9ec2405c6a58d471d322fa489884931f4e3b7c7ad91db2222361c6c68dcb1a6a1ebc8254fbb9ec2405c62c91db1e6a335c1c28ec52262124c7d38edf1eb644448f58e3f1a8e352c6c48fbb1f023a648848be91fda460c7778fd51af63db46168d3d206a39dc7678f6b1f693eee8f591691f493bbe7b08cdb2262124c7d38edf1eb6476c8888f351a863b9467891b31dc234544f2904c9dbf3d8483991632262124c7d391db22223cd476f91eb1c7e31643698dd31bae350c88b8d8b1b123bbc7dd8f0313162a5c75e8e4d1ec2453c80b8ebd1f76262c89884931f4e476c8888f3518b21b4c8f58d8b1a8e350c6a58d891e1a44e47438cad1bce423c6a68fa51dc6426c6fb84f9071a462c7968fe31a7e31446e08db523113c367b08cdb1e1a3eec4c5913109263e9c8ed91111e6a350c8c68c591bae374c6a38d4b22f23ea48168ebd1f76262c6c48d7b16023db47f4909b108940b67ea8e89195e47647f38ee1205a426c6fb8c351ce247327d4d17918b21b4c6a1911723ae3ea47b090171d7a3eec89884931f4e476c8888d471a9636246bd8b011eda00244228c2d2012425c7988e451d3241cc6308e7d1316124c6f98e351e9a2f0c6948e911f22462430288e723f13ea669f8f449c9b376c6738e4d17d23ea47d28fb506c638848c482dd14be1af4078922f1f8a46048c18e5b22f23d1469f8fc31e9a3a5c72b82111d623bfc66b8cd11dc22c047728fd49c9b3d8480b914f19ce44c42498fa722223cd48f58e3f18b21b4c6c58d471a86352c6c4909b20ee37dc27c869b1c9a462c7d28fb51e5a46047f18fed230615f46a68c951a7d))) (q (q (ReplayFast.packedGroup 5 0x7947938f6ca037405c6a18edf1b1e3fb48c289851d4d41ce839903d22163d8489884930c5e406c6dd8cb323d638fc6d08fb51f4e375c6e9843114aa482c8be8e51207a3c1c28c8f9f1f1d39467878e511bb63d6c67e8d609adf47ac6b78fa5202e3d846a58d471a86363c7f68f2d231637dc76f91851d4e44c42498fa71b1a36246c180e51eb634345fa85191a2a148c4a786e71fc2212c12f911aa0e306448388f471bd9360e7b088d501ca3d6a6b7cd8f18b2360c6b74d0da02e350c76f9185130a34326c7d0171b1e3b7c6a1918d18b2351c6a591391ad2462c8c391f51faa426c53d90111b2631f463f8f20a13744e45f4909b0d36178403a91eb1f4a375c6e98d431b1a36247a8916b1972376c8c18d7f0a3213c40518cc323020f5489a51399ec247ac7d28edf2262124c7d38d431bae374c6a38d4b1b1a36242858f5b2272376c67390c7171e405c7b08cdb2262124c7d391eb2372142c7ad8fa51a96351c6a18edf23ea462c6fb836318b2363c80f8fd51cfe32b46e98dd72272376c6738c5f1c7e316c62e8e17229e15f466991831b0a148c79d910b20e6458c73f8c9b1d12422c67391eb1c7e44c42498c451dc2315c0088d631c1a3bf42cf86a71b3e469c7a64c4599b639fc6568c4518863b947d5914522be420279dcf7d1e7604e47148ee11a263c3c6cf90910b3e35dc797514f9ec2405c8a7910b1a96351c6a18edf23ea462c6fb8c591b1e407c7ea8e7f230a3f8c6e98dd72272376c89884931f4e47ac8dc850b1eb6317c7d286d31a9a34fc75f8de705ba3f5c6b6901719b6350c76f91f51c2e352c6a3918b1bee31646c7901f1faa39fc6568f3b027240847148ee11a26460c7498d1f220e45fa749cd8518ad35b67be8e931ad9431e7a88cb923062e3c8fa918b1afe14648388df706f22fd486388aca273442c80b8cdb23d646e462f8d8f1dbe316489c916b1d1e45645c78cdf203e42cc7be4d8fa29e405c76f8d4323d638fc62c86d31bae374c6c78ebb1d86376c8e991eb1b423e928e9cfb522d6474c69f8fe31a1a2e3c8c24d8fa02e3d846c78f512262124c7d391eb1bae374c6a38d4b1f4a32e48c18d831b9245ac6ed8fdb23b613c40048f811d323b1c5f481910a163d6a8b5d10b1ec232e48c191eb23723e947a88f352262124c7d38ca122d63d6c5f488d50322426c34d91809973442c79a91eb237233847a88dd71ba615f465c9147221641cc8a78f61202e47ac8dc8f350afa39ac65c8c652262124c8bb8f4d1ea23b7c7d38d43231a351c825918b23ea2c0c5c788f11eb62fa48db91cd0d4e0c8c67385151edd412e839910b1ec247ac8dc8f350afa) (ReplayFast.packedGroup 4 0x3fb48c24ea79b1e3a9c80b8d8f1dbe350c8bc8d8f1a8626147f68d14a2f33fb48c24c59a02e363c76f8d4318b23a9c7f69179230a3f547968d81130a3452796d1eb1f4a405c7b08d4b1a8e350c6c78fed1e5a462c6fb8edf230a3a9c89884931f4e36346c4901b1a2a3d5c7b090171b1e3fb46a191eb1c7e36847da901b1a2a352c6a38f2d231637dc89884931f4e3b7c8c28c591d4e3b0c0728f5b086231cc6b7918319b245e47ea894f1f6e32348858f61202e352c6a38d431b1e3fb4796918b1bee2fd48f58e3f1b423ed480d8d15129e44c42498fa71dbe46147538ec301ca3d6c6e98dd71ade460c218917d1bb6339c6c68d89109600447f08d3d20e61b9a646cc8d232240f438084c5244e1ec47be4c8d9b3e07946464f579ea203944a78bf51eb60ab47ab8cdc9d87405c8858f611b1e3fb46a191eb1c7e36847da901b1a2a352c6a38f2d231637dc62c91791faa35bc8c1913109263e9c6eb8dd31b12444469a8ec3202e3d846a58d471a86363c7f68f2d231637dc5fa894f2262124c7d3911123d638fc6d08fb51d4e36346c48eeb108e3d6c1b185bb19ba212c0088fe11ac61b9c6d990009d8745f46ed8ec3199234d45fa894f1dbe362c6a18d8906c616ec66e8ce710963cbc80690b722421fcc6888fd299933d6c6648d9f0732)) (q (ReplayFast.packedGroup 3 0x3d446578e891b1e3b7c6a18be918e642240a68fed230a38647954dd7a2163d8480b8c592262124c7d391eb1bae374c6a38d4b1d4e45e46548caf197a3cd48c18fa5237234546ed8ca11eb623548388cc31f8a41da68ad1eb18b245e465e91831d4e3e943e68d152302405c62c9179197a460c68a91eb1d4e32a47d287cd1a6a3ba476f8d431a8e352c1bc8f811e72432c8668e23208e33748b4517999b631648bc8e811d4e34d46c791eb1c7e375c6e98d871b1a3fb46ee8e191b3e476490791450732460c7878dc91b0a345469883791f02433c7548eb51f4a3e0c2cf91689a2b47ac2788fa4a2f3405c6c78edf1a86) (q (ReplayFast.packedGroup 1 0x442c7d24f619ec244c42498fa71bae44447a88c591dbe350c8cb91f4a2173d84885901719b644c42498fa71bae44448f58e3f1b423ed46708e5d18b2) (ReplayFast.packedGroup 0 0xd4b1a8e3d848c58df723d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000080081001000010000000440040000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000080081001000010000000440040000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [9,34,58,90,102,106,136,156,168,175,187,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b45,b51,b53,b68,b78,b84,b87,b93,b117,b121]) rfl
