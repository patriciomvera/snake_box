import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56695539)) (leaf 114912724033613)) (.fork (.fork (leaf 67626206978075) (leaf 112713163448397)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4342039)) (leaf 138004616012003)) (.fork (leaf 448207512287) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 841863304062557166928214507588)) (leaf 52822711)) (.fork (leaf 4292907) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106112023)) (leaf 140204444672231)) (.fork (leaf 4473315) (leaf 1168690358751333830316596068440))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 140204578824415)) (leaf 138005018599603)) (.fork (.fork (leaf 62125695672361) (leaf 585)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4227393) (leaf 70927023808609)) (leaf 1049843277800734667185996464168)) (.fork (leaf 136901614297269) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 76424849481731)) (leaf 4325661)) (.fork (leaf 45636067449) (leaf 54483429))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 123705863938201)) (leaf 72018749874179)) (.fork (leaf 1228113899115955198964373258352) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 92919001391241)) (leaf 58186665)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 732911281978543932467369508872)) (leaf 4489627))) (.fork (.fork (.fork (leaf 455724622579) (leaf 136903762043093)) (leaf 400957104865)) (.fork (leaf 4227417) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 57072417)) (leaf 4587989)) (.fork (leaf 1079557465668652625655670014100) (leaf 52346716252))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 106115557138605)) (leaf 106114751766697)) (.fork (leaf 665) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 99517816152117)) (leaf 48934106603603)) (.fork (leaf 4571529) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 34636696870927)) (leaf 18144022437905)) (.fork (leaf 4424129) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 123705863954585)) (leaf 51944013910)) (.fork (leaf 4588017) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4588021) (leaf 737863646672391243276268879882)) (leaf 57269049)) (.fork (leaf 141303956300021) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 137997233135739)) (leaf 139100905971885)) (.fork (.fork (leaf 4374801) (leaf 132507057823917)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4522401) (leaf 53221707)) (leaf 58383297)) (.fork (leaf 413172409089) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 85222151577731)) (leaf 45501833335)) (.fork (leaf 95115071037453) (leaf 47245819920))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 112707257475149)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4432411) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 55974555)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44535388905489) (leaf 49259331630)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4588005) (leaf 30239724216359)) (leaf 4596271)) (.fork (leaf 583) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 127008828350631)) (leaf 4276521)) (.fork (leaf 693292364427837485998026178580) (leaf 4407751))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 120406926254107)) (leaf 55433817)) (.fork (leaf 132507057627309) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 673482904471784551806394269704)) (leaf 4407703)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 871577492225609516479219892256)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140200686117047)) (leaf 56892171)) (.fork (leaf 58399683) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 56154801)) (leaf 114912455172233)) (.fork (leaf 57105189) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 66528037642313)) (leaf 46440415236)) (.fork (leaf 100615985488007) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 47830836387863)) (leaf 70926889607285)) (.fork (leaf 1168683104938148213610415063128) (leaf 55777923))) (.fork (.fork (.fork (leaf 4456857) (leaf 4358443)) (leaf 85218258313243)) (.fork (leaf 58384761) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4538849)) (leaf 67627683438675)) (.fork (leaf 4374813) (leaf 4587979))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 1158785629363652716749034913876)) (leaf 106115691372703)) (.fork (leaf 55401045) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4292929)) (leaf 141304358772929)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141303419248833)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 54139323) (leaf 42334217674757)) (leaf 445254361817)) (.fork (leaf 58384693) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 688339999733990172990103502854)) (leaf 4309253)) (.fork (leaf 58384725) (leaf 56711925))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 5021876)) (leaf 34637770743823)) (.fork (leaf 138003407855771) (leaf 387130991293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 119311441666247)) (leaf 68725718556749)) (.fork (.fork (leaf 70927023349823) (leaf 390218375877)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 58384681) (leaf 44535522664463)) (leaf 139105067163771)) (.fork (leaf 4211023) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4522453)) (leaf 133605897429091)) (.fork (leaf 136905775308983) (leaf 478410187567))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 18144022454287)) (leaf 4268551)) (.fork (leaf 123709622493385) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC false 2 5 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926620958809)) (leaf 127008023044231)) (.fork (.fork (leaf 453979579121) (leaf 53332287348761)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53332287299657)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70926621089889)) (leaf 43432789811215)) (.fork (leaf 53330676293663) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4260135)) (leaf 1129071441495734758279361364040)) (.fork (leaf 1059748007188411278803332268172) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 708149458509379421723259224078)) (leaf 4489643)) (.fork (leaf 106113677861009) (leaf 4235779))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 56875785)) (leaf 4456943)) (.fork (leaf 55073325) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4243741)) (leaf 629)) (.fork (leaf 53332555767837) (leaf 39192829977))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4571559)) (leaf 4260225)) (.fork (leaf 4227373) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 135805324288227)) (leaf 49305453)) (.fork (.fork (leaf 54663675) (leaf 140200551833759)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4538837) (leaf 469148033815)) (leaf 55958169)) (.fork (leaf 121509793800269) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 109411541508227)) (leaf 136905775440087)) (.fork (leaf 117111747322053) (leaf 58384695))) (.fork (.fork (.fork (leaf 4571523) (leaf 62125695688749)) (leaf 48568083)) (.fork (leaf 4358505) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 441898509007)) (leaf 129208120270947)) (.fork (.fork (leaf 132506789404841) (leaf 50042823)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 577)) (leaf 103915996749877)) (.fork (leaf 4210975) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 66524279136309)) (leaf 4522491)) (.fork (leaf 641) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4309347)) (leaf 110510650499207)) (.fork (leaf 80814775779332) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC false 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4456951)) (leaf 4505993)) (.fork (.fork (leaf 4358513) (leaf 53975463)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 51910827) (leaf 53331750395921)) (leaf 42336097181701)) (.fork (leaf 85214097530891) (leaf 48191205)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 49125207)) (leaf 106114751766673)) (.fork (leaf 35737416622125) (leaf 4571545))) (.fork (.fork (.fork (leaf 4571585) (leaf 53762445)) (leaf 732911280207620468745741565960)) (.fork (leaf 123710025162959) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1049828770395719859609753681960)) (leaf 134702322458677)) (.fork (leaf 464852542219) (leaf 4424141))) (.fork (.fork (.fork (leaf 4587983) (leaf 58384737)) (leaf 871577492225609516479488393296)) (.fork (leaf 140204713140347) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 72019286745091)) (leaf 39035280089091)) (.fork (leaf 29138736029701) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 53565813) (leaf 118207768879239)) (leaf 476799378221)) (.fork (leaf 139103053652125) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC false 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4211043)) (leaf 122606352326811)) (.fork (.fork (leaf 107211712913411) (leaf 1228113899115955198962762645616)) (leaf 55827081))) (.fork (.fork (.fork (leaf 673) (leaf 4555237)) (leaf 673482905652376172523805573128)) (.fork (leaf 123709085556881) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 119311441764563)) (leaf 911196408632676376074215096368)) (.fork (leaf 1247920940039705221736103870584) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 117110136348821)) (leaf 74225826193411)) (.fork (leaf 593) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 417736368909)) (leaf 57645927)) (.fork (.fork (leaf 461496689413) (leaf 109410601984131)) (leaf 53002939))) (.fork (.fork (.fork (leaf 54696447) (leaf 15971647750865510403)) (leaf 1054795642494563965795006758954)) (.fork (leaf 112711552868493) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1257824460501553204927940493436)) (leaf 45631544647683)) (.fork (leaf 443643552467) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53332555702301)) (leaf 4407803)) (.fork (leaf 1267728283084202655529647472768) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 67627683438643)) (leaf 50796579)) (.fork (.fork (leaf 4276503) (leaf 7129)) (leaf 55024167))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4292891)) (leaf 1030033819615609697566438064160)) (.fork (leaf 76425118900227) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66526963769429)) (leaf 127008023060679)) (.fork (leaf 4456839) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 450892194535) (leaf 46173003905)) (leaf 136903762026697)) (.fork (leaf 141302345244833) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 762606125262424593148619816980)) (leaf 58384717)) (.fork (leaf 4587981) (leaf 4522493))) (.fork (.fork (.fork (leaf 57285435) (leaf 112706183602251)) (leaf 911196409186092209084383756336)) (.fork (leaf 46734143692805) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 119311307448473)) (leaf 454248047345)) (.fork (leaf 57613155) (leaf 57826173))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 137997098901595)) (leaf 35737416605713)) (.fork (leaf 72019286728707) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1158785629216065251710269030484)) (leaf 54303183)) (.fork (.fork (leaf 7194383321030331514884) (leaf 56515293)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4506029) (leaf 130306155323469)) (leaf 85214231765019)) (.fork (leaf 631) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 134702859460661)) (leaf 443509318355)) (.fork (leaf 70926889607261) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 53332287234073)) (leaf 970605442699177659059233914888)) (.fork (leaf 70926889525345) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 43891023967)) (leaf 46732801122309)) (.fork (.fork (leaf 141304358985951) (leaf 4456849)) (leaf 51370089))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 123708011454617)) (leaf 4571537)) (.fork (leaf 4522457) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 55630449)) (leaf 58384685)) (.fork (leaf 53823291506) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 29139004465157)) (leaf 41877512257)) (.fork (leaf 56531679) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC false 24 11 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(monoC true 16 7 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 985452865374135659451705769998)) (leaf 645)) (.fork (.fork (leaf 53205321) (leaf 33538661785629)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 985462537371051437238592258062)) (leaf 1109271653573455062324326301760)) (.fork (leaf 140204578824383) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 35738356146207)) (leaf 4530727)) (.fork (leaf 66526426865689) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66524279119897)) (leaf 4522465)) (.fork (leaf 635) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 451026428647)) (leaf 98416693764227)) (.fork (leaf 34636696870935) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1247920940039705221737177874552)) (leaf 56138415)) (.fork (leaf 4555177) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 123709085556937)) (leaf 122608365592731)) (.fork (leaf 120406926319643) (leaf 466194883345))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 52480950366)) (leaf 4506063)) (.fork (leaf 4522421) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 54712833)) (leaf 4538839)) (.fork (.fork (leaf 120407060602907) (leaf 119311441666201)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 625)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588027) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 50064736314)) (leaf 56171187)) (.fork (leaf 4555179) (leaf 4555199))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53025075)) (leaf 455590388467)) (.fork (leaf 6425) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 16084238292916330507)) (leaf 52229017165851)) (.fork (.fork (leaf 4489679) (leaf 56924943)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 649)) (leaf 1153833264669796396540917596242)) (.fork (leaf 473577759523) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 127007486189767)) (leaf 4260161)) (.fork (leaf 4235779) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 47055545)) (leaf 51541311568)) (.fork (leaf 1129071441495703231432567619656) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(limitC h false),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 138004750229731)) (leaf 54494462076)) (.fork (.fork (leaf 4571573) (leaf 85218258296859)) (leaf 172))) (.fork (.fork (.fork (leaf 4506097) (leaf 461630923525)) (leaf 52231030431771)) (.fork (leaf 931005867408065628105368862776) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 57730333745221)) (leaf 639)) (.fork (leaf 48010959) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4571561) (leaf 61027123585063)) (leaf 87421577486363)) (.fork (leaf 52883652708) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 88521223397525)) (leaf 95111849811981)) (.fork (leaf 575) (leaf 4211015))) (.fork (.fork (.fork (leaf 4325659) (leaf 133606435217507)) (leaf 53332287332425)) (.fork (leaf 4497955) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 14844950634499)) (leaf 436126442177)) (.fork (leaf 136904298930329) (leaf 4587993))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 141304224768237)) (leaf 56351433)) (.fork (leaf 4210967) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC false 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 100617327796375)) (leaf 135805189939383)) (.fork (.fork (leaf 136905775554777) (leaf 4407695)) (leaf 4538755))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141304224686305)) (leaf 653)) (.fork (leaf 396393145045) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 35736342749209)) (leaf 4555181)) (.fork (leaf 51132995575877) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 86322064891931)) (leaf 106113677910169)) (.fork (leaf 101716973658265) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1238016210762704572061983604852)) (leaf 132505178546321)) (.fork (.fork (leaf 4522423) (leaf 4555257)) (leaf 681))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4563499)) (leaf 123709890928845)) (.fork (leaf 56908557) (leaf 122609976631495)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 438945358537)) (leaf 4358525)) (.fork (leaf 128106594902153) (leaf 44025258081))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 125909316690019)) (leaf 35736342700049)) (.fork (leaf 4424161) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC false 8 17 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 478275953455)) (leaf 29140078370853)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 473711993635)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 53332287348821)) (leaf 95111044505643)) (.fork (leaf 16079734143533146123) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 140204444672215)) (leaf 136904298930377)) (.fork (leaf 68727060930605) (leaf 4227345))) (.fork (.fork (.fork (leaf 4506083) (leaf 48748329)) (leaf 49682331)) (.fork (leaf 121509793341517) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 26)) (leaf 139103322218701)) (.fork (leaf 48051224604) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 138005018534011)) (leaf 727958917284696619459446849542)) (.fork (leaf 4243835) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4440571)) (leaf 4342043)) (.fork (leaf 4325697) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 110512261243017)) (leaf 70927023808625)) (.fork (leaf 434515632827) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC false 10 5 (by decide))⟩,(monoC false 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 29139004497941)) (leaf 4309361)) (.fork (.fork (leaf 123709622493337) (leaf 66528305913909)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 114912724066501)) (leaf 4473241)) (.fork (leaf 4358441) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 139105067032699)) (leaf 35736342749201)) (.fork (leaf 137997233119323) (leaf 4440451))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 125908377215173)) (leaf 473980461859)) (.fork (leaf 101716973494325) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70927023743041)) (leaf 123705863938193)) (.fork (.fork (leaf 4210971) (leaf 138003542139035)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4563499) (leaf 4342041)) (leaf 250)) (.fork (leaf 655) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4489645)) (leaf 120407194820635)) (.fork (leaf 113809185431687) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 40132468775) (leaf 57629541)) (leaf 97318390243373)) (.fork (leaf 57449295) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53385567)) (leaf 141304358985975)) (.fork (.fork (leaf 4292909) (leaf 931005867666333557036501762104)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 51550335)) (leaf 134705544077493)) (.fork (leaf 141303956250817) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243717)) (leaf 693292364427837485998026178568)) (.fork (leaf 53332689936415) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4366867)) (leaf 67626341195803)) (.fork (leaf 35738356211759) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 39058595863)) (leaf 1247920940039705215139034103928)) (.fork (leaf 53795217) (leaf 475322802985))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 47437449)) (leaf 112713566560333)) (.fork (leaf 48856629288) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 97318390276241)) (leaf 87421443301511)) (.fork (leaf 88521223381137) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4424097) (leaf 132506252353737)) (leaf 141304224751809)) (.fork (leaf 1044890913106887354177939357734) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC false 3 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 72019286777859)) (leaf 5014110)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 87421711769627)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 475054334761) (leaf 53328528744465)) (leaf 70927023743073)) (.fork (leaf 52212482138) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 55237185)) (leaf 87420906365063)) (.fork (leaf 4522451) (leaf 4358465))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 88521357615247)) (leaf 31339772813337)) (.fork (leaf 1163737994057491022556762914902) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 101717107974297)) (leaf 464718308107)) (.fork (.fork (leaf 58203051) (leaf 4407779)) (leaf 4456919))) (.fork (.fork (.fork (leaf 55450203) (leaf 139104664461493)) (leaf 4555235)) (.fork (leaf 101716972740661) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 118209782145159)) (leaf 114912724066449)) (.fork (leaf 127007083520135) (leaf 4227433))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 464584073995)) (leaf 24740957888517)) (.fork (leaf 86322065793051) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 2698708711537573147103288501221146424141955106)) (leaf 457066963705)) (.fork (.fork (leaf 92918464454791) (leaf 657)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 2163392811492445440261135065858036871672676356)) (leaf 30238650343447)) (.fork (leaf 53332287348809) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 45099130993)) (leaf 439079592649)) (.fork (leaf 4374789) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 643)) (leaf 792339655980340863884071403552)) (.fork (leaf 455456154355) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 133605898084451)) (leaf 124808194449539)) (.fork (leaf 4530727) (leaf 43085619283))) (.fork (.fork (.fork (leaf 56367819) (leaf 137996964618331)) (leaf 132506789159081)) (.fork (leaf 130) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 447939044063)) (leaf 822024830477183337389646970892)) (.fork (leaf 4456905) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 70927023824991)) (leaf 54335955)) (.fork (leaf 24740152582149) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 127008962797667)) (leaf 35737416605737)) (.fork (.fork (leaf 130307497500845) (leaf 99517815234611)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 105015642841255)) (leaf 114912858317001)) (.fork (leaf 130303739076653) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 124807791796355)) (leaf 70926620958785)) (.fork (leaf 44) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 43756789853) (leaf 121510330736797)) (leaf 4473301)) (.fork (leaf 91818818592899) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 891386950410734484999266664520)) (leaf 99509627953173)) (.fork (.fork (leaf 444985893593) (leaf 112705378295877)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4489723) (leaf 4571575)) (leaf 95115071070253)) (.fork (leaf 1030033819615609698666218127392) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 50616333)) (leaf 46843117578)) (.fork (leaf 58022805) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 57056031) (leaf 4506057)) (leaf 4325655)) (.fork (leaf 80823433846787) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 141303956250849)) (leaf 62129453998121)) (.fork (.fork (leaf 42334217707533) (leaf 70926889590881)) (leaf 58384727))) (.fork (.fork (.fork (leaf 53598585) (leaf 4424089)) (leaf 4596271)) (.fork (leaf 132505178595533) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 419347178255)) (leaf 1084509830362490931464203714614)) (.fork (leaf 112713566101581) (leaf 53401953))) (.fork (.fork (.fork (leaf 122) (leaf 58039191)) (leaf 139104127393965)) (.fork (leaf 4424149) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 51132727140421)) (leaf 140204578857083)) (.fork (leaf 57662313) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 46734412161093)) (leaf 4227333)) (.fork (leaf 935920755438411884356153589818) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 87421577420827)) (leaf 110512261111943)) (.fork (leaf 4522497) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 58384705)) (leaf 4506089)) (.fork (leaf 940910596906454227163330347068) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 100615985504407)) (leaf 53331750395977)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1105924)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 21442020302851)) (leaf 101717107974313)) (.fork (leaf 68727597867061) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 52642485)) (leaf 58006419)) (.fork (leaf 50601672770) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4538779) (leaf 4473303)) (leaf 4456945)) (.fork (leaf 136905372803273) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 30239321546759)) (leaf 54876693)) (.fork (.fork (leaf 457201197817) (leaf 841863304062557166928214392852)) (leaf 4342113))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 99509359386645)) (leaf 599)) (.fork (leaf 1223161534422098876556561989742) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 970595771292620742025836265480)) (leaf 1158785629363639204299945443412)) (.fork (leaf 31339638497305) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 44964896879) (leaf 47380054034)) (leaf 435857973953)) (.fork (leaf 792339658304644129070137081888) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 127004935774343)) (leaf 53778831)) (.fork (.fork (leaf 469013799703) (leaf 1030033818471898054197563752480)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4292893) (leaf 58219437)) (leaf 55056939)) (.fork (leaf 70926621089897) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 62127843434573)) (leaf 53332555767885)) (.fork (leaf 4407767) (leaf 56498907))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4440525)) (leaf 4301323)) (.fork (leaf 437603017411) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 58384753)) (leaf 53332690001951)) (.fork (leaf 99515801968661) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 72018481422339)) (leaf 671)) (.fork (leaf 95111849844781) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 103915728511021)) (leaf 141304224555201)) (.fork (leaf 4243811) (leaf 4424081))) (.fork (.fork (.fork (leaf 4424177) (leaf 633)) (leaf 141304358985919)) (.fork (leaf 4571527) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 46977351692)) (leaf 66526426767385)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 57432909)) (leaf 4555191))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 454113813233)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 137997098901619) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4358523)) (leaf 57088803)) (.fork (leaf 1049843277800734667185862017064) (leaf 4473289))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4440501)) (leaf 4440493)) (.fork (leaf 4276533) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 85214097530899)) (leaf 4407731)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 52631811)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 136904835915945)) (leaf 841863303177095435342177665044)) (.fork (leaf 53959077) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 61027123585067)) (leaf 4407743)) (.fork (leaf 34638307647527) (leaf 405521064685))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 99509896421429)) (leaf 4309293)) (.fork (leaf 4243763) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53332555735117)) (leaf 4227353)) (.fork (.fork (leaf 51407077454) (leaf 11545744547843)) (leaf 4309291))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 16084304263614980227)) (leaf 103915996995637)) (.fork (leaf 18143888236565) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1163730740281207899548793618518)) (leaf 4407783)) (.fork (leaf 53008689) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4424185) (leaf 443777786579)) (leaf 4227357)) (.fork (leaf 473846227747) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 52451565)) (leaf 98)) (.fork (leaf 136905641205941) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4522395)) (leaf 112707257376845)) (.fork (leaf 123709085196433) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 107212249784323)) (leaf 135802505322675)) (.fork (leaf 132503030833297) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4440533) (leaf 836910939368709853920291733522)) (leaf 119311441764553)) (.fork (leaf 138004481663099) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4391293)) (leaf 4407759)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4260113)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 67627817787491)) (leaf 136905372803301)) (.fork (leaf 437334549187) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 40266702889)) (leaf 1143928535060736335292688089166)) (.fork (leaf 411561599739) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 57793401) (leaf 141304358904033)) (leaf 53582199)) (.fork (leaf 85214231748619) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 95118293082253)) (leaf 47648522262)) (.fork (.fork (leaf 4276505) (leaf 140204577906811)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4571571)) (leaf 452368769771)) (.fork (leaf 83022322917507) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1084509830141125496230477217846)) (leaf 130304007577645)) (.fork (leaf 1005271995260933923337441165334) (leaf 55990941))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4571583)) (leaf 767577834835439091427274276886)) (.fork (leaf 4309265) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53331750363153)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 53330676293661) (leaf 4587999)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 445120127705)) (leaf 48588161060)) (.fork (leaf 70927023611969) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 443375084243)) (leaf 123705863954577)) (.fork (leaf 141304358969569) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4456841)) (leaf 54680061)) (.fork (leaf 35737953558581) (leaf 130305886871629))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4473337)) (leaf 55253571)) (.fork (leaf 4440475) (leaf 53746059))) (.fork (.fork (.fork (leaf 54352341) (leaf 1049843277800703140339202981928)) (leaf 136901614280857)) (.fork (leaf 841863304062539150880236142612) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 141303956299993)) (leaf 469282267927)) (.fork (leaf 464449839883) (leaf 4456897))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 135805726941411)) (leaf 62128917192781)) (.fork (leaf 615) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132506252353741)) (leaf 68726792233005)) (.fork (.fork (leaf 56548065) (leaf 1129071441495734758279226654792)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 92919001325703)) (leaf 127005875314855)) (.fork (leaf 1158785629363652716749034520660) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4588003)) (leaf 4260193)) (.fork (leaf 140204578660475) (leaf 4276579))) (.fork (.fork (.fork (leaf 53926305) (leaf 35736342732825)) (leaf 25839664226311)) (.fork (leaf 48934106505241) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 132506789388489)) (leaf 4587977)) (.fork (.fork (leaf 70926621024345) (leaf 4489665)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 51809779796) (leaf 85221748859011)) (leaf 4325755)) (.fork (leaf 99517816021045) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53286355050)) (leaf 448073278175)) (.fork (leaf 4489725) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 140203907735783)) (leaf 4506085)) (.fork (leaf 69826572574767) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4522393)) (leaf 136905372803303)) (.fork (.fork (leaf 623) (leaf 136904835899561)) (leaf 4571563))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 673482905652448238364382052364)) (leaf 4571547)) (.fork (leaf 62127843385361) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 136904835670185)) (leaf 35737953542169)) (.fork (leaf 112707257344069) (leaf 4243789))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 693292363247137775041065943048)) (leaf 14844816416771)) (.fork (leaf 131407143526567) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 466060649233)) (leaf 4440531)) (.fork (leaf 99509896388629) (leaf 4506087))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 55040553)) (leaf 70926889394241)) (.fork (leaf 4424105) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 46574649350)) (leaf 53330676293649)) (.fork (leaf 4432411) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 55614063) (leaf 34637770743847)) (leaf 673482905652448238364382052360)) (.fork (leaf 51138609226) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 42280214599)) (leaf 99517413531813)) (.fork (.fork (leaf 58384665) (leaf 54499815)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 62126769446957)) (leaf 53942691)) (.fork (leaf 1228113899115946189564484649072) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 391829185223)) (leaf 4440573)) (.fork (leaf 99516339658901) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 48453926946) (leaf 1208304440598833875863278780520)) (leaf 470758843163)) (.fork (leaf 871577492225609516479488393248) (leaf 4506027))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 57809787)) (leaf 137997233119347)) (.fork (.fork (leaf 647) (leaf 4473257)) (leaf 4210983))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 52271319)) (leaf 91819355463811)) (.fork (leaf 30238247673863) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4489713)) (leaf 121510330736837)) (.fork (leaf 439213826761) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 54843921)) (leaf 121510062301261)) (.fork (leaf 54532587) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC false 5 10 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 48934106603545)) (leaf 4506061)) (.fork (.fork (leaf 141304224751841) (leaf 103916265447477)) (leaf 5021748))) (.fork (.fork (.fork (leaf 46708883464) (leaf 140204578889967)) (leaf 4456953)) (.fork (leaf 132506789388457) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 57990033)) (leaf 955748349207967563039883952259)) (.fork (leaf 56187573) (leaf 133))) (.fork (.fork (.fork (leaf 4538769) (leaf 138005287166179)) (leaf 58384669)) (.fork (leaf 68727329169461) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4407723)) (leaf 965653078595662189055595044870)) (.fork (leaf 127008828317795) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 476933612333) (leaf 97318389293101)) (leaf 53331750412365)) (.fork (leaf 47830836371463) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4358445)) (leaf 66527500640329)) (.fork (leaf 129207986053219) (leaf 4522489))) (.fork (.fork (.fork (leaf 57465681) (leaf 437468783299)) (leaf 4325657)) (.fork (leaf 35736342732817) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 26 9 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x313611d81e898972284624c91903d131166028a2516162c1c129817f0d923032623cc2f15362a645498c4715322a4c61e827d169e2d4c6228622988f276c5a88b5704fa188c37180b0988b30ec3718235188726e4620c59713fd30fe48883fc987b30bc1a380b10eda1b8c2cb862313fe2d6411a8c3b931a30ec5308a6311de132c03f84809877300444d80ef0f6601fc4778a67099530766028a2504a605fc3648c12987330d46178c390a3e26e42cb8859016230544ff823500fe30742658a8d16a609f260ec6770a3e26e42cb80b110b2307261ccc2f186a216428f80b115222a5c61bc27d169e188a61ac677185f07e4619c823046a26346188c3314c6299c6174c3398660a9c3998823062e08d44ed807f1646132a619c0ef0902226c6008a6111de2c7458f84cb13b6191418b8732986329945348c2f943630044778c2d8f66226a615c2cb074e1112614c4f70f79309e21d834702121d3c50f85b701a225bc072888c984b10ec5ad8b551849307e45085e112321ef460f4c25947200dc3068c238c462a3413e4c2187fa132a60fc3ad173207a260ec623182a2d644ff84cb046a01fa60dc23700c5305e4c48c16983318fc60bc74b0825305660a8a8d152a09f45a889da982b188c5a78b5704fa2a3c4ed4c1397b22f7c608c42d16061d92607cb05161230362168bd70ec9302e6058ba7119d302e16a8b05119e2f6c2164c099356301e49d8c05944a0cc2601c0c112be219c1c68a4698031afc2d84bff8d9a150a5fec3350a852fee420854297f324fc2a14bf78bf6150a5fac2550a852fce3ad854297e3108c2a14bef8076150a5f6c9ed0a852fae34d854297d308842a14be78a860f9c0d54be58a8625f40d54be38a860a3c0d54be18a861e840d54bdf8a8611ac0d54bdd8a86220c0d54bdb8a8615240d54bd98a8606c40d54bd78a860de40d54bd58a8611043ce4bd38a8602d43ce4bd18a8626fc3ce4bcf8a8619ec3ce4bcd8b5618b25e5c20b0c592f2638a862c978f0f443164bc580b218b25e1ca110c592f063ce86b70a852efe3ce882d0a852ef63ce85010a852eee468879c977307b43ce4bb7875e1e725dac9f70f392ece351879c976320643ce4baf8f521e725d6c6f90f392eae3ce887308cd2ea63ce81a108cd2e9e3ce896d08cd2e963ce827f08cd2e8e3ce879108cd2e863ce845908cd2e7e3ce89dd08cd2e763ce869508cd2e6e3ce82ff08cd2e663ce880b08cd2e5e2a181c501b12e562a1838901b12e4e2a1801f01b12e462a18a4301b12e3e3ce87a506e52e363ce847306e52e2e3ce80df06e52e263ce888b06e52e1e4d0862c970b0b9c3164b838fee18b25c0c4b90c592dfe099862c96fb238c3164b7b8b4218b25bcc3a90c592dde316830b05152dd631684d705152dce31688fb05152dc631685c305152dbe27a80d896db101406c4b6b810603625b4c99301b12d9e32480d896cb1bcc06c4b6390da03625b0c45101b12d7e06c89d110f92d7606c82f510f92d6e06c84c310f92d6606c88eb10f92d5e06c85ad10f92d5606c820d10f92d4e06c83d310f92d4606c805b10f92d3e06c8a1310f92d3606c87ab06e52d2e06c847506e52d2606c80e306e52d1e06c889106e52d16370862c96870d143164b4190ae18b259fc373031a036259ec373129e036259dc3730c16036259cc0ed06e52cde44c8372966b157c1b94b33838e0dca598c38b06e52cbe0108372965b29141b94b2b8dde0dca594c35706e52c9e1b988e700012c961b9820500012c8e1b983cb00012c861b9805100012c7e1b986b500012c761b9832500012c6e4f981aa96331a7c0d54b17852a06aa58ac47103552c4e0d58a570a852c460d586fd0a852c3e1b581aa961b06ac4b98542961706ac1418542961306ac22f8542960f06ac4f28542960b06ac1838542960706ac4088542960306ac412846695ff06ac278846695fb06ac0b1846695f706ac48b846695f3103c1454af78cb20a2a57ac2bd05152bce23384c90f392bc6109846695df06ac09a887c95db06ac2d1887c95d706ac100887c95d328d41454ae782d20a2a572c91f05152b8e2f2828a95c309041454adf8e820a2a56ec40b05152b6e4cc828a95b319441454ad785720a2a56ac7c305152b4e14580710c592b46145897f0c592b3e318828a959b0a2c148862c95970a2c236862c95930a2c2a5862c958f0a2c0d9862c958b0a2c1bd862c95870a2c004862c95830a2c29e862c957f0a2c069862c957b10f41454abb8a5a21f255cc96110f92ade30f887c956b09d443e4ab38f0a21f2558c44d10f92abe061887c955b272443e4aab8d0a21f2554c05510f92a9e193887c954b21f43a380d8954721f404680d8954321f44ce80d8953f195c43e4a9d90fa1f2406c4a9b90fa03fc06c4a9990fa15c406c4a9790fa0e5c06c4a9590fa00a406c4a9390fa28b406c4a9190fa0ce406c4a8f90fa211c06c4a8d90fa145406c4a8b90fa13140004a8990fa23b40004a8790fa16bc0004a8582aa0a2a541c90905152a062e9828a94ff08ac1454a7d8e5a0a2a53dc3f3051529e6000863b10f929de27c800094eb246c0004a738e7a0002538ca27000129be00088c106e529b6000858506e529ae000881306e529a600088f906e5299e00085c106e5299600083e506e5298e000806f06e52986000897b06e5) (q (ReplayFast.packedGroup 6 0x1f8a6ebc2c50dc536665f28d9905a937566548c17109e35e26aec7dd0e3d36ae36b8daa9acb30d46b28c331aba1e3a6e9c27313953746691859f1b9f17e4222849b0dc93736385873a9b9711142cf4d599ab225ba6e4ccd9118935766188d5d06c530c66538c309b8f0e4415d4dc5858a05146e1c0690be537060a28069126d36fe68481169b7b274c50a4dbb9a1207926dcca4d1b6f0ac460ec1651817302c1358c098072302460e82ca9b4f029c4288da7116136d62f68121091a36ce36b87689b6310ec1a382c51b3b36742f94daf8dae0f546d6c5ed0919312e625886f007d36ae12d8076980f0e9c60380a29b5325743f94da78bda24b4246814f0dae368c12d829900ed369629586b89b4727c460c869c9b431e4c4064d9f9372147c24a89371b3b01a444681450f5a14ec22d4d9b88b605140344d9997ba2f9c2168c2b919e3014615859e9ab7356c1254d97969a2e3c5ca8bd30369365607a89689b2725bc6c8c74f01a216dc50f4d8f8f7a14c2605c1ff0262302c2224d8d87de0a5c52c4d7980f2283c6bc87289b17345c2424d898c4a361e4ef82191b0b1b0420a8c349b07286c4774d81974e233a6bfcd21092a1d3c50f85b701a225bc072872b03de16342e884770f5a0da429d879308b620340a283df00d205dc2f989a7058a00dc371843b137204ac2cb8c15122230844ed89ff046a353c14d4d7d916221426bdc52b035935e63ee82f29aef0db446f4d75896a04b26a8cb431aa135ce65381a89ae322340dd87ad10e935a66b48a6111de120461c84950e9e287c2db80d112de03944464d6f96220faa6b6c54116560a1a6b5ca7b19ce0cbc556c175155a091a6b4cc01113603bc61c84950e9e287c2db80d112de03944464d679a62276a6b2c9b90a3e12546b1c74f111a287c07285b712de03426b0cb1d0995357e2cb876d04f935761258d5b943e16dc068896f1ab303944464d379a6e297a6abcd0705322394651814c9a9b0dd46a681a29aab351c46f4c3199a221e2610ca6b184230c26a9cc9105521f1c1ed4c15868e1aac1dd859713721db43718c149aa31a5c0d14d4f96422c9461d4d4d92ba06fa6a5cb43179a11f418287f09a93317c5618a8515d22a842df806d0206081c3dd8c569a8f0db452f4d458fba26ea6a1c391082d350629585549a7f1a5c3f84d3d85e634ee3ee81e69a73079c3ee853e9a6f0db400b4c3d964e2c944ed8a6b152a30c42658c3d07fa305448886e31a6a1aaa621ca8d151e188c4ed86e3188534d64dc85969a6730bc28f8495033d34c64ff8234986b067c45b818f186934be5cf8ba5075a07a448c80f49817233c5d38bdb17c2302c691876516062c246964c0b8dca126c12985f905960e9c6054d2d885a0b546028d2b85960e9a694cd230ec930a65cf8ba51851349e12982cb074e11141e1859f1386233c51e8bdb1a4b126c2fc842c9a4728943644c05980a05fa603cc070135348642c8c34985f02c46174c3391ba30ca68fc6bf1265347604b89a49a3719741604d198f9a124268bc105116534562bd81da9a270e840194d1194661b72687c34310a9343628e818a9a1725343044d0984be1daa683c435015d34164d986729a070b643f54d01895a049267fc3b5008933f64fd86a699f70c5440f4cf989d2055a67bc90d0ba933d6117872e99e70fdc03d4cf181d2225a677c55b038533b61c2801a99d729043744ce986a2218a673c9590c313396136877c982f148c60b4ce38326305a670c953182d337e3088c1699bb099c60b4cdb8ee6305a66ccc17082218b266bcc17012618b25c3cb87182d33562bb8c1699a7075c60b4cd1873a305a667c02f182d333636c8c1699970d0460b4cc990a6305a663c51b182d33160c38c1699870a8460b4c19982e1ebc60c4cc1982e11e460c4cbf982e039c60c4cbd982e225460c4cbb982e156460c4cb9982e070460c4cb7982e0e0c60c4cb5982e006460c4cb3982e28fc60c4cb1982e1b9c60c4caf982e0d3c60c4cad982e218460c4cab982e149c60c4ca9982e1d5c3164ca7982e107c3164ca5930a305a651c637182d328614f8c16993f1afc46d4c9d8d7e165264dc6bf097e0dca64cc3bf1831325e5018c18992b0c6c60c4c93983200d41454ae995d23062648cc190dbe0a2a647c9b51831323633a8c1899170b6c60c4c898fda3062643c4af183132160938c189907236460c4c818b26306263fc1f3183131f61db8c1898f7305c3758c1898f3305c1a98c1898ef219460c4c75983214a460b4c739832256c60b4c71983209bc60b4c6f98321dfc60b4c6d982e112c60c4c6b9832271c60b4c699832282c60b4c6798321dbc1454abd957a3062632cc1904f6305a631c455183131860648c1898bf275460c4c5d8d16306262dc2f9183131664018c1898af1afc0e64c558ce214642ba8749048a22c40a7885111ca10cc03b4c27984e04aa628c7e5053530fe1b68502981330246028a250072160c16582d504a605fc3648c0e98371f1c60c8ae915ca306a61ec347164e2c945908c3d0eda276c2cb8a6b18621aac61f84ca98a72ea446786890a622e945cf8c53180a28946048bab174a094c0bf8c450d920c4c607845305aa0d742c1848704d604c46284c53859600e4135813118530eb461481e898a313dc0f44c4991422e946244c4f84be1dac5c58b8f114d) (ReplayFast.packedGroup 6 0x67c0348db10be604ac1628e5f187a1a444ff893909662c6c07c878e989b310c39580430ce214642ba80910d762d5473e831305ee2ea4614886f007e14c44e98a150e9222c442880a7048a25a4697849b17562fa42e282ef075619e46268e7f1d0a07bc2e88d2f09362d3c6a78b27164a2c0c216888d0bf214444bc819f1b6235fc09586231cbe18f47408691168234fa742c7651a463a142fc8af908593136621872b008619c428c857501221aec5aa8e7d06260bdc5d488cf180a0b2c614886f007e14c44e98a150e9222c442880a7048a25a4697849b174a31343858bab17d2171417783ab1cfe37ec74187649a7f2e345c48d3e9bf72eac6918e850bf210b45828af51bf53a1e5c78b89029e329466f84da9d0b10845c78b891a4620f42fc8703085a324c6b78c7b1932053c65284da9d0734bc24d8ba9119e2e94626870b169e2eac5938b2516062c2421682d5111a17e41d385110eee25e43f185f7033e35fc311863d19da00c2740c7b5127200c273fcc430e56010c33885190aea024435d8b551cfa0c4c17b8ba9185221bc01f853113a628543a488b110a2029c12289691a5e126c5d58be90b8a0bbc1d58b4f171e2e245938b250cfe209c25d842d029e17e46d185111a46342c4bc8765111a067c6bf86230c7a33b45184e7d969e2c1c2168c430e56010c33885190aea024435d8b0b111a1d9473e8d2312d217e424d8d2e9cfb2d545a98b5110020bdc50a83130e922a640cf88b10c4621440538d7e9cf7341c5c78b89026e337c40a4e798c720da272dcb0d16162c1c72d4c2394ca298c35e82cd04862a7a690cd1d0e8930be617827c9acb32440838ad7042d356e590829b0b1a1cac675819f1ab6359448783629c97392c0cf84950a3e34844dc862318662a343c7867d04f934ce0cf8b5b16aa12546998d211845361e0728d869cef2a841034e7597222e5c3f84e7395de2bac57b853909e539c64ff85da9cdf16ec2684e6d89a216ec4044e6b99e6175a734c8011429399e3a488b09ccb2af410d4c07980e0b5272ac6bf03ed35f605387491af9311e34483d50bda123436b876917c629b414d8121033e17446b4872b0b1a029c42888b10e9228544e98313188e39544464e63894631b43354e4799e2391a69fcbc71a7d39865488a97186e04243a78a1f0b6e03444b780e51119397e02384ed02ba30841dd89da98931784243835d018e083c0b982bf005a181446a87e50ed20a6c36b8c49091a14c42f6868907a939760778481113623bc5308c009cb7349c609cc2b1a51303e6078c129cb316341144e57943e1d3a72ac7ad058a394e29d8d9b9b3617ca728ccfd141e2cb42d44c11916a39026eec42d0eca20f46ee4c37868e26e43b686e3186d34ae5c68b89179a19043f84c45961a311469582d4988307bc2e84c43964235a40cf4c1596be2d745ad8b55068e3054621891104fa30843b68c4113b530161298c051a463042727cce702461ed44184d9381ca364a726cd891119392e617851f092a067a724ca7d0c8e20c2723c821186139162318cb912e92ac667b8c9115622aec2d94a77957a29dc2dc4e4199ee32447204e438fbe18cc08d4e41913a321c2d94e3f99d6046a6aecd5d03cd38f667783e29c77339c56c858f02e938e648387a69c6f15746ab4e3584a6198a719c185107625da718cb8917160822717c1851c5b0bbc5298bac9b5f05dc4d34c5186da21da6dcc3131b72083c0b982bf005a181446a8c510ed2314c6d74c2b97ae2f7c5f0842d18560b52715c3d70e6e0bf26bbcd7710ed38a66e9882e9c4f116c2674e25892a34843114d819b022c0c6934e03830a380a6cccbe7119e2f942cf8d990889370622d8dc106c5388e1c880aa9b332f8c6cc8b03160a1d9416a8d231ba30e9c12982ca9b3337446cc4e219932296a626cc4d039538762888e1c9c3f126c2108e1d8bf220f46084d2f9752233c37284450b3e34ba70dc70b047538663a48100983f307c2984e17859a002c5874dff914214c26c0cc13088a0f0c2cf89c31b02233c6ff82d49c2b341c1bb4d798c6a35e2709cd0714b5384651e80b89c1f14ac0dc4e0d89ca1e9a705cc490a6136d66da829a9a3334643aa4e098bda1f2c1134dcb9b96233a703c88d0f5a14ea702c0a3085a30143314d7999ba1b546bc4e0385a6015a700c58b06da02ca6ffca3d17c2126c3b28dfd907a1082609c51104a60b2c37283a709360b5421085f9107a304a6f2cd071bc936262ab8d889b0f06946c34d8591e636126dbcdb7004530266048614986b092c61a4db99b7209e260ecc1d0c95302e60584f69bf70b543f183a70eed37a66f488be9853302c6144d9f938628f416a4d5b83de174423b83690f2620341ef85091ab6367c162872b0b2e163414d8d4f1a6230f26fcc003096a1bfa6fbc29b1beb16343954df399b22f3467188c51aae0b3c6f8c36d0b1537be4178ded896a000a58dcd110db62c6c0ec4db587aa36d26f5c851086537a63b28de7907a1d626f2cafb15fe00126f1c0c51bc3050c1ba4d979a0a365a6adcd5b1869377e1b686869ba32c245ee8be317ce10b43b28dd1119d37763ac89c3117e217a607c511084217e441e8c0e981b126c21085f9107a30326edca07047607a26bccca91af137564c18dd49b9f0db44cd4d279a4e0b545ec8d810b3e373c2164dd98eee))) (q (q (ReplayFast.packedGroup 6 0xe4406e4f9187221b427c7c391098d3e361c884309f170e4450e4f898cd220145784e9d8cd20d6474e4a9f8cd2090c54f4f878cd20d227c2c6690cd93e0e33483ec9f0319a43cb4f7f8cd2197a7bec5c906fa2c3a7bdc5c905f62bc27bcc5c9003a31da7bbc5c911d239da7bac5c91146315a7b9c5c90d5d3dc63c7826305bd3dbe3c7843b09653db63c789b9186539c64ed86910776057272ec9db0d2239c472e4f6b8fba23f45f44f698fba00545d64f678fba261c6614f658fba161c5bc4f638fba09dc5b04f618fba1a0c64d4f5f8fba11ba7aec81719253d6e3928c929eb31c0c6494f578a9e2c3a7aac30918ed3d4e1118ace9ea30fa45674f4f89aa2b3a7a6c13b1ced3d2e2608e769e931ff473b4f478b4e39da7a2c5bf1ced3d0e4928a9e9e8305b454f4f3f89fa2a7a79ec7bf18ad3cee2b58c569e7301b462b4f3782962fa279ac30d17d13cce26c8be89e63223c5d64f2f87ea330a796c8c316f13cae0cd8b609e5318845b04f2792ce2d82792c2a514d93c8e30e8c9a9e43217c4e14f1f940e1cea78ec1cb12d13c6e42880a69e3311dc1b44f17912614ea78ac43b02553c4e06a85bc9bcf379c08981969e231e4c1804c35943e30d2600c4ed180138864888c0187fa3002740cd111d0135e667e8bcb1af1390e6758e429c93339c7244aad99ce2ab2683cd071c413c3e68380049e1b342c3c04d179a2e2812785cd170e113c2668b83c09e0f34440324d019a02125a782cd010fa53c0e67589ae9e03342c1384eff9a1608f277ecce710613bee67685249a1334240124ef999e6235a77bccf30b213bd668d850c9de7341c26d4ef19a361e62777cd0710293bb6683814c9dd7341c1874ee999d6023a773cd09114d3b9668483929dc7342407d4ee19a12073a76fccfd07993b7667e8a0e9db733f41044ed999fa015a76bccfd0b5129b6536847e9dab346c5114ed399e608c2768ccf302b13b3e689884a9d9b346c3144ecb9a36035a764cced14753b1e676834a9d8b342c30d4ec39a2228c2760cceb02353afe67582d09d7b34440ec4ebb9a2215e275ccd11073d3ade68381ae9d6b346c1964eb39a361b12758cc7b10b93abe68b80f29d5b345c2b24eab9a3a0f12754cd1d00993a9e68886da9d4b34440184ea399ce091a750cd170f713a7e673892e9d3b2a8c4344e9b99ce141274ccce70bdd3a5e67381749d2b34043074e939a021dc2748cca900f13a3e67e87109d1b345c0244e8b99ce068a612cc91184935be59e8ce51069359667b8d6494ef33c453b4e7795d239da732ccf11cc938c667e8e30986333c46184c1b99ee306a6d1cd071b45391668d8e4498af319c62b4c93992635ba731cceb1cc53a26683888118ea151a6b5cae71ad5391e5be8e46985330a41ec4e539a2e0c7a6e2c14f125a22c260ac4b50be9309667b8063049216ca73dcca31cf530de6108597186e0b140cf4c2d99e61fa2697ccf309553a1e74383690f2620341ef8177033e269c610859716b62d545488a9704fa34bc3114d939b261cac44681ef0b1a17446168c250f5a08d4095853b182a116c6e2819e984b223461287ad1ca61f42741c8b515ae39026fdc23f056e313269fc4e111621c5c3a44e8581e203e408d4e7f99360e443fd4d618df629541c887dd10fe161c5bc8b3f157e15126c1cd010215299e59f85449cbb191415384811cba299c5318d829cbb358472e4daf8f2620341ef8dae9d0f312431c888c9b1336244464d2386ba114a6c9c88d1b2634ca608c6bb187b02446dcc5751c9b14643388df59bea0fc47264c4982a6397e72f8c491cb636e272fcd99189137d6021872b076637d26b4cd690e561634593829a9873067c58f8c389ad3067c58f8d689beb310c14d4c0f8dca303c24d4c2d9a9e0a6a537ca6f1bea30b2537cb25053534c60cf8b1d1873397424a8c38985b067c58e8d68980330b46004e619afe39842cb4d7f9afe34c45378a631b6135fe5358c2913b536c650d8c3a985330a46d880d9124e0dca6d8cdb110fa213406c4db1800225141b94c29985236c4000860106e536c643e833d01b130a606c816f06e5387656a8cf1157a254463f85b89a5f00dc3b64e7d9a360a12610cd4f046a2c9c59286ab13fe244461089da989b31343ba8c4d18861cac02186710a3215d404886bb16aa39f418982f712d234bc24d8e1d13d630a429889d3142a1d244588851014e07bc2e88b4f1642397461c8d4f046a2c9c592888d0f5a14ec22d8145033e01a424a8db11afe17cc0958623058a397c61e89ff0966174444687ad0a76116c3a78a1f099e310c4838c110f4d2c6e5908e5d187212540cf4c059a26267a608c9c108861e3c3488ae318222942626cb651899387670e8420989b3134621872b008619c428c857501221aec5aa8e7d06260bdc5d48c05185221bc01f853113a628543a488b110a2029c0f789070ba209144b48d2f0cc6126c5d58be90b8a0bbc1d58d4f046a2c9c5928b1b188607bc48385d11a5e126c2108b4f1a9e08d45938b251a4620f42fc821f12f210b433f856f145622343d380a30f5a3a1c29d845b19da02dc33e8145033e01a46d88d7f0be604ac31182c51cbe30f434889ff127212cc3c780f918ba076455b866a96371d945818941066e10b444680a30f4e17e43d68e870a2214ec25d897908b633b405b867d028a) (ReplayFast.packedGroup 6 0x397c7034d31963634c461c8f60a1433b2c6bb8e52a13f3fbc7128f6d169e263c617509d8466243c7b78e5c951737ac73386891b7a0f546c98dad1b553e0653d8a4b15593bfe7098f0f1dfe11841908f8115153bfe7098f0f08c23bfa84dcdd7185d42662ae88f505323b6c6d187e11b2d425e7f78e2518ab2d3c6174df598aa37d2832cff120c94256642900ea127367c6e650919a163ba2847cdc51bd53ae631e8eb8a11b321c760508b990a403a844c191201d3c5e69a8f171b36421c5a78dd6a10f3fc46af508595ee3d3a841c53f1cf941fe7f8907ea10338947f78a8d185d41fe61990791ed941f65328a6920f7286c7fd5079951a375a608ce691822399c78d8d92a0ef27ac57c867f09de3d6463790149927185c64950759506318c79c4e1f8a22387a839cfdf1b2941c66928b091a5141be6058fdca0db35646c84bd39e36417a682cbd31a0941ae8348b0d16162c1c78f8dcd1fd22f6c5f08de8a0d32a6c5868b0b160e3c846cf8bd917be37a2833cff115322a4c8324ebb95d62bb475e87051d7541967b68c33169e375a831caef15d62bdc2795061953238945498b4f1fde30ba82fc1ef1bee174482ecd9d208d416e6108f68a0a341446965059952630bc8278a991fce357c6108db31bae17446ce5057a09e2a647f38f6d1ede375c610904d9b3636cc826505596162c1c829ce351c0a41465eb8d289647397c7038d9b15322a4c69a9045a08a375a72ece5d16461a44355815c96472c7c5918c3aa09f31246d7504d8ba2381a825cb9b17963582824cccd2005411e54c8a93186d41167f88b4f1abd347e10a8d1e95372c2c58385111819410e8218a9b15322a4c7f88dd716b22d5c5a78db11abe359a821ca9b152634d4617904196a62d446b38db09a3f286c0308d1ea07f17746738ae31c8238ac4184dd597863752710c061099623bc4ed83bb1c41300603084cb11de1a440238c00a07b324467b83a30b65380e2758cfd1c0540ee55f87370c4e278281ccc690b761c343585037978212d43cf8a66a06b2afc4d1897113c140ce5ea855112ae02ea818cbd50722111c05d502f98d217241e386b09b932c443ee849f1b9140b65ea87dd0ef202ea815cbc10fba036c5335029957e0a044f0502796220b3c6e45025962202746e45023962219946e44eb1979e07847585021978211a45334e738ea62a0c7394d4d96fa33c46698b43194e339c35484d3115e35341434e33994e33c42758e329be72c443208df297a32d2467482d69a332f4468c501f99f62e2c3b0501d957a33c4390501b957a33c45104d5395ca33dc6a9501999f607aa544cce91512222280bcc9119ee1c7280acc9119ee018a809cc9119ee0f6a808cabd19e22882807cabd19e216e2806cc9119ee085a805cc9119ee16ca804ccef0af934166828b950a99401e67b8b870a69401667a871a9a2b34545df835a9a1f343c5c98436967b339459e8934a007329c67888789ae733c46b95001994e33c44bb4d6d99e2329c6b64fff99e2329c1434ffd99e2329c2a04d51970a339c6a84cff971a33fc5cb87869517341454589e69ff7018426588ef0d563882748c143120a3a427fcc4b50b9e3a427fbc7dd0e523a427fac1511d213c4607086c70831389e00888b90a4139e635088450849300e4fa88ab0caa248c0298c030271361e4468d87037531264468c491cf130d652883631c4e30d26e1ca511e22370a72bca511c4e395a6c2ca5101a236126d0c3631b420f7c2844ff386c630d406885b69baf067c6eb86229c4b38940cf4daf9b5e067a7f8c19f058a0d1a7f7c19f092a147a7f6c27d0f1e18342594c3384fa1e3c3b68c329fd709f4306812a9c230b5470887e29ba3374416a4fe985aa0d341724d23875a00fc3de886e983b0eb41898c1d1a4536261d6803f183a1bd26c7cd8f075936566ca83ac987b0c4c2708c3d13a601726dbc313007e36dc2294e198626121c6914dbd9b7a0c4a608cc1105ee0c4a6dccdb9048a053a726c2271c32393272cc29b0f4e39646c44db3853636cc0904fe7806e188a6f3c42d01461d946f382e49fcb10b405185f90fb137a66f4842c9bfb028c3b28dfd0fb138d671a80a29fc71c5c2704deb80ee37ac6fa4e1b919e386c0f44c09919e1f8c604859e9b9b37344674fe1919e012c0424fdf923207a2605cc0b03d13f7601f84870de9383601f88a110dd397e72f8e0c95e31cdc4ec8af0959f1cdc2e38ace98af1cdc2448c569fb71cdc2014fd98b761a3c5784c778b760e1c63b4fd78b7603dc62b4fd58b76095a7e9c5bb04492eb60a1855317592de60a1849d16f13f460a18a5c9f9f050c3464fcd8286181a7e5c4b50cde047a7e4c4b5037a2eb27e3c4b5022a2de264dc4b50f06326a7e2c4b50bd53f0e25a84389f8312d421f4fbf86da0e045d64a6d86da190c5364fbd86da02fc64d4fbb86da1e8a73bc0cf05e239da7dcc0cf0566315a7dbc0cf04212c3e4d18887161d3ed64d180cb15e13ece4d188ff159d324e4d184dd19253ec64d183989f5f268c11c4fad93461a4a7d5c9a30605330e2a8822d19853ea62a887db16f12d862a8852f16c13e9e2a883fb14d93e962a8819919353e8e2a889d69f4315444f44f9f8aa21f5a7cec55104c13e6e2a8894a97d30e442e28be89f330e44253811e9f2f0e443c68b609f2b0e443d88a6c9f27)) (q (ReplayFast.packedGroup 6 0x190466990da9a972c9c5928b8d171212dc6a58fc11e4d31ee5d48dcb181e27ac6cc8d0b18422e3c5c4908720ba444462c84b7025e31ec6438c25158e2b947a28c091a1a1dec5a189c50d2e43b486580b317a637c46d14c7b98b2310c72f8e3903de3c6c73390fd21b2432a88ecba91b96303c6cc8e5b1a16308488e8ac915a22b5c5728add18121a5c5e38c7b223644648434c7b989236bc6078c21175644446cd8da11c0e17440f78f1b1cce36f463d90ad222944765d48dcb181e27ac88e8d0d222e40546378af91eb144765d48dcb181e27ac6cc8e5b184244741b390f5189236bc51c8c0f13d6314c1ea8c21164e2c9478d8e671b7a432c2b7901518de31b46428c87222236848738f2903fa2b347f650f583de17447038d9b210e444462c8c87202a2c5c5428f44a23b2eac5d48dcb1ba22c0c6948c491b5e303c4f58d9918a60f546858c21164e2e3c5928b89223a43d46248daf1472314c1ea8c0f13d630845938b250ade40546368c85190e44446cd8da11c0e17440f790e71e5207f486c8feca1eb432c30984b720ba3e5c87a8d9b07560f746438e071b4640542e88d1d03de3c1c78d81f51cce371441f8fe2a23b2ea46e58c0f13d6366472d8c211b7a399c78d81ef0ba2381c6cd8ff1210e41740fe8f6f190e316480a8b17150a3d1288dc617221144666248dc298f737445818d2918f6325460387c119a6075485051179752372c6248daf181e366472d8c210ade445c6248daf13d6308488c8d9b1c0e17440f78f1b1cce36f486584b72212357c7f38e831b854466610908718b22a147a25117a222366c70385d103de3c6c7338dbd222b432c889c613096e43d2888cc211fe241740fe8f6e9933112464c8f58a21f321c68590c521822e3c5c48b03184a2b948868dd9016635146f8871f1b463c1c6e2882b056a3812886d0c521822b946ec8b4321d9442e25b905d1b361a241ea8dad20b22e446de8e671e3607bc2e88e06a21331645428f44a20f2be47ac510598da3d12881d01515ba381c6e051019ba60e6c87450ff97c62f746e890f7a1ee34b282ecc2121f634d286fc1fd1c0e434c86f50fda1fa2d6c82e8dbca1fb308469a8e071b3643ee6eb8a8d210d43e67028e3521ef2c0c69450f594723fb47b78a8d1fcd437e6108f6f1abe316486cca85138a3d12566c0bd1e8a2b347ac50f395ae22d480950f19a523492871cc4320be364c6858b8f171203e45148bd3187a368c6278dc70755433e5aa8aa1219e438c17190f120e643cc6cd50e3a19e2d545508c4318422ea48718c491b5e2d3c5aa8ff11b363f9c54c8e070ba207bc78d8e6721b236f2871cf152062438c8398a7f21bd438e71c8c39164607bc6cd8f1b186e399c6de8e0b1b96303c39190e321c9439e78d8dad1a162eac5c78b891bbe37c46d18dc50ada22946d590e7180d43ce5aa8e5b1c0e17440f78f1b1cce43646de50f198423fc461b8f6f208e41cc58d8c431752372c60789eb21e23c6c73390d91b7943c60f785d11c72381c7418e56a1d743bc8238c4316362e2c5c78b891b7a2f4c7338da31e3623240f78dd30ba238e47038add1b82134c87550ef974a2e7c86650ed971a2e245e387f0a1d71aa476d50e997162e2476f84b11dad439e5c58b890d5222bc76f50e594fe2ab2871cb1b15b2395a870cde31ffd3036288856f066e303286fcba91b96303c3918ae31d4543765d48dcb181e1c8c5718ea2a1b734b4603873f19b607546e4853f1d9543665d28b9f1816363a86bcba5173e302c6c750d59b7a35f66be81eea1a7366c7f85031964e353c5908c019ce229945348a6b18012dde62d90c2a1a33fc47038d9aa19f2d8c5b287750cfa02dc8398b1b16aa396c86790d1219636f47338f1b03de17447038aa11b3630dc7f88f151752372c60787231a9e2c9c54a8e7116ee395a771cc0b1a4543465d48dcb181e1c8c3728e5b16aa314c5508d0b17562c9c5c78b891a9e265407c8a29010e2fd460390d11b46337c4648ee31fc6399c78d8deb03de38c42e88e071b363fc461b8f15152a39c4285814714fe40c2868cba91b9603e4607872316aa314c1ea8aa116362c9c6a78dc51e3607bc2e88e071b363fc461b8f15152a39c45bb8e56a06340c47264bf596aa2e945c78b89173e2c145848c0b20a6363c5e98c3d17ea368a867ce5b16aa30845d28b9f1ede3fc46cd8e070ba207bc78d8e671b7a43366058d8ea1972e948374e319ba63f0c5c58b89164238c464fced705ba327a818d031181143266cd8c419e3631047034bd398a60f546218db91b8a2f4c6de4bf599be3b8a818c4a915ce3a7a5bbcad902463a62626cad902463a7a839d0c5174a2e7c8394ee38756371c08c8fd11be2128466b8b27199e3b8c16488bd189a178c8138b7720613b8e6678ee31cfa2fd42f18c4ca18f43145d28fdf1c1943166218e691822399c5e94fa99f522afc5e085510c5e299a861c5391e7140c66618c692061430678e8ba51752386a85fcf03217b3f5440450bb979601d47fc4ee3971e2e2c77150b996b22d5c7b050b79732363a85ace5b0bc142ce5708ae518723702858c31908023c1a841ccdb0c8224846e49082a15f286c0308c291f4942b633f856f1eb142ae6698ffca153421c4e08f6ea14f2d4c5a88c9aa0833dbc8208c32a14b2a4c54c8dd7185d428e1d1900c9873) (ReplayFast.packedGroup 6 0x397c5fa8939218d37ee0f785d11c0e366a620d07321de357c7338c4097eb3c6c733868907aa36b468187f512aa0e9482c8dbd17222e4c78385b51c6209445454b0f984230348438d9b1cb636647038c390ba207bc78d8e671b7a2c3c49c90ca961f314c1ea8dad1a06342c5938b250fea25547938e3104a236aa606cd0b218a310c6108ba517522e7c5b28b63181a396c6e58b0f0dca43bc6058d5f1cce3c6c0f785d11c72381c3ba867d1b36348c7f88f6f01f228a40438bf4961f2d945aa8c4318422c3c5d48dcb1cb62d5478d8e671b7a3c6c7338b5518a60f546d68b651a06342c6108bab171e2e241288939021a36ac8658e0913821dd47188c39119216d46cd8da31fe237147b782b5107e301c6fd8fe2961f07bc2e88e391c0e1dd433e8d9b1fe22c3c7b74c0d988630347058b5518423c6c7338dbd16461dd449c90c6981b07bc71c87751272431a587cba91b96396c6818d0b17562e2c5c78b8902f6094449c8c092196357c5458e3111921bfc6d18db9056a20fc6038c3d199e0c8c1cd8ed71c8a3b2c17988bd19b63daa720d0cf218a30845d28ba9173e41cc8778c0b1b96357c6078e671e3607bc2e88e071b363fc48438f15206239044e089391a45327e5b48b6d1e3636b46818b8b171a2e245908251127204346d590cb1c123e764708f0502f209347ce8ddf193e3b6a876cdc11d0f32148084dfb9bf60ee47834a7993d61c8c5718a7f1dfa2ae453c900b1f02437e6368f389c8327ac3918ae318423fc461b8f6f1c822ae453f8efca19f433c86f8e8721da436c78a8ff11b36381c2e881ef1e36399c82390ed151a3c547f38b5b1526435c6de50db9756431486090db1b3e30845d4903115c629f469587230e32285c60790e31f5a372c6cd8ff120ba2c3c7b788e1218e303480a8c6d138a3dda587cfad152631646438f77202a309458b8b0e9cf72ea45d590c52182367c6cd90e313d639ec60d901518122b4456e8da119a227f48704e7b975643148608d9f1b36438c63690d89a97368c6869108a1db433c74390df21b6411c5d590c52182367c61090871b36438c3918a391fd643b48184c199dd230647654d5f9cb636646de50ed95c629fc7515047989236ba743ce87208e366c0f785d11c0d3a1e86790df1a1630845c78b891e36399c74390471b3630e486f8bab218a430486790db1b3e366c87190ed206231243918d5f1a562b646e14d5fa1be2eac86290c1219e436c6cf8d9b21c63c6c87690311c16366462983d51b5a2ea46e587231842357c6a590cb1cf636ac79490269d0f1a2487e8e8707aa397c5528a931cb6413c6d68a3920b22d9c5b6859d0fea3fb486380f9132a28a45e98dab1fc6313c04586531c6234ec2ef8da29d0f3c6c7338bab218a430486790df21b6367c8238d9b21c61c8c6108dbd16b63a1c6248daf14722b1c6248daf1756431486090cf21be436c6cf8d9b21c61c8c5468fe71e2a40c46958ad91b852b1e6af8feb1fce40c454a8ac7042a29ec6268dc2a1c315cc87050279d3231246d78fe70246370a794cc491b5e28e462983d51cce342c6108b8f17122d9c5b6859d1fda03e45148dc51fc6313c04586531c6234ec2ef8da294f329e45938b21152a07c47104e7b989236bc51c8c5307aa30845d58b27164a26542b6864d1fda3714603859d1cf637c47944d4b9d3231246d787f51fce048c6e150eda19e31246d78a391e2a3fac5468fe70b3a1fd47b890cb18b24362564c513072a22a48294ac79b36438c39181f11d3143865c58b8921c23b7a74dc7131d5d3a6674c8ac71d35438e86290c11752303c8348dcb1c0e382c2e881ef1e36399c6de8bdd17c6387a823cbab218a430486790df21b6367c6858c4318422ea48238ff1210e417478a8b5b16d62d9c5b6903114fa438c867905d16b6314c1ea90df1fe23c548188b6d16ce3084843904721b6342c6218b1b17562ea45c78b890e4634ac5648adf15ce43b486c89c518ea31946308c591ede167461c8e5f1c7237040f78f1b1cce371487e8e0b1b96352c73d8da3180e19044148f591a59438e2888c0f1b96382c6de8e671e3607bc71c859d0fea3dbc8638c591452021c8718c3d1c6a34346278ccf1eee1d0c50b8e0f1a562b445739007064637626a5cf1b1cce33441ea8dad1a1612841d58da51b8e3ba462789fd1a9543b65ad8c5307aa310c6108bab17522e3c5c490ed1c16432c6e58c090fea23845e38e391ede07bc884911b1e3634343bd8d2d1b8a338c48e9026a1db2d6c6218c2117562ea45c78b891b7a399c78d81ef1c7216743fa8f6f218e442488d8dcb181234343bd8d2d178e2f4c6718167204f368c6f89026a1b743146218c21174a2ea45cf8b0d20e643bc6058d991b9636f46078e670e463c6c0f785d11c0e366c7f8908720ba3c548188d2b15c638e42ce8f6f18b21fd486c8d229a5729f475150dfa19e43145d28ba9173e41cc72d8d991b96303c8778c0b1b7a399c78d81ef0ba2381c6cd905d096e437c6914fc196863c6c7338c5307aa36b46858b27171e2c945c486411b46232425083ab1f822d846e38d2b16ce2db42698c4f1a9736ac1998fe298f7396c6cc8ba91b962eac6968dd1185634a463d8d9b1c0e17440f78f1b1cce36f46248c0f13d6314c1ea8d0b190e30945728add181236845e68d4b219603e40438dc5180e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc48438c370cfa353a86ed0ef208e40c453f8e5f21ba41ca72fcc431842397c71c8b2303de3c6c7338dbd16aa43f2823d04714723c547f58ff116aa2d3c6cd8fe715322c9a88ecc5921b1442e7ff8e0b9bc63a3a78ccc5b193f2a0c86150cf833a398a6a7cf6f21ff3a645598e62981b310c6068a9321fe353c8778d7d181a2a8482e8d9b219e43bc78d8e671abe41ca867c1ef0ba2381a6becb5b025e35f26a7d0ff181a2a8454990c518862e945cf90ef1882302c6cd905d1a9e433c6914b279b7a381c7338b270ba1353e5ad87f51afb36f46be8e38964f3c6c0f750cfa19e30345478b271a9e3fc478a89391ce143fe6068aa115d2433c8628ba517522e7c87f8afb160241cc6208c0b1b96366c607905d13d6327c88884b718b2321c6918f5503122b0c80a4c9f9882366c7f88f15181a2a8482e8ba920e6372c60790ef1abe2e946058a8f1526433c8628b271a9e2e7c73882511516327c6818d0b16423c6264fcc9f1a453c660868e4ca1ff43fc0f785d11e3230345498e0b1b2636f4867910b223a431c0c48c39175643148608d9f1542340c2bf8e4d1b9e366c87189eb21b231b480a8ad71b85373e6858b8b171a41748888b6716da2da45148f05187a09346e78c4ea1ff30345498e0b219e442c88e90c703121a241ea8c39175643148608d9f1a06342c78d8e671b7a2e445ee8be321fe387c4f590d9171e2e246368c61202a44346e2511d9c1630e46068aa1223a357c63d8e6721924442885ce0b0d120f5461c8bab218a43046cf8c0d15422a4c8678d03096e442c889905d1b36438c70389eb0ba207bc78d8e671b7a2e4c5ee8be321fe443c694911b1a49382e61c8c0d15422eac5d48e0b1b32372c88e8c0f18f634b48888d9b1c0e17440f791132196436478d8c5307aa2a846308fc11b89444e8239113184130e66068a8f219e2c9c6a78c39182635740f785d121a639c47ce8c0d152630e460990cf1aba364c6de8aa103de17448698cf715162a3c6a78b271ce2340c685810d1c9a2c8482e8e071b353e7649c90c696432e2c5c68b8916422db45b48f9c99ef303454790cf164e353c1288e70a1a73c5470390d29abb1a241ea8bab218a43046cf8a8d151e2a4c6859047164e353c78d8e671b7a2d6c5c88b9317ba2f8c7f38e1f1e2a39c41288d5d218e327e0c480ad2209357653e8d03171e07248828f451a3a31847838d5d1b4d304e61c8c0d15422a3c54990cf1a06342c5c58b2717522e346a78dcb1abe303c733872302923c6c0f785d11c0e366c7f8905d1e2a304c5b68b691ce22b8c53e8251151643b43ff8d431e0a39344a48efca1db2c6c5c58b891db63b5c4fe8d1321d930e660690cf1752382c6cc8dcb18a6303c1ea8dad1872432c4948189015a44148188f151fe2366c70385d1193e30345d48e0b1b96303c8678c3921960624056910520623c547f88c4919ee2a846818d0b1cf63bec7188110993f36ac0f7510593d62b8c53e9105202930e67058c0d154230e47058d9918a60f546d68ba91b96303c6068a8d219e340c685904714722e3c5c48f1b1cce327c6cc8c5307aa36b45d48dcb181e05246248c0d15422a3454790cf1a06342c8238b8b164e2c945c48d4f11c241747f38f271e2a374c7388ae304a236ac76d8ed713fa344c7434c9f98263f9c5b38b6d193e2da45b68b671e36399c7058d9918a60f548678d031a16411c51c8b8b171a3dc412890ce9ee340c47b8838f1fc6313c0458c151e0a077c7044c9f9b5638c4464808b189e3f8c64f90311ee220fc6a58dc4987307bc2e88e071b363fc482e88e11825327e7058d9918a60f548678d0b193d3686686855d1e8a31846e24c139752372c60789eb175637445478c21164e353c78a8f6f1ce231646438ae314fa3d1480a8c25162e304a743ce871b41303661c8c0ca1d704bc82c4c0d9842421c6208d9a9873433c8628c43174a2ea45cf8b5516ca30e4586907321de302c6de8dcb1cce303c78d89eb03de17447038d9b1fe23c54606844305c602dc6918e39125206248758a8a98732d546218c211872382c6fd8c391c162eac86290c11b3e2d945a78b55219e340c720844305c6431c494818921d2314c1ea8dad1a1643148608bab171e2e24622906920ae27ac64380f9202a44345e950e99b7a2a2c7338f1b03de17448748e071b3537ee6fd8c0d016e38e459190d4a1d3062478d81ef0ba243a460789eb1c0e366c87550e99a1643148608c21171e2e247f890eb1ede27ac07c80870a222f4c71a8da31192374c87485f707363762886d10d1c0338046d14c3996aa314c1ea8dad16ca433c6858c4318422eac5d48b8f1712396c6e58c391752372c60789eb16ca2d3c5aa90cf18422c6c720844305c62c3c0f785d11c0e366c7f88c371ede3a0c72b4c399bf6303422182e3016e38e461c81ef1b363c6c7f88e671ede36f4865892901f2021c6d58dc5180e17dc6d18c0922022322587cba91b96303c4f58e5b18a60f546d68c491e36399c6de90cb125206246d590eb03122ea46e58c0f13d6411c6108b0f181e27ac643901515ae370a587cf6f1fce43cc6e150eb99ee342c6108ff11ede321c07c90eb202937ee78a8ff11b362d545a78c491b5e3f9c54c8e070ba207bc78d8e6721de36f2606cc21219e39048188c0d210e37ec5878e0b181a342c78d8e6721fa) (ReplayFast.packedGroup 6 0x386c6e691229f1b3e347118bd0a1d702dc87551399d8226047814d5f9cd2357c7ce4c538746314c81e4b6799460a647748b6713f241646cb8b651b45429617181fd214944de58690691bfa44047f451359b2e3baa899cd0b1cce0f54199856d1fc637144fc8ca31dd13d767088e090d7a3e1c7ae51318cfa16748524d678d120f546d690431b7a2d745af8db120fa44bc6d985d0a0fb41f45358d66a087410c6cd8e071b661742897cd3522522a4c5468e071b7a366c5ad8dd6a25b2b54808512b95aa2eaa73dcde91cf537f62888b0b160e37f45eb8fe4a25344a46de8a991c0e366c822512996aa3674843512798b6322c7608f89084d376e89290a516b22d5c6ed512596a62d446edd07d18753c7e78e8f1f1bb6448e5cc8d94a24301d46d14ee791a610a420e8ee71dee3f34206511f98b61c6450b805f1f563dd47ea8d229f072b5c35e87191f063eb481e8a88959b2f347965045a08a34d2873cc8b18b6298410f81491e063b0470e898115123ed4480506ba0d241ac880cba7220143d65cf8dbd1ac634ca88bc1851ed142b656c8a7b0246158477e507395b229ec839511595f62c047bc51199686134c3548d379a6e3a2a563cc8106be3c0a794cccd1e51349e60785110786372c6938f2117b62f845848de8a09f28bc6b68d7b1fe936062888d80954b2b5464590889e533ca48245027a0063ca616e8ffc97a334bc61680a517a142661e49098a1c33b0478189811511348e6459011115a390a60dccf91b7a342c60d8d0b19f2304407c883f1a4630f401587e11dbd306e6dc8eed1b4632c46cb88d318592fd664085331e0540fe09188b5207d342677288851a1142fe44e8533190e42fc80551019746386c78e4e6d990a2b5470e8e6d20793a465e586351d212c3e6fb90e9a1d23db25eaca8d1bee37ea816cc6920592f3e5e78bd51e5d29e65e38a78a0db41b47e050d59ac63f025e9cd3521d341b47f74e41921e30c26fdcd631c49352e6ac8ff2982b0d9479c4f7197822ef47b24e8794363882592c58f1df938c663e903c9cf73fa46ed4cf782923ce48088cf91a263b727cece0d0bc23f7c5cc8d229abb38746c34c1395f62c047aa4fc19fde30ba629c705201941f683e8d669dc737dc7308e5d1a6a35646c88fee9cbb41f472e4b9f9ac641825d2cdf71ab143168628ba5173e3b8a865cced188141d60099074a21f3824889c7e71d2d43261748f4498f70d9470a510d9f8e40de55f9036971320847ff4b8f884e250c85e8faf1d5d313e6e28f1a9b87322c570842b2021438e645900e9b9f2b840509010975732343b190109873021c7604b2798be14e47f5cc571e9542f628983951c2d29e60a385731ca543762898b21879e3aba876c2e11ca53d763f387131d2539de5428ad7202a404c6378c6d020e39dc7a38e1715f23d727a4cfad1e91324e30b8a8518de31b46498f489df7321c80550db8ef631847bb4d379a6e400a5c6c2a30e2602a47494a7383a2210c70b50519ba20cdc2b790509a572b746428c24a18f37440b3808921ed35266e8864f0bc643da5c5c2a31d4940c62d28ed6a1a72f1472fccdb1b912c6e3f38e9e9eb319fc57c8a2b1eb1303649c8c4c9afb35f46e84f59992a3d626bec2b7047e43da86bd0d71ae143f654290fca08f374420484fb21ed310e53f82511d4544466aa8ffea0bb05ec62650d79c3a3702877cad920e7048c77e4ba99cc633a477b4c4198822ea483990ef1526435c5508d9b20ba444462190471afa3164606821f211941ce6078dcb20e544468778aa1208e44446208d9a984302240b3832321f143be8778c21210e31046cd50efa1de41ca61bc1411f5a196c7618ea70c7a19fc70b50efa1de2ea46e58d5f181e399c78d81ef0ba2381c6cd8c37208e2c6c7038c2105c6366c7f88f6f13d602dc72f8e831cad353e56b8c872029411e8778c211752411c5498d4f16b636f47338f1b03de17448698e072062366c7f88b8b0fea16747b78d491272431c6e58c0f039244226a4d047152643bc6a78b5b1b7a399c78d81ef0ba2434c8188c211c0e366c7f88b8b0b3a3dbc62c87f5150a303458d8ba91a92303c6e590c7138a3ddc50b8d2b15b2395a6a4ca91151e1c8c10f8d2b1d32398c6a48a729717353c8238a9321de2d6c6de8e671e3607bc2e88e071b363fc455090d320622da45b68a85181a30845c58b8d1cbe436c5718d03127204341288e4d15163c140bc824d1f3e377c77d8e671e3607bc2e88e07150a2ea447090c71b96303c0a490ed21fa37d277dcefb1ede2c8462c8c8707923b046dc875f0ef63dda87ecc610ef63d126a7d047151a308469a8d4f1bad39262c78e4894e729cc10a4d4f9882366a709c4bb1c25411e8779047206230846a790fd21de411c8188d4f127231045718a7f208e30346108ba91b363fc48438c3721ba366c53c8c36a1bb303c6e590c713823dbc86e8c8715722acc80590bd1cc5437677e903f00be2ad47ea8e62a1fb397c87e893914fe30346108ba90eea19f48638dcb1abe303c733821f1e3607bc2e88e071b363fc461b8f6f152a2a5c86e50fda10e31046cd50dd9cc6067410a8c5b14963ce26a7d0ef208e40c46a790dc96472bb45758ebc9a9f353c6af90729a9f399c78d81ef0ba2353c83950ff8e46087c87f4d4f981a30845d48dcb181e1c8c10f8e071b36)) (q (ReplayFast.packedGroup 6 0x2f5478d8d671ccd45865488e670d120f546d68db30ba244bc72e8e071b362a8483f8ad90c8e3faa621c53918863f5c02f4feb98be2a147f58ea3142e3dd43dd8f769fd7317c54281c914963faa8aad1551e36399c6b3915522c23c6c7338e6920d641a45b35161a2aa3c6c733868907aa36b46d985d11cd236f45aa8ddd185e381c6cd8dd722c23c6c7338dbd0d120f546d68db30ba2381c6998e571e36399c531868907aa36b46d985d1225e397454190f515b2458c78d87191cce36f47338e691bba3ed28b1cfb11c9e38e44aa8d5ea2c33c6c7338dbd16aa30bc2e88e071b36375c699907f1cae298c78d8e670ba244bc72e90ad1f121af28afcfa91fe92d9e7338e691e3a36545cc8b9b1c35456e54191131c1204740ad8ad919422c346d6910f22b645746e288e50532262c76d844f05e636947af8d3b16ce32e4776515d9506318c7da8f3ca2b72a0c5258ced1d4545666688ca71af6369466190011dd2207481951578e322c347da4d939c6243828a3ce1d21c1385e19b856f1c2d45568aa8a6f1ad23ecc83e8db1228e298c72e8a6f1ad23ecc83e8db11bee41b46c98b9f1b7a30ec33e8e59223e352c7e68f1ea2ab37dc86e515383ba402a701c44f1db2380c8a8c02b1e61453e49c8e9ea29b37b47198d6d00563f228a1cdf721b9379e55c8dfaa1bb35646c24df599fa1c6450b8fad1d0237d47748ced0d4a38c46c34e819506004c6318f74a2272b6408691129c5338a476d4c239c66312a78fcb9f1e3e2a0c38c8a171f5a3dd46368faf18453c7e7d88e251ab236427d8c48320e53ebe56c88b51f9f120c8054fcd921e334456c8ca1150633e45258539002637d46dc898b19da3a8c38c8fad1c62361c352817d1dd205c41948d3b1f9a3f3c7769005196230b288fce2b1c4a35646c84e2b990a2b6445a8483201638ac8394fb39bee2f4a8a3d1471bee45145cf8df721d2298c72e8a6f1ad241f461d8fb31bee447c6ac8d90a23f396c7128fc11916364c6de8c1115b2316c5418a61215a1584091903f0d7a1c6450b805f1f6e447c72c8f851f0e3eac7d78fb11eea3f5404a8a8b202233e43dd8a4b055e1e2c0098e4322723c0c78f8d131b72342c80c8ab71316329474a8e4d0a161dd47288f9d05e63a040438d3b1d9e3bb486e839519c6337c6f34fb39f66450c6c84fb39b2636f462d8df7150638947e08d4b215a158481f8cd7168a329c50b805f1cb23dd47ea8b7b199a14e40098bf5151636e46c384eb194a05f45e790489f032a0c6338a63055e3e0438c90351f65452e29c8c56a28f37dc6ac8d849eff3bb477985e71b2d452656f8c8b18b62a0c2b091490ac22b7c6458c5b14c21af438c805f1efe3eac7ea9147201d452677e91411566315c2ff8f02a28f2fd480451459bee2f4a8a1cdf71ab12f3e3808d471bda3dc45e78f6b179a3d94891cabf20413d563918a851ea93f963918c5f150a191c56c8f391eab3d144358ea2a21329fc1288aac9e431bec8258e2c9a4f04342548e9e9cb7396c6cc8dbd1cce3c6c6fb8d591a4e361289fcefd1572402a693ce5b1b3236f47338f1b1ad237dc6ac8d911fde34d483e8d27227e2d3c7e08e5b1b3236f47338f1b14de36c462f8a831e721eec6768f44a27f396c6cc8dbd1cce3c6c6fb8d591b223fbc69a8e61227e2f546178f2105c63972838cb0520e13c8672d8d991b7a399c78d8df71a4e35646c88e250e46396c6cc8dbd1cce3c6c5378d691fde34d483e8db1150633b48774d8189063132693cd27160a360289fd13f1cb636646de8e671e3637dc6ac8d849857316c54186471e721eec7a2514195be3e0289fce5b1b3236f47338f1b1ad229bc89f8be11bee39846ac8d911fde34d47b6907d1b62319c62d8dcb181e315472e9141169e2a8c7e08ae9025e30aa8a0ce5b1b3236f47338f1b1bee35646c88be11b964504607513f9cb636646de8e671e3635a4537913f1e42387c6fb8d591b223fbc69a8f6d20fa36c48848e671e3629bc6b48fef1a6a41f46fb8e611b62315472e89eb17aa38946178e83016e3962790d13f1cb636646de8e671e3635a453783c31e421b946e58ba71b3e2bec5808b05161237dc6938d291cc235646c88fef1a6a3db483e8db11876319c62d8f191516315472e9141169e124c7e08ae91eaa322c6478ff31a9a3f92615ce59190e427c88d8c13185544f66668d6ca21337dc6ac8d91169e3f0462d8a831e721eec6769108a283399c78d8a6f1ad23fbc69a907d1bee39846d88c551cba27ac5ea8e25185e3a0c05b8e5898ab316c3918a7f15b2315289fce5b1b3236f47338f1b1ad229bc5ed8cd917b22c445e68df71cc235646c88fef1a6a3db483e8db118762a0c62d913f228239745a18c091a4e1a5c5c289eb1e322a2c2ec913d0926354400b8d411ac2377c6548f3105a61d9c8918e8ea283316c5418ad91a4e1c8c62acf39215a292c7128ea3169e191c7e0513f9cb636646de8e671e3629bc6b48df71ab236447f78d3520fa36c47308b11227e2b6c5418fef02f6349c39190ad1d4638943238c54a27f397469389eb227a2d3c7e08a8318b63ce43dd8ced221144f67f78bd51c4a30bc74180b71cb144ee17181fd20b12f462cd8e529b5f120c1ff909aa24733e479c4ddd97ce2f8c5ee8b05161237748914c49989236ba887cad91a06142c88751239e3a) (ReplayFast.packedGroup 6 0x184c6af89c5152633b41348f771e8e38e42668e171ced451e8b1868907aa36b46d985d115422a347129155228e2f547038d9b20fe395c5498dbd0d120f546d68db321ea2d7c5a1868907aa36b45498c111b7a36cc2e88e0717262f945f38f1d1fc23fa45ee8e1f1b3e373478d90f518be2a345418c6714ca02044e28f4d1e963ddc7a38e6f229613342478dc11b562c546538b7d09a638e45d78b871d162cc416190491c1235ec6a3857f1ac2448c7968ea7178e42f47084b5f9abe0c145a18be517ce2a4c6088f1d1fc23fa45ee8e1f1e362e545c88c5f1506319c5328dad19da065471c8b5f162a384417e84cd178e452c86d8dab1b8a0a641e48e011ce9451e8b18e671e362f52737ce6f1faa3f4c5308c8b228d2c5656b8c8715d230946a78e311bd2185c58a8f4d207231da5afcad715262bdc5af814105fa13345398fdb1eee185c0e48b211bd12d7e56b8c87184a2d7c6a74ddd9cd22c346ee8dbc96bf07446f4515d802645725c9c5d91e7636aa893c15f15ae321c6488f1b1cce39a4834910115362c345b39127202a2e143e38e109e7714e462d8a831f123cea8b1ca6322c63c6c733868907aa36b46d985d1225e2d745c98b5f0ba241847038e5696bf36f46998e071cad2d7634483d51b5a449482c8dbd16ba2d7c597d07d187545466f791329a833a2c00b8d411a8e35cc0c29150a297316c541914a9ac3342c5148e030fc23f8a591cf89084d2e4e67691631e36399c87a8e691e3a1a241ea8dad1b6645545c98b0d20d22a6c82c906b227643ac8808b6516c6110c82b8e391c1a32446438e7b1fc22c8c5c28e110f8e2d9c6a74b238d120f546d691551e36399c734906b1c1a2c8c56b8c9120b2335c83491011b6617447039061161a2c2c5838aef15d62a645768b43163a3c745418c671fc23fa46f48bcd224e370465382331ac23ea474586f104ca28dc59782c31a1e382467f8c030afe1fc473c8cf91b1a173446583109b1b36347898f111c4e2e5c4de8598972f2e5c29b831d0e712e5e56b8c8718b629845cb8c5722ea172c2ff82fd2272314c544517588ae033452482ad113d2e5e09f880712c61e244e64b93a2aa2d0c67691631e36399c87a8e691e3a1a241ea8dad1b6617446de8b5517262e5c5ee8be517ce34cc6ee8c2f1c3e381c6cd8fe11bae3fa48ba8dc1194e2df4119913704d2184c6688e391abe2b5c45a909121e6050417e8fad1f0e3f6c32d8b8b22ee3a2c37d80171a8630fc6a38e47167220ec7828fbf1c12412c65d8e9ca26f3c6c733868907aa36b46d985d11b7a381c69991751b8208cc5be8be51cd237745f38f1d1fc23fa46cd8ff117ba387c6cf8dcd16aa2d0c67690f5186644dc1198b7d194e3c6c7338dbd17ce39a478e8ddd1fc22f945a18ced170e06546668d5f1d262e3c5608adb1c222f1c6a890211662400a5c7cf1b1cce2d0c6de8be517ce2df41198b87194e39a46cf8dcd1a66364434483d51b5a36cc2e88b8f190235c40be90490e02351c8918f65179636525c7cf1b1cce2d0c6de8be517ce2df41198e93171e3a2c5998b3120921c041b78d7b1a8a113c62d8e671b7a2a0c34483d51d0a37147178cbea26f38e46438ad71d0605047d68f870cb644dc74188091faa3eb445a8ad71e36399c6de8be717ca34cc6c88b4306ce321c62d823316fa1a241ea8dad1b6617445418f3d1c8642fc29c8d0b1ae236ac8b69164a26f357c8488b8f17162ebc7454e7ba0d244045868b0b160e3c745d08bdb1cf5449e6438c911e36399c734906922022a6c58691271b562d9c6a78d1d0f8e122c708913721a60e6c5e84b2398b62a0c68184d31b5614e44ca8fb9012a2c8a8bbcd030d861a5c7048e1115ee3a6a5d7cca71b7a2e5c5c88e6914aa005c6a28d471b2a412c5e58cb30fe22ebc6b64cbf951614e44ca8c570bfe3b02717cbe717ca0a6473a8e8f179638ba749cccd170e329c37d80172096351c716883b20052e3e62d8e671b7a2f9c7348f1d1fc22f9434483d51a06134c361869715163824708899515ee1c4c5c78ec0a2eb3c6c7338dbd1cd237745ee8e1f19da43d434483d51b5a36cc56a917504d238e464288b520163e240a051759e36399c2e88e071b363fc45f38e691bba2f946cf8dcd16aa43d46198c8b22ea3a4c6458f1b1cce39a46ee8b9517222d0c676868907aa36b45c38b81032a357c7428dc5224e36ac26982991cea09940598fa91be232fc6608ef29d2738e46488b671d052e2e67282c31c1215fc1518b8b12ca19fc749813d1bd145d65e58d94a24f26548934ec59d1e3b128b1d1631bee43728b9cc8715ba403a8b8c75f21193a1662d8e851d021d7a849ce0d1896424a8b1d15522c637dc171906ca1230cdc2b78de8986f2bdc2fb8eae9d3b05042bf8e9d186e33a48484b8b8afe2e2a8b7cdf705c641b28b5d16b14a945b65be8d7b1a8e380c00b8b331d153a7605482a31d3945ae7b88d60a0431c046a390211ec945a661e87e11c05312e5d18c4aa2cf2e846255163a2c62c3a8b2c17d198e409a8b1d155222b37dc8368c5b18ce02dc72c8c91190e358c0a084cd222a3e226b1ce831ac638925b3cc5b18ce133488a8f7aa2ab45545b391550d120f546d68db322c645945488f1b1cce1a241ea8dad1b6617448978e5d19da2b647f551658ba2381c5468e571c49458e5ea915496cf))) (q (q (ReplayFast.packedGroup 6 0x3a8c52585671fae20247a9858920153bee82c868907aa36b46d985d11abe3c6c7338b5b1b7a381c6cd8a9315463bec82c8b5b1abe3c6c7338dbd20c21a241ea8dad1b6617447038e5b21ea2d645ab912f20fa30ec7148dc11cae2b647348a8319da2dac3fa8e6f0e463b8c5258ea29cdf33345bd8aeb15da41a473d910122ce453449c800f1d46401c7db8d1d012a3a9277dc59d20c938a65418aed15de174470390611cae33ec6cd8a93154638a456c8b0d1506319c5518c5b19162d745938efb1cce39a43fa8f9c9df738e464885dd16ce3a8c77e8efb1cde159c2c48f529c534194271815b0b3a38e4586915d1b8a0a644728ca320c236445778aed1cce39a478e8a8319da238484a8e6d20d22a6c73d8d712202459c7f08cc912723ba47ae8e2899f733ec08e91131c113ee65418fb90e0e418a7aed10f028e142c7ae4b279f121af27c3cce11fed3a5649c84ef1d45444e08687e722263a547c386bc9f07321c02f8fd522723e0c7814b5d98b62a0c48989391cde017c7514d5f9bee437482c8d5f16ba2b5c0978e5896bb357c82c8df716ba356487a8e671cb62c9c6af90591bee2d746ac8d911fde2a8c7bb8d5f025e41627bbce591e9a07f47b64b279fe62c9c5ac8b57228a41f461d823316fa2d0c6fb8d591b22317c2498b9f18222a0c55184d31d161bec52a80171f2634ec6a38ddf22ca361c0978e5918fa0e8c7bb90991b721dec7a488e1213d2c9e6f5812f1cb212dc5cf8c11164e3e726c9ca611eda427c6438d929e933d248054f779eee427c11b8cd118453dde80584cd1eee27147ce4b27950608dc4e28b269e9b321462f8ae91506319c4c78b671cde402c7a689910f763d4c79e89ef1f5645ca6c9d14b0b9617fc17e8d92a2cf459c6e68e0c96bb41646fb8b4f1f8235646c84d5f9bee357c86e4ee398b63ce26afcd5f1dc5310e5418c429abf41646fb8d5f169e3f046ac8d909abf2b646768fea9a673fbc7e086471ed92f765a78feb1f822e946c85059a0b23ece6b38e671e3629bc6b48db11f6641f25afca8316bd445656b8e30a0b3416488a868907aa36b46d98bdc9a83134c6a04bdd8ba22f746de8d331c0e395a5eec5d120c2381c72b5059a0b22f746688d5f16fa329c53191150d120f546d68db30ba244bc5ae90f51c2e27ac67682690c2644ec71c8dbd15ae38c45c88b9517ca2f9c6998d911ae205f4723870106de35ec6a38ded1c463e3c22786ed105e32aa779ca2f128e3da2655c0171a761a943988b43224640146168ef7196232ac6578f651dd224545e586ad1d163da47798b3317621f5420e8ec497bb416488a868907aa36b46d98d5f1c2e396c87a8e690ba22a0c63389eb0d120f546d68ced04d2184c171913b1c7236f46488bdd17ce34cc7038dc11a5632145aa8d291a7a317c86c8f451826424c30b8d2496ab2b5464288b52015357e88a90f51bee298c34483d51b5a36cc2e8912f1506385c3918e5d15b2357c82c91150d120f546d68e1714c636cc2e8912f16ba39745aa8e071b361c8c6768e029abf36ac1288ced1d4534f66178d9d1bad380e56c90731fd6426a8b6cda51dd12d5634483d51b5a36cc2e88b551b7a381c8308ad921ea37dc78d8e69150627ac3918ced0cfa27048b68b1b1c721a94704811d0a1642546e0817d1897056c54187231cb61a241ea90751dfa3a8c6e28ce5127223947d391671896380a84acad913d605243919095190a3bf4333900aa2db33b487a85d116aa19f46de8e3920c238c46b88d90a0b3445487a8df714c61a241ea8dad1b6617448978b5d1c2e458482c8e17222a458434483d51b5a36cc2e88b551c0e366c83f8ced0d120f546d6911521ea37dc70b8f191b56134c5a18a631b6617448978b5d0bb2316c7038d9b1a6636445f38be5172a2e445aa8f1b13d645b46d68f191b56316c541821f15aa322c83a8ec11a16369c69e8cf6a2db37047498b7d1c72321c56b8e83207a375c6b88c2f22ca436487e916d1b8a0f246af50599b7a2a64586906120b2415c78c8dab1682335c6c885d11c0e27ac6768b63016e38e46438ad7207a35c48738dc1194e2df48b28cc7179d3a4e65384d3168617645c38b811d263a2c5998b3120920dbc6bd8d47089e448c7968bcb0d5a38b48b1c1851d1d3a6e57b8adb1d35458687a8df71e361a241ea8dad1b6617448978a630e4639748b0916315b21a241ea8dad15061c8c5aa8dbd20ae316c79c8a4b19da3a8a8b1cc2f1c0e366c83f90ad1bad445688a8e671e36458c5878bd522dd37ee45a8dfaa22b399c78d8df721ba399c78d8bd5228a298c72e8df720da458c5878a6f1ad241f461d8e17222a39643918a8319da27ac56c91471a963f346f34b5f84a23a8a6f3c9eb0e463bf479c8de71bbb31b48054b1b95b2043458d5147990a3bf46f3900aa22b19f483651639cce3c6c6fb90dd1cce3c6c8a28e1714c6458c72e8bd5222939de5ea8df720da02dc6b18e58a2c7399c78d8df721ba399c78d8df70e4642b47128d591b21385e70b868907aa36b45318db30ba2458c73b91471bba399c78d8bd4a28f451c8b18a8d1c4a1a241ea8dad1b6617447038e569cef2f5478d8e67225e2d7270bcd671cce3c6c5378d691f663d1e83e8db0a2ab33c46429102a28f451c8b18a8d1c4a364462f868907aa36b46d98a8322aa2f546ac8f1b1cce) (ReplayFast.packedGroup 6 0x415c8948a9d1cba43d46fb8ad922ae36ac8ad8b0d1f121af28adcced16bd45468a88e40a2af357c7d9868907aa36b45f18dbd208636cc87a8df7153a2a4c2e891291c0e366c6ed8f1b22ae456a8b0cd5f17c63ecc6de868907aa36b46d985d11c0e41848b08e569cc334743918fb720d202547529166a2c31a241ea8dad1abe2f8c7d98dbd208633ac5498db30ba244a454e8e5d153234f487a8e6922c22a6c8358e611abe2f8c7d98dbd20c21a241ea8dad208636cc2e88e071cd243d46fb8a9d152644a46cd8ddb1c1a370456c8c5b19ae3c6c5bd8ccd168a2c3c6538be11e3a3f845868bdf17e638440bd8fb919f2004c6e28d95182e2f2c015915e961f36ac6768c429cc33e0c71c4e0d95b22a645ae8e0d0eea3e0c71c4fb39abe311c7338f1b14de35a47d98aa31cc2399c78d8df7161e4372730cdb120fa37dc50d8e611e2e2a3c6138e2097bb33b425b908d132a3832587ce671e3645147d98a63161e39740fe8e671e3629bc6b48d5f228a41f461d8fb314c62c3c72e84931bee2e7c5518b4f17be2f848748c5b17ba396456b8d591b223fbc7e08d9315163d346998d4196fa17645a184d31a823c84745883b197a29540df905b00563a427a6cad71e992f767338f1b228a298c5878e5d025e3eca587cfb31cce3c6c56c8b4f161e399c78d8df71f662f742ce90e8961f39645878fc1174a36425f9cbc7028e15cc5bf8d6d1af60b8453c8bf31d192c3e1ff8fea9a6735647f94bdd95b2399c78d8b4f19d62f746998ba51b21445e65387011af63d942278bcb222e3a3a790c4d316fa329c6a08e8b10763c827d9ce671e3637dc7d990dc9bbb14cc5fa903f955e39aa7d9cfb31cce3c6c5ea8df720da4514531903f1cba37746f58b0f1cce3c6c8a582fd1ced2c3e1718b0e9bbb399c78d8fb3228a298c81f8e5d1bee2f548368ddd09a629bc6b48d5f228a41f461d8bd51bee2f7c5f08d4b1f662f546fb906d191635646c88e25016e39646488b671d05352e6a58b7d1d2639646768c871f66357c6fd8ad718b62e7c5328a6317be2f845f18d63028220247ea91691af6459454f90bf1b0d45a62758ec12272342c8b44ddd85c62c3a8a1c93902f6450a7d6c53915062d7c38c8a171f5a37747ba503f9cce3c6c6fb90dd1cce3c6c81f8b0f1f663e146f585391bee2f5478f867d20d93c7e78f8e58a28737648b3503f9f66399c7c28deb0a723c6c6fb8a8318b6452c7ba8a1721ba3ecc5ea8df7173e299453190ad1e813e167338f1b1bee3e146af8e671e362f5481f8b0f22862b647d98df720da32845378d69228a41f461d815b17be2f846fa8e671e362f5481f8b0f22863ecc6fb906d223e19f472c4df59a96334433e8e591e3e3ec40098df51b7220bc0b8892b131637b469d8e331aae305c7164f859c4a35646c8503f9cce3c6c6fb903f1ab2364281fcfb318b6399c78d8a6f1ad2357c8a2907d18762f546fb906d173e2a0c6238bdf17c22f8c72d85e11c4a15846ac8d85207e42b472c86bd0e32285c02f8f851f563a047ba8fd51b721e2c5fa8ca51316361c4988cc517522b642b08cfd17c6322c87191391e063b046778c3d203233a455b8d0b01321f848898ef71c9a3e6c3f787431dc92ea66a584eb16f605f48a690490eea09740078293119235ec803844f17e2306c5d44d5f9abe416478d8d671ccd416682c8b5716b2357c6d8907d1bee2f4a6afc68907aa396c82c8dad1b66357c78d8e6721ea2d6c6de8b5916ae1744897907d1876298c77d8e5d1cf6381c8308d9b161a2a4c7348a83154641d46e28fe90ba2381c6cd8aa31bd2134c2ec89eb1686124c2e88e071cae36448808dc116fa04bc7458e390df6295400b8ad7190e3e4c69d8d471bbe42648b28f9d18a635c26f4c1fd20c93fa66d58b7703fa4192880caa319da439a73dcb0d16162c1c78d8e671cd23c748348e7b22023f847f48de91e36399c7348f1d1fc217447038d9b15262a8c6d68b690ba2381c6cd8a9315463cec83085d11c0e124c2ec84d3224e370472b90691e36399c73484b7025e459c8ae8e389e7707f48324b699b562da45868f3a96d307f48325127979a33645a18ca716fa45ac745515d979a2c3478d8dad22ba449c3208dc496db138c56c85d119da16745b68b69163638e47048e31023a142c6b8817d14da3e9c126844f1e0a158c76d4efba0b21a241ea8dad1b6617445ad8d5f1e36399c6de8e0720c2395c6cd8a9321ea2a8c72d8efb1b562bbc34483d51b5a357c77d8dab20b236cc2e88b5b1e36399c6de8e0720c2395c6cd8a9315463dcc56c8c5b19da310a7b9c59d20c92bbe71c8f8320ca14e41288ad920c236445868b0b160e2bbc5758aed1cce39a478e8a8307aa33b44708b5f0e461c6450b8fb720d239ec7d68f731d02025488091671fc238c42798dc51d763a947f48d7115a60ccc3268d1d1bd237f46648fe30592420a77dd05916b22d5c34483d51b5a36cc2e88d5f1e36399c897907d18762d6c6de8e071b362a8c54990611cae43d477d8e391f0641942718e5b1c5237045418aed15de33ec56c8d911cd233b44708df30e4627ac8878e31189605f46b84df3961a2c2c5838aeb15da399c7348f1d150641a473d910122ce3f847f489391d2a37a450b8fb71d0202546e28ea51a3a37ca7c1cc9115b22a0c6338a6118b6321c2ee8f831dfa)) (q (ReplayFast.packedGroup 6 0x43265e281671706394a7bfc8c905263dfa818c299206130766af8ba317422e646c78c1d188a36e27bdcafb1ef53ca641d8b7b1e51412e654904a9d2b2b8c53f8e94a0ef2b8c2b7907694fb29f48644c5395ae314a5c4ccd116fa2e22614cc291d0d376e54e8dda98d331a4819502b957e40aa817cb01205d2d365a690cb1a0940b65a5902c9bff37fc6048fde9b9737fc6e58fdea12b30242f04db99b9617827f1cfe31b712dde28b8b76a2332df488c4d2794fe349a85fc1dd217d2e363308b8ca1ff158487f4e4f95b2393a6eaccfd1ba9432663090c8a08310ac82f514b95ce452a5eec5dd17b92c6e53f8b1a94f32dfc53c4c9395f2324a882c3ff2209428e56b90a2a18f431c3724ee394f63b8a869c73f21a531266249040a1172b74845504996f64122624cc4914d141ee6bf907aa24b35fc8924f0b8f8207ec0d38f0b17f239126bbc7c1139e16047858d771c893e0e39a8f44a1f743ec69a4d3d9c3234f460e4b9d9abe2e745d190cc9f3b357c5cd8ba1219944c67338fc11c0e3702733ca8d1c0e37047124fe787aa37126ffcdff1abf432c6af4dd99912060c6b24c499ede2a3c54a8fed169e312260fc9fd183d36de0bd8eaca1ef37443e0873f21ed36666cc86891b6e42d47ee4c1d9b3230726e6cdd91b992d866cc8b609e4f36647934f979b323e5a624cc491fcd3cce6cc8f329e6f366479b4f359b323cd25f4cd9917d13dae6cc8f6a9e5736647954f639b323d8a70ccd991c313fb67338fec9b3f367c6e64e5b9b32141a861ca8321852bb66428add202141c611b9044984337346cf8c211bb235246034dcf991a373a863d0c702ce02248384aeb8dca303c0a48dcf180e2c8e5828b0920a531064c7889d208936666cc8ced18812f765718a7b0e463b8c5258ea2a0d718d47fb50bb982e42ea827ccd319ba413a8a5ca7b065e3a8a6a0d16d089d382e7058eca96ef33745e190a0a1eb1f543018e44a0cf30046d850c98e6a43227fdcc5b1e71307e6688ffe9c2739446d54c9798c6004c64b88a51c2536666cc8c1f1abd29ae3548ffe973f334c7194c3998b6323c61c4bb19b822df46b64e7d9cfa2ec4765505f95c24042608c15f1a9d3a6e45d8e9a9b47337438790bb1be31bfc7654fbb9f7637c46cb8da29cbb35fc72e50c19a6a44a46c88fee97ab2f546fb906c9cd329bc6b48c3b20fa37dc5e950c5a18a43ac6af4dcd878637345d08e692182357c7ef8dfe9b9b39a48608d5f1b9a37fa733cc49147139a67348e671e36304482f8b9e94d329a45328a1b14d63fea623ca6f1ad23d1a705cff70a7d3ca616984eb1e5206147054f1d906e36aa7e3cca917963f1a826ca91152e413482251299ab236cc71c50439dbe240c76c4ed18f9e3b42875cd891fba34f65cc8c0a950b2a1462f90c299332be464c50a398fa428a6deca011ec93bfe6f28efe9f6731fc42d900ea1bf2b8c5418c5f07fe2f8a7c0c9eb0e462b8c6488a831f02437c89fcae3090644fa5f1cf551e71357e34483d51b5a357c5f18fb31b7a41846d985d11c0e395c69e90eb1abe2f8c7d98dbd0d120f546d690431b6617447038d9b152644a454e8ddb1e3a39748308c471b8207f4833849321ea37dc7348bdf17c22ddc6a08daa96ef316c5418b77229641ac2ff8bdc988f357c6238be31f6636f434483d51b5a410c6d985d11c0e366c69e8a9322522a7478e8e5d21d62c3454c8ced03fa2c8c83350eb9f66357c34483d51b5a2f8c6de8a931b6617448948a9d1e3a397487a90eb1c713c766af8be31f6636f434483d51b5a36cc2e88e0720c23c7472b4fe182fa390278ecad91a7a1a241ea8dad1abe2f8c7d98dbd208636cc2e88e071b362a7454991291bb643d46fb8f1b150641846c88be11cd23c747f08aeb15322bb45ef8e5b19da44c46768ad915062c3454c8f9d1c723e0c84a906720d223848b38b271d2944c66e091311c723e0c83388e1121e33448a18b7f17e636ac1288b5f1f5a1c8c7db83a320d202546b891671d7a05f48a85143988a2c345758aed22863a8c3918fb720d22a6c04a91671c221f1c75251319a7a2dac676868907aa36b46af8be31f6636f48218db30ba2381c6cd8a9d152644a46ed90f51bee2a0c5ef8c4515d62bb47348be11cb644c466687f516f6419c62d8c431b5645345f9800f2286401c7308ea29f3b2b6454c91310fea419c5ae8f9c98a731f46294d3d9f661a241ea8dad1abe2f8c6de8db30ba2381c8308e571f661a241ea8dad1abe2f8c6de8db30ba22a645498d3d22c2381c6cd8b41214a415a5a0c68907aa36b46af8be31f6636f48218c5b1682335c87a8df71b662a0c7348e5b19da43ac2218e39211a357c5f18fb31b7a418434483d51b5a410c6d985d11c0e311c54c8b0d164637045be8c8715ae43d46fb8a9d152644a46cd8ddb1726316c5418d9117be2f842698f2116662cc474089eb1e7240f467c8d71222e4592740cd5f1f6643d434483d51b5a2f8c6de90431bee3c6c7348f1d17be2f8472d906922ce3a0470d508d9b562ddc8a590690bfe459c4ca908c9c37371414c91171ae6061470d51179a8e448c88b4e8198b63a0407c91709647321c62d8b231cda3c0c89c8a891ef61c9a8b0cfb30d120f546d68d5f17c636f46d985d11c0e418472b8fb30d120f546d68d5f17c636f48218db30ba22a645498d3d22c2) (ReplayFast.packedGroup 6 0x27ac39181fd19da167472e912915c62d7c5b68daa9f2f3c9c7cb8ded03c63ba459a90491c8e3b1a606cf53181a335469e83d51b5a34144f5826916fa44a445a8e611aa6347478b8c27178e4282606cc0d1cb9358e8628f4d16ce319c7498cd51a7a0f546d68db30ba22bcc68287231f3a33b44aa8613225239746488ae318262d7c63e8dab1ac635c28b4d0d91abd3c3e682828915fe2bec009877b1e1d3f5615b8e449ac735e43808ded1bf61bfc66d8cdd1ed6433415b90f49af33a4c800850f11ea35e48664dfb95e63e743808ded0dfe3b2c544823f1ed53a4e4a38a2f2199428634b90a096cf34f41ea8dad1a0a27f46a5cc9f1b5539de682828915fe2bec00984bb1e1d3a3669e83d51b5a36cc2e88af31a0a27ac7ce882f02e237b47798fff20022dec0be912918a635c25d2cd051f8242044708d5f21b21cd40fe8e5c9e9b34146fb8bd31ab2311c6c88c671e9a39646488c13190e43a45d28a831d1a34143918aa105c6270484b8e5d1abe24e46c04e8d97aa3f0470888e121892e966fb90dc9e9b3d346fb8d591b2233aa7a6cdf71ab236447f78bd3188e34143918f6d1e9a2e946fb8d591b223d3454680b71f812e9672e90ad21b9416e5748c12997b3edc5848b050c9e178c8784ddd9a0a1a6410f8b0115fa37727a6cdf71ab23644712812f1bee2f4c6ac8d91188e2a6c6824a8b9bee35646c88cea9c4321c47104e899bee35646c891451506316c62f90e91f82425c66a90dd1a0a1c8c7db8b09160a3a2466d8cdd1a4a433469485811c8a0bb46af8e4f05c63972744cd050e463b2c1768d5f1c9e0b8c72e4d9396122c147db8db51b3634f41ea8f1b1b26337c66d8cdd1b8a34948668c5d1a5231242c08e891c89364e78d8db51b3634f41ea8d050c562bf457f8ecd1d961f146858d3f1d12312462e8c591b8a426c38788711abe388623d8dbe9d13342c78d8d3d07aa36b4682828915fe0bb434081371abe36ac6e2896b09763a22659ccdd21992fe661389cf17f243346548cdd1fee3fd429f8fa919663b32613c517085e433278bcf9d1bfe42545cc8d8ea2d7335c5a18bc722d635428afcd0513d63a0a86bcd911a0a052486b4d959b663fbc2e88d9121af381c86b4e3d9a0a052456a8c8d201d2c5e68289eb15ae321c4c78f45162e405259dcccb021e3b3273fcb5916ae39fa64dcb5916ae326a59fcb3f16763d92793cb1d163e3c9a5daca611fde34d47ef506794362d645ab90669e173fbc5ec8f0aa22b34144f591149f9f31f40ee8fce9a2b336c5eb85df0656434c68a853f176a3b325c9c075172537566d68f1b1b5637144f18dd49f4333345c18b9914f20b846bd8e0f1f423ff480389311c7943260438eb2978b338c5e281470c8243246ba90229f732e0c60f8d7b05c229e2587c17d2001423e25e870f211d37c666e915b1be138366fb8d58a2b72f2c85d8ff91b8a18d46f551579fc634fc2d28dea95133b2c5f88ef09cdb110c72e51359ebe34ec89a51719c7243a2891cccd16fe2f1419f8ce11ada1c046e483191fed43ae8948ff299d733ac2ce8e4aa09b432c8264bd5a1962f52734d0cb1cd1357e8758d5ea2b343ac6af50c1a1964302894d0cb22513bce8658ef2a28b432c8a2514da196453285cd0cb217142be86590aea14f432c8534d899b12357a7ded0cb1f7939fe8658e7e9fbb3f746af4db3a19636ca798d0cb1e6138b68658e2c9ed3432c7b44fc9a1963f225d6d0cb17593c8e8658f229b1f363c6af4c9ba196326a7b0d0cb1ec137de8658df69cb3432c72c4b4b994e330c5a591589c372f346e4502d9ab2364484b4f67a05a3d9a8b2cd0b14523bc41648d3e9f0f2f3431a8f86a22f303c6429010a07b3644740cba7210141ae5e58cdd20d53c865a38b4b1ecd2e4e5e58c171fe93e968658fa4a11b34d489250a5830a372a82bc2591b95422656b8c0f21112d062c78c28a2c32d645aecc011875398615490f2971b2e347044fa596a62d447d24c43a1962d645ab8fa49d4b428c6b850ffa1963c6c50d8d3d07aa36b46d985d11c0e45246e98f191b5643fc2758c34a1ff158450d87231dc633e452590ff1d32342c2548e09023a142c76d4e1198be08dc86c4d3da16e34f25d1cba31abd42de6af8f9d160e42da6dad0cb161a381c69e8db495373fbc84b8d351eda30ac72e50799b823fbc69a8e67224a3f02624cff11ede3db46248f4720f145466198f6f22493af65478a951ea536d66da85d09f6f1b948194fada19644a25f9c6030daa43325ecc4b708864202837d06f1abd43368668d5e988b432c6d94b0ba1f63972583c6e5160e2c2c6228bd917be43c28a1cb5716a236766ce90fa964f373458190949ccf37047338fef16b22d5c69a8b2e9ea741148928c2f1bae2e9e5ac8b57165d2c0e5848b0317b62e9c696509b943641147a39125213540a68148f5296ef381c2cd8e571a612ec66cd8ff11ede3db46198e5d1fde2ec48924f0b9a6a39726bbd0cb05da1f045ef8bc7101e35dc4e08f0b226238b45bf8b76a2cf3dbc72e50699fde3db2607c149181e40ca7efca1b1e8e44948404c0999aa334c7b68dc11fdd35de2178d769e8f2d645ab8f469a0b303c819cd5f17473e7485bcdb9216e372a6cfcd9f174e2e8c6e54a9d9c9e39726b9cc8d010e390a6aac76709d620ec5bf8a791aaa35ca743c08121b1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d3478d8ba51b6a366c6248f4701f237146d689951b56027c6f28d111d7a3fc478a8a97185206745da8b4b199e334c6bc4b4b9b222a8c66f8d3d07aa36b4682821f169635dc5d28d3d07aa36b46d985d11a0a087c65e8ecb0dfe001c6f690a71f3e3b248988c8b1e052d2e8948c871e052fce743909a9d932dec7ff86a91d913d1e5d28db51b36312475e8ff11e2a341410f8f47174a36d46cd8c491d0e34127a3cf53152e03c4614819d1cc544ce7ff8fad9bda35ec7d64de5974a36d46cd8c491d7a341468f8e872135347e6858db51b363fc478a8d05043e2a5c0788c29033a398a5d2cf4d1e3636d46cd8ff11e2a34f41ea8dad1a0a18ac1448afd15fe2bec5d28d0b009e0bb434081371a7e357c6d58dc51d6e385417483651436426c75e8b67952e11ec614837f1b7d3c7678e8d5e974b2e945a78b671e9a2e9468f9125143637946508aa119aa34f41ea8dad1a0a1c8c74991331e9a2e9468f912514363c6c69e83d5181a371473b8f46a26735b48008b89226636446ac8e9319aa34f41ea8dad1b6636d46b690011cae2dec5bf817d138238e478b8ea50f8e357a899cad1166a20ec72e90971dd24334884817120d636aa5b3cb671e9a2e9468f9125143637946508cd51e3634f41ea8dad1a0a18ac57e8aff22663d345d28d1f224a286c69e83d51b5a34143918bf3184e35dc78b8dab1ad60b8c72e51339dd22d944e08ce9166e27e46af8d3f1cee11ec6e28dbf19be44cc89a8dab05e635dc14c8ede96cf389433e8d7897e70ca47e88171105e3d345d28d1f224a286c6508cd51e3634f41ea89c11abe39dc6e28cdf131642ec89a8bf31de1347e5d28aa116a22d4c6da8d9b1fe23c5469e83d51b5a34143918d35209a41147f78a951a3e34d47f78d911a7a0f546d68db30ba22e9433e90c118ce34146488c1318fa35c46bc8e931382357c6768aa11b6a366c8228ca119ae33547a68f1b13d62c045b38e771b8a337c6b18b4b21e6001c68e8f349a3f286c68f8db11ec21c0433e90c11af23a4c5c48c0103e229fc2418ae31df93d1e4e090c49f5b1bfc79a4ba59b6a366c5d28fad1a6a43ec7f7859d1af13eb65d28fad0b3a35e47e08f471502341467688e11e8a27146af4f1d9a7a0f546d68d050e46056c78e8ea29af336d469e83d51b5a36446e08dfb22513e5e66f83291fa205c45798f9d1d963bc454482c91ed62ee65f7913497e712648664d778daa180c8664e5f9abe39dc6e24de59a7a0f546d68d0502b6352a7d6cba51a7a0f546d68db30ba234143919081226236446fd8fad1bca286c1348e5d15be29ec67689551d4624e46af4de5974a34f41ea8dad1b6617448988abd210236446da8d9b1a0a1c8c1348e5d15be29fc6f282691cba29fc65e8cd51b6a366c68287231cbe35dc65e8db5149e383c6288f3517e6395a6bbd007170633b44aa8e571e2e357c0bd90d9189a3d4a6f2cd7118fe304c5748f531c7640fc77e4e13957a34146098acb158a286c69e83d51b5a052439190111e722ab46898cf91a06074c7094dfb957a34146488c85182540fe682869916022bf4555903e9c77341434c8b0115fa2ae45598e6a9cbf29fc65e8f4d1e362c245828fb71b6a34f41ea8d050e4624c472b8d291a4a336c5e68bf31d9614fc72f864108fa37146af8e77127238ec83d4bf394fe35fc5348f4d1b6a366c7f88f151a7a0f546d68d050e46309c78b817b1c762fcc61490c31b553cd65798f9d1d96391466d810f1e693a366da8d9b1b5e445273fc93d19f23852752cd3d07aa36b46d985d11a0a27ac7529128981b37b437f87011d26329c66a8af31f3a337c6518c0c974b3a4c6538cd51e9a3c6c5798d3d07aa3e745d28e7f1e8e3f7c83d8e8d174a39fc7ef8d9120f63d1c7498cd51e9a36d46cd8d3d07aa36b468287231bf6341467690fc9bf7426c6fd8e9319aa3d3478d8d3d07aa36b468282890e462bfc57d84bb1d6e37942b6893d19f236ac69f89fd1aee35ec5dc844f19ba3b7c25290cc9aef2e2460f8e5d15a207c47fa4dfba18a37ec7498cf119aa34f41ea8dad1b6617445848b051f6e36d468287231f3a336c66e8d25219a34a42c082b71c8a1bfc6f68b891cba395c53f8d771e2e05ec71d4dfb9bf62e2472e8a7f1f2e36447498cd51a7a0f546d68db30ba236d46828699160227f460f8d7920022dec6b88cef2252395c63e800d1da13e5e6d58251155a2b8c4aa8fac9d1b371466f8ca31faa1c046f686ff181b3b2c7788a891ed633645f78f67059244d27eacd911d2636d46cd8d3d07aa36b468287231712397453f8d630b1e2b6453e8dab183e2dec5bf91291e2e36bc0bd8e9e94fb29fc1288e3a9ac736d472b4ff594fe1ed48a74bb995e63e743808ded1af61bfc2278ecb1de22a2476f8bb91ed643345f68ff49cff2e9450d8e9319aa3d3478d8af31b6a366c7f88f151a7a0f546828f9d1a6a43ec8438fef1cfe310c6c8836f034e2e248338d6319be336c66e8dc51e6a433453e85811faa43126b1cd3d07aa36b45798d051f3a3b2c5448cbd1e6a44a411f83ff22d12e966da8d9b1a0a2e9487d908719da23848b44ba5974a36446b18d3d07aa3d3478d8e771b8a328c66f8ba51b2236d46828ced21b2395c6768a831b6a366c6828723181a344466a8b1d163e243c7468f97121e35645418f1b1a7a0f546d68db31a0a) (ReplayFast.packedGroup 6 0x43ac5b18cb11d9a069c6e380071f3614fc5618f9f14363d3469e83d51b5a3adc69785a51df236aa697cca51a5d3ade73390eb16c632c46e98ded1f3e3d3475b8d0b21d63b3429f8f5f169a34f41ea8f4d1e3637147e888f1034e371c0038f9b1f3e286c5d2906914363c6c69e83d51b5a01ac7cc8f1b07aa36b416984291b56060469f4f999f322ff45fd8ef7216201ac77350b19cee2ca469f90c5030242c476f8daaa0d343348348d3d02fa2cd459c8d791dc23fbc69f883f1ed941a68348bff179639dc70590b1218941a669e8ef71652234c8008d3f1af220fc8344eb79a7a0f5478d8eb71b893cde79b8f2f87f2386a77ccc9f1a0934be4c590bb226a4334469842900d63bdc5ff8d0899633e7c7a68f1b1a7a0f547db8b09160a32c466f8cdb19ba371469290cd1a521f540358eb71a1639140038f9b1a5e3be45fe8b371f953ade50d8d0505122bfc57d80131c292d8e73390eb1e9a3c6c5798d3d07aa34141448f9d15fe2bec37f8b6319be336c6e28f33021e39146858e15053a3ada5b1c6ff1cce43ac5618f4d1e362bcc69e83d51a0a0a247ce8aff15f63b2c7668b3b1a161f5479990cd1792408c686807d1b873adc6e250eb9f3e286c6338ba51e9a34f41ea8dad1a0a05246138e931aee3c5c6bc8dab1fde3db46888dc321d5399e5618cd71f3e333c65e8e67194e3a4c5bd8bf30e0237b400786ff200e2d8c3ba8d5f1e5e3e7c50d8f4d1e3634f41ea8cdf1cee3712797cecd1e5e139c7b34e679586399c7cf8a1b18ce2e947a68d3d07aa36b46828149043e423c6d18ac31f3e2e947a68d05043e374c7438cbd199e3e7c50d8c671e9a3c6c69e83d51b5a36cc2e88d05029234e48a08cf31ba62a847cf8a1b14ca298c5308d05043e2c3464591571f3e286c6828c671916304c5658ffb19f2052456290111a263d3478d8db51a7a0f546d6879b043e390c6918d0b1b56394472b878b028e142c47a8f17171a45628abcf431fa633b4870514195422e946da8d9b20ca3fc47b78f9f1436341439180b71cba29ec8a08f389a7335c463f8c13158a2b2c8088f391a2633e429c90751b56371466f85a5194a262c69c4e879fde389469a8f6d1916390c6858e13016e3972847cd911fde389469a8f6d1916390c6098d0b158a2b2c8088f391a2633e46918dab211e374c7098e5109a63972847cba51fde3db465e8ccf1f3e286c37f8ecb1a0a3c641448fb716122c1457f8afb19be336c66e8d25219a34a42c08e451a16423c0098e14a11f342c69e83d51a0a18ac57e8aff1b8a423c6f58d5f0d663a1c8ab8e21212d399e5d28db51b823fbc7b68f9f1b6a37047f78d351436341461a8c55016e39726eecc811bb9368e37f8cbd199e3e7c50d8c671e9a3c6c69e83d51b5a36cc2e88d050292368c6b88c7f18262b1464f9075202236ac6e28d1319be16947654da38dfe32f47cf8a1b1e9a3c6c69e83d51b5a341464f90751b5637142d28cb29a733b2c69c8eeca1cb2b7c49c90e495873e7c50d8c6714ca298c58f8b1d174a3d3469e83d51b5a36cc2e88db51b3634140a4821f161a41fc8408f271e5634446c88ded1fa244a465e8bf31b82322c6098ac515962ba47fd8e5b1a4637747218dab1ae2342c6594bf3999e3a4c5bd8d6c9f3f3a045d28b4b1f3e2fcc6338d3d07aa36b46d985d11b6a34145618d111b462ba45508c131916399c81e8e93199634f41ea8d05197a2dec7d68ffd20ea3c642878df1219940f689490c12079368e5f98c671a222b0c6658f4d1e362bcc6da8d9b1a7a0f546d68d050e463e747a98aa31e3236ac6bb8de5197a3cd465986ff0a7e429c6988e57215a2c2c5c08195200e357c4988e771ed6371466d8da29f3f2fcc6338d3d07aa36b46d985d11b6a366c6828d911ae232046098ae91bba3d4a740cfef1a6a44947404b4b9b6a366c7f88f6f224a2e9c83f4da38c82386a659cd7719963b2c87a8cb29e6b332c5278e0f18a23cd2688cd051922321c6094de59a7a0f546d68db31c724304892906ca267332c65e8b7b22652b0e5f98f4d1e3636d46cd8d3d07aa36b46828289043e2bfc57d8d0b18f6357c5638ac317e63c646824ac39b5616943598dc51a7e3adc1748f5310e2398a563cdb51b3602040788f5298f7342c7a68f1b1a7a0f546d68d0505122bfc57d870f097a371463d8daa97e733b46da8d9b1d7a3fc478a8bf31ea62a5c6148bb51b2234f41ea8dad1b6617445d28c49158e35c4665819d1a0a087c5618c87191644a483c8b87197a2dec6538e931cc6342c7d68ffd0a1e433466e8bcb1c163b2c500910d0dfd2b0e6da8d9b1d7a3fc478a8bf31ea62a5c6148ba518920674682821f1e052b1e682821f190240fc5634bf397e643145d28db51b36312475e8f4d1e363fc478a8d3d07aa36b46d985d11a0a27ac10f8ae9152230a45da8d91158636d46cd8ebd1fe23c545488c29176a2fcc8628ba5189237946da8d9b1d7a3fc478a8a9118522ed45508bf3218a395c56c81951e8d379672b8db51b363af47f88f15152230a45508d050e4639240ca8f46958735e48948c87131e304c71f8ac31a16405468e8de51d26334c5da8aa11a7a0f5468287231a2239247a38b7d1f5a3ff428790cd21fa368c6e24d119b6a395a6f2cac71ae13d1e6da8d9b1fe23c548338b0a97e72e946da8d9b189234145f98d3d07aa)) (q (ReplayFast.packedGroup 6 0x2dc72e4ba59c720aa45d288b51cad3f8e6fb8bd321d2316c6234c4f9a7a0f546274d1f9e9a34f41ea8d1f1c1a313c1768d5f009e347c6858f4d150e36d46cd8ff11e2a34f41ea8d050c562bf457f8fe31a7e37146318b6721353f8e1768d5f009e347c6858f4d18da34f4682862b13d62bf457f8f1b1bee2f4c6ac8c471b22318c84b8fe308f62aec6df8aab151639648058ad721b9313e6278c5b18ba286c6e28f1b1cd1313e6da8d9b1a7a0f5462490e918c6313a706ca871b6a366c7f88f151a7a0f545488c5f18c230a46e28bb51e3638346c84c4f989e37da68fcd0b1e9a31b46da8d9b1fe234f41ea8dad1a0a18ac57e8aff026e1c3c2d289211abe347c50d8c5b18be43a47b68f6f186641946fb8fef1e3636ac6c88d3f157611ec6df8aab174a44a47a68a1b14e236d468287231cae106c62680b71cb9347e3878d5f026e3d345438db51b362d2c62d8c591a3e3d4a5d2cdb51a0a27ac8058ad71cad2aee682862b15fa2bfc55a8abb1b7d3d366da8d9b1a7a0f546d68db31a0a3d3478d8ba51f3e286c7338aa31e6e34446f68b9f16c6357c73b8dc518fa16946d58f1921d232bc8324c7d9a7a0f547a68f1b173e34446f68b631abe3e7c50d8ba518ce399c5518f3718fa30b473b8dc515e63e743808bf71ed62fbc66d86ff1a763d7c63d8e9321d63bc416487d51b2e44848664caf9c2238e2616cb9f1a2237b45b18d5f06de388c3808f9f1cce2e9450d8c6715463cdc63e83b118f605f474990eb1e9a3c6c5798d3d07aa34141448f9d15fe2bec77b8c2d11ee0f845f882c90faa32bc7b58d3f219a2fbc5f691351fee39fc6e24b9f9a220dbc71187011f3e399c5d28a1b18ce2a8c79b8c7d076231ec0be8e9321d63d3478d8af31a7a0f5468282891f3a2bfc57d8b9f1f3e31ec5d28a1b18ce399c5518f3718fa05f474990eb1e9a34f41ea8dad1a0a37246f68d4b200137265828fb71612399c5d28f9f1436319c5518f3718fa28646948d2519b637245ba8c7b1d2643ac7a68f1b1a7a0f54682828915fe2bec37f90231d9634343208d0b1b8537267338ba51f3e286c6338aa31e6e31f450c8c7b1d26329c8758af31f3a35b43808ded20563ccc66c8cdb179a37241de8f64973f3eb46858ef7043a1f5408790cd1ed62f246e48b9f1fed34467cf8c7b174a286c6338e6715463cdc63e817d1d2643ac7a68d3d07aa36b468290011a9713ac6a54c7d9a7a0f546d68db30ba236d46cd8d0518fa34f41ea8dad1b66341468891291c7236446c390971902416a63ed0e91eda419471c8fef15d236446098c7d1ae13cde63d90eb1cce3e7c65e8b7b17e637b40078c7f96d6401a63dcdb51a7a0f546d68db30ba231ec63f8db518f637046cd8ff11cce2d3c5d28f371866322c6828f9f143629945518a63161a3d0c7e98a61043e33cc67690e098ff435c72b4f379b6a31ec6e08d91174a3e7c50d8c671cce2a8c79b8cbd21d6366c7f88d3d07aa36b46d985d11a0a2ba45408c13191631fc7b78d710be23cd47cf8a1b1a7a0f546d68d051e9a35dc8618daa9e6b3cd409790071cba2b446768be29e6b43ac7a68f1b15e634f41ea8d0505123e7457f8afb001e1bdc52783611e6a32c46288d0b1d9a2cec3ea8be9219a2f246e48ff9173f34340398dc298f72e947cf8a1b18ce399c5518f371a0a3fbc84b8d351eda04bc6158e5c9e6f34f41ea8dad1a0a35e47f790971eda2ba46888c132252322c7f950eb9cce2a8c7cf8a1b18ce341463c8ccf19a6304c6bc8ae9212d399e7cf8a1b174a399c8758ccb19a63cda875ce6721d63e7c50d8c671e9a34f41ea8dad1a0a052410f872318f62e7c6889129218236447128bb91fe638546458dd31826390c5628acb1a163fec7098cf91a4639746d584d31ca12e7e63d8b9f1a3a399c8758ac315422e946da8d9b1a7a0f546d68db31a0a27ac8748f6d20ca38e47f78dfb1762120c8798e569773286c6b68d8516fa3be68568e5c98f72e7c68e8e6715862a845d28db51b3634f41ea8dad1b6634144f58ded16c6357c63d8ac31a7a0f547a68f1b1f3e399c5cf8ded16c6357c77c8dc5194a337c37f870121d6335c50d8c671b5a2bcc6828f9d1a223c6470a8dab194e16947b38a891de23ccc1648bb898f743a47b690651c723fbc7308e569c2b399c69e83d51b5a44a46c88e25174a36cc71c90e91e9a3c6c7cf8b9f16c6357c77c8dc519be1bfc8758a1b1a0a087c79b8ff322ca322c7214ef99cee286a5b1caf31f3a0adc11f8f32973f2e7c5d28f9f1436399c5b18f3721d63d3478d8d3d07aa36b47db8b09160a337c66d8cdd1b8a34948668d291df216047cf8a1b1a0a0a2457f8afb1bda1bfc7228d0b0026385277ccef91c6636aa5cfcba51f3e286c7338b631e6e329c8758ac319ae2bcc7ce8b9f0e0237b47978f6706aa1bfc7998ca51d963b342c08c7b0f8a43348358f00973f2e947cf8a1b1cce2d8c79b90eb1e9a3c6c69e83d51b5a3be46d58d6d173e2dd486686351c1631ec2d28e5e9e6f319c69e83d51b5a36cc6bc8fef1c4a3db46888e391bba361a77ccf9f1df2286a5b1ce6721d63d3478d8d3d07aa36b468282891f6e2c245828aff15f62d8c6588f3705921f540878d3f219a34a46928bc91ff233e485d86351b8a36ac0c08e149e6f399c8758b6319622b0c5798f9d1d9a14fc6288f371cce) (ReplayFast.packedGroup 6 0x3d346368db51a7a0f546d68db30ba234140a48d13184e3a4c78b8d9720f1371e7a68c6d1b6a34f41ea8dad1b66174468281491b8e2e9483c8fa31a26309c6cb8f169f473e8c5458dc71b6a366c7a68e0d1ea62a5c5438ff11e2a34f41ea8e691e3637146318c29176a36b46d985d1174a41e46368d0513d6347465e8de515ba2abc8814fa39f46347c6658ecb1c8a33745554d9795c2404283dcc29209a41ea557caaf20192e966e38ba51a3e332c7a68c6d15e636d46cd8d0513d63e747498d970e0237b46068fad16c6383468e8cbd1abe3d4c6f282a9202a2b947758f169b2f3a4c6e38ba51e9a2a1c6da8d9b1fe23c5469e83d51b5a36cc2e88b89151638346cb8dc71f46332c7a68c6d150e36d46cd8ff11e2a34f41ea8d0513d638347a98a971cd23c6c6e28c631852364c5da8cbd1cae3ebc6f24d979ea6397455190fb2286365a775c73f0f823daa6cbcb531de339c461d4a8b9f46347c6658f4d18ca2bcc7ce8cdf15163b2c5448ef10526232479982c91b2e2fbc7754dc7974a347c6658f4d18ca1a946e38e93121e05f47748def2001371e7a68a1b18c629c45d286a51f46347c6658c6d18ca34f41ea8d0502923edc5848b051b8e3c6c6e28cdf215632cc56f90111a263b2c5448f971a523ba46928ced047e3c72659ca1b18be29c46368db51a7a0f546d68d0513d61c8c6e08ff3212e44fc6759128a1573d3450d8dc718be2e946da90ab1a7a0f547a68a1b18c63c6c6e28cdf18be3e8c5d28d1f199631b46d68d05029232cc66f8f4d1f46347c6658c6d1a0a27ac0a48aed15ba344c7658d1d19da4052659d0af197a32cc7658dab184e410478b50ab9b823fbc7e08d3505c63972857cd3d07aa36b489490c11b2239741718fc09b8f3d3450d8c5f174a37dc8a28d591a6636447e08dc71e9a286c62f8df71ab2364484b8a711f4631b468289eb02921c8c89f8adf1cb2404465e8d131d11371e1718e5c9f472e9468f8ccb1e9a319469e83d51a0a1c8c0038da51f46371c7748e3719da42bc50d90ab121e056c6318dc51e3637ac6fb91451cb234cc72e8add16bd42be7a68c651a3e001c6d28ba51996371c6768e371f46383437f8d3d07aa36b46d985d11b6a366c68287231936429c7a98e6916163c6c6e28c63215e07c47ea80071e9a34f41ea8fa30dfe326c7348f1b1b8a318c857853f1a6236d46cd8c651996347c5d28da51b8e38dc8538b0b1dd236b4682872313fa395c53e8daa9fab41e456f8a7f1df9371e7a68fa31c1a1bfc6f6853f000e2e9468f8d3d07aa36b46d985d11b6a366c682872310361a9473490a71a623c6c6e28c63215e371c7ea8ba50d4a3d347d18e0d19d22b7456a8f9f1bc933a60038f4d1a7a0f547d18ba50d4a39a478d8dc518c642bc0208d3f1c1a36d46cd8f5319d231b4682862b13d6052457e8aff14ee36ec23d8ab1218a25546f24fd5a0f22e245858e5714fa3f546d589fd2265371e7a68c6d1a7a0f546d68db30ba236d468281491a26309c7498f1720f22b8480d4fa3974a3d346368db51a7a0f546d68db30ba234140a48fa31a26309c7498f171b8e1a9483c8ae12021371e7d18c271e2e35dc7498cdf034e371c29f80071b4a3e6c37f8fc3174a347c6658f4d18da319469e83d51b5a2bcc68289eb02923e747748e371caa33b458e8b1f143642ac5968b2b16ce2d9489a82c91a123bdc5ff8cf51ed63cbc68e90171cb244a46d590411fe53e8e66f81a71b8e001c7d18da51f3614fc37f8ba51a3e332c7a68c6518ba42ec86687d51f3e3d7c0208ee91dde10a45958fcb1a123bdc5fe8b6f20093bbe29f8c5d1b6a395c6984f5f9a763d7c89a8d9709be3bba71bc1291dd13e7e29f8ba51b6a42ac72b8d3098bb337c29f8d3b000e1bfc5d28f4d1b6a366c69e83d51b5a34143918c5d215e29c462f8f9f04d242ac64d90a71ea639a45858ad92212393c6d58e3721893e7e7a6800718ba42bc62f8cdf034e371c7d18da51f3614fc5d28d1f199631947ea8b1d163e1a947748b2d16561cc45b38b4f16ca44d41648d091dee2ffc80250ab9fa22c7458f867d0b3a3caa5b3cc5f1fa236d46cd8d3d07aa36b468287231f82421c7958d911cba23848948e951abd3f566368db51b3634144f58f531bca22d456b8ced2015317637f8ded174a3d3469e83d51b5a36cc2e88db51b3629845da8a1b1b22326c8538d591cd243ec62e8db51b361bfc5308a1b1936429c87d8e69176a37b45d28f4d18da34f41ea8dad1b661744682814904d23d1c7ea8ad920f206448074c5d9c7231747ea907898bb31b48444ba599963d346328a871b6a366c7f88f151a7a0f546d68db30ba234140a48c4f19be2e9450d8c4918b2426c54b8c2918ba2a948af8b6720f2379437f8007194e3a4c5bd8b87197a37b47078cc3200e242c8554c5d974a3d345438db51b363fc478a8c4918b2426c54b8c291cae2ed2545ccdf1a3e332c77890bb15571f548664b67974a3d345438db51b363fc478a8c4918b2426c54b8c291436313c66f8d1f199634f41ea8dad1b6617446828149154a457c83c8de51d2632f47654ba59e9a36d46cd8ff114e2316c62f90e91eda3dbc61990651fde36445d290c51e9a31b469e83d51b5a34145b389eb0e4644fc2218e5c96cf1dd48944ba59e9a31b469e83d51b5a36cc6da8ba51b6a34143918e571c9e))) (q (q (ReplayFast.packedGroup 6 0x371c69e83d51b5a36cc65e91291c7243046c890e91b0e425c6bb8fc09d132c147a68d971436317c5388a6318da2a1c6388c731a0a27ac5868e891b2e2c7c6e38ed3000e31a437f8ded1e9a31945b88b7321e239b46698e931986337c66e8c4f17e64332878cf4d1b2e286c62f8a7118da36d468289eb0e4643c45828ed30a7e3d346cb8a1b18be316c5388a63163e2c746368a8718e231cc6da8d9b1fe234144f58723161a2bdc7a790351e7e2a8c557913f1ec61f1c85450f19e2e2e1472b8fef212e34d489f8e5c9d132c247448e6d1a3a43c45578f171e822bdc81d4e89960a3b4c29f8f4d1b2e286c62f8c5b14e2298c58f8b1d18da2a1c6388c731b6a366c7f88d0513d61c8c5868c271e2e2c247448b051e9a365c50d8c5f18b629c46e38c6d1a7a0f546d68db30ba234144f581490e46435c6ca90971a6a3db4557913f1cba1f1c30990c49d132bdc7a790351e7e2a8c557913f1ec61f1c854503ba0762b3a5f9c90f10764002736cf4d1b2e286c62f8c5b14e2371c6368d3d07aa36b46d985d11a0a27ac0a4872321ae365484b8fc11a6a3db489f82e31cb942a686290a91cd92c2676986ff1bda365c6698e931ad9309e6138ed30dfe35d45844b059da61bfc6ba8ad1160a2b4476980071c1e1bfc6f6853f1e9a365c50d8c5b163e2c746da8d9b1fe2333c65e8bf3200e2dac7b18e4b0cfa02dc6e08f6f1d112c165828ae51e2e309c8788b08960b3b4c29f8f4d1b2e286c62f8c6318b6371c6328d3d07aa36b46d98e59225238e478d8d9121d237147e08cd519be335c8578f6715be329c7f94b09978e3c247298fb716122c145fc8cdb19b2309c0b085df21a640942b48fa9196a34525fcc40102c234945fc8d289d132b7c72e4ed39a7a0f546d68ed31e2e3a2465e8ea515ca2b6c8948d849d4b3d346cb8a1b18b63a2465e8d1d18be29c46e38c6d1a7a0f546d68db31a0a27ac3918ea51b223fbc84b8f6d155e38e46c3905f9c7640fc77e90ae955f2abc80a4d779e9a365c50d8a7118da34143918e3b207e3bf41718e5c9d4b3a2465e8d1d1da63c5c7a68d971436317c5388a631b8e31b45438c7118e634f41ea8dad1b66174468289eb161a35c47529129202a2bdc81f8f4f206a3cfa744ced31e2e3d346368d3d07aa36b468281491d12344c7498d7720be3fcc6ac8df71b563a247498ed31e2e3d346cb8a1b18be316c6368db51a0a052439190411b823fbc84b8fc11a6a3db46b582e31cb93a267698f171e9a365c50d8c5f18b6371c6368d3d07aa36b46d985d11b6a366c68289eb1d12337c5928fe320ca3db478d8fef1b2235c4580903f1d96333c66990b322a644a2744cf4d1b2e286c6318d3d07aa371478d8e889da73d346cb8a1b18c634f41ea8ed321e2309c7a68d971436317c62d8dc718da34f41ea8dad1b6617446da8d9b1a0a27ac66f8b251fc641947b68f1b1fde36446b8903f16023b2c6678c0922522b748a94ed39b8a3c6c7694b019e9a31b468286991a7a2c0457e8d0b124234fc0db8abb1cd53b4e8788c271e9a365c7448a1a964b335409b8ecaa1e33edc5848b050e7e1f048784d979e9a2bcc6da8d9b1f3a365c5928f171da6317c62c8e0d189204dc66f8cd515123d345438ed318be41ec6e38d3d07aa36b46d985d1176a2a846cb8ded174a435c8ad4ed39b8e3d346368a871a7a0f546d68db30ba236d46cd8d050d322c0457e8f53211a36446b88ed315e639a478d8b251e2e365c7a68d3d07aa3e7462d8c631696371466a813719be2a247a68c5b169634f41ea8db51b363d4c5388c6d1b8e36b46d985d1211a36446b8903f1b2e37b48538c2f22b62a8c6da8d9b1a7a0f546d68d0502921c8c6ca90ef18193b4e83d800d1cd63b4c0ee885b1bca41e46678fa31bf2364a544c6ff1d962a2439f8f32981b2e24585515b9b6a395a592cd971b8e3d346368c651a7a0f546d68db30ba236d46cd8d0502922c9462d8c6318be2d2c7a98cd51cd23c6c6e2813719be42346c88d71207e456c6cb8f4d164a316c5a58d3d07aa318c6da8d9b18be3d4c5518e691e36371409b8c0d1712329c66f8cd51b8e31b46328dad1b6640fc7d98ecb0dfe14fc8538d311ece41b45858d63170e3a3471c515b9f6641e476590410dfe14fc6d5915b1ebe374c69d8d57219a177c2529030a11b3fbc8468fc09f673d345928c5f18da34144f58d1d197a37945729014964b371c7a68a871a7a0f546d68db30ba236d46cd907b176a36446b88b251a0a05245708fb2964b41e46698fa31bda1bfc6c98c591c1a312409b8c0c9b273d34543907b176a36446ac8df71b8e34f41ea8dad1b6617446b88d9718da36d46cd8d050d322c0457e8f53001a39ac0ee8de5197a364a7d1cfa321f644946e38d3d07aa36b46d985d11e9a2a1c83d8bb51b2235c46cb8c6d1b6a366c682869916022bf45d28f53001a39ac76982c71cad3e8e7a68a8720f62ed46cb8db51b36341439187011f462a845924fa38a7e334c7a68a8720f62ed46c88d591bee371c69e83d51b5a36cc2e88d711b2e31b46da8d9b1a0a1a645808afd1ea600347358d9303ba32f46f24ba59e9a2a1c83d8bb51b6a366c6828723164b2a9c62c8aa918922e246b18f4715b22c9287dcd3d07aa36b46d985d1228636d46cd90b91ec22d4c87d507b9b6a366c7f88f151a7a0f546d6907a9b2f) (ReplayFast.packedGroup 6 0x3acc6688d1d201e203c6e34c419daa310468e9071218a3344807880f1b8d31068088dc09d073dbc7418c1318ce286c87d859b188238fc20390151b5634744f18dc6954f3c5c07e8ae51daa40545578d13136231048228dab1ede2a9c6bc4c419b6a366c6204e839a6a3fbc6da8d9b1a0a27ac62c90451d06395a807c2e10b3635ec6b690fa9af32eac69a8fef1f6e3d345918c89192241746828c131af2319c60f8a1b21f61c02838cbd31bee3c6c69a8fef1f6e3d345918c891b6a366c7f88d3d07aa36b4682837113d62bf457d848b1daa3acc6898d0b0c9a021c4528dab1ede37148388add1b82307c4fe8147053229d2838d015155e41c253acd7b089e3b725d5cdb517563f7c53a8ad71cad29d67db8f4d1646322468289eb14ea33b47db8f4d1646322468289eb202a3edc7a68b230916431468e900f1756311c7ef8c8920ba34f41ea8dad1b6a366c68289eb0292402c5548fb71e9a2c8c24590c51a3a2eac7ef8d911436417469e83d51b5a36cc2e88ab503ba22d46b88bc7101e33247f58f469993403c6648fb71e9a2c8c6448d0513d62ac424590c51a3a2eac6238f1b1fbe29a483d905d1b6a34f41ea8dad0c5605243918afd15fe37046bc901b14ee319468987631b76394c6d58d3f05c21fe40208da51c6e397453f913e9553426c5548fb71e9a2c8c24590c51a3a286c6238a6920f62ddc7f58fb71e9a2c8c24590c51a3a34143918c611af60b846e38d030f2a397453f858f1d3d318669e83d51b5a34143918c1f171236ac53e8e5c955337046bc901b155231847068d130ec6080c6d589e31b8e166c46f8d751a7616d46ef8d3d07aa36b46d58f1b1a0a368414c8da71e0e3eec3ae8ed694eb3c5c07e8ced2029371e5e38e5296ef3fac69e83d51b5a36cc2e88bc7101e2ddc729500f97563f7c534907b1f6e3d345918c8920ba36d46cd8d0513d6052410f8c49201e3edc7a68b23191236d46cd8d0513d603f45729015155e371a807cf17201e36d46cd8c491fbe311c534907b14ea3fac7db8db51b3631246c88f4d1646322469e83d51b5a36cc2e88d0513d6087c72b8bc70d2e457c56b909b18b2263c71f9015222a101c68e8d711b56394c66386a9222129d672e8e5715c636d46cd8d050e46457c724909aa01f37046bc8add18b2406c807909b14ea2abc44e824f1cc5371e4c7909a9e8f2ddc7294bab9f6e3d345918c89192236d46828c671826316c62f8bab15ae2b8c72e8f471b6a395c1718fc09e8f3db472b8fee975732447db8f4d164632246828c671826317c6da8d9b13d62eac7a38c911f6e3d345918c891a0a319c6098c5f1afe29a43918b0d163a2c7c6e38f4719223edc7a68b23191234146338c1314e227ac3918aaf227e122c72e86132189371e6e38b1f163a35fc5348b0d03fa0b8c72d4dc79cba3a5486289c111c2396a5d5d08d1ea6395c45a8ced20152b4603a8ff69fd7096419f90cc9e8f32447db8f4d164632246828c671826317c62d8a711b6a366c7f889eb0e4641946198aaf227e122c72e8443218941767db8f4d1646341482e8c9119123d1c82e8feb1f6e3d345918c8915a236d46cd8ff11a0a27ac69a8fef1af22eac69a8fb71e9a2c8c6448ad11b6a366c7f88d0513d62a345538c591bae40547b7848b11c243125d5d045210e2abc24590c51cae457c4e08f6e9e8f3d1c5d58c671b8d2eae5348feb1f6e3d345918c891a7a0f546d68db30ba236d450d907b1fbe41e48448e569e8f3fac7db8f4d164632245688d3d07aa36b46d985d11b6a366c68289eb02923d1c7f58af31f6e3d345918c8919222b4469e83d51b5a36cc2e88db51b3634140a4903318ce304c6328c5b18c62eac6488fb71e9a2c8c6448d0518ce304c5388ad113d61c8c557913f01fa39745c28f1697573d4c84b90651b2237046ac8aeb175640446fb8f171b56344c78d815b1b8a395c4728299028e435c76e8cc90d4a35027a3ca1b1fbe426c83c901b01423c5c5c28e571f5e39727f5cfb71e9a2c8c6448c9115a236d46cd8d0513d62dfc5be8f1701fa40545578feb208a2a8455383ff1826319c7a34feb9a0a27ac7db8f4d1646322407e8aaf201a405457b8c911b6a366c43d8b0d14d235fc72e8a7f02f60ffc757909b212e3d046338e57118e2b3a82ecad11a7a0f546d68db3225238e48608d911fbe41746c88fdf18ce3edc7a68b231a0a32347f58d911fbe34143918a8d1f823b4c7db8f4d164634140a48b851b9e3c5a769ce5d21ca43146c28c55138243a27f5cd97212d41767f98b7d1cba2a0c82e8fdf19da3faa82ed09719da41726cbcae91b8f317c609505d9a0a1c8c5bf8b7d1e2e361482e8e5c9e9b34f41ea8dad1b663d346328dc71b2e286c62d8c631da614fc7448b0916e22dcc70e8f1b1b8a337c7b38ccf19aa45c270ecb091d12371c68281491bee39646ac8d8716f63fcc70e8d8496133a247a68d971436317c62d8dc71a7a0f546d68db30ba234140a48b091aee435c6ca8fc11eda19f48948e391aba3fca6bbcf4d1b2e286c62d8db51aee365c58f8b1d1da614fc50d8a631e9a317c5868a8718e22c146398a711a0a32f46138f1715ee3d3c81a8f3f15463d8c33e8e89160a3d346cb8a1b18be29c46e38c6d1a7a0f546d68db31a0a1c8c71c905f1b0d35de7b68e571fdd32f67448b051e9a365c50d8c5f18b6)) (q (ReplayFast.packedGroup 6 0x392c7b78e5d016e04bc83f50c99f6e3d345918d0506e22bf457d8c8f2191392e7248bab1b6a366c2ce82690cfa2c2a8a7ca7f229d39267248bab12aa357c6768db51b36392c75e908d20f62ed46828723192e163c72b514594fe24e4751508d9c9642346368d05228a327c83c514594de35a48a28b2ea0f334f41ea8dad1e3636ac7248e4b1f6e36d469e83d51b5a36cc2e88f4d164642346469079219a2eac5bd8c1f1af6113c3808d3113fa31b453d8d051e7233e43918e5720ea443c6e288e51db942368468d9798ce365c682508d94f639247258bab1b6a366c7a9908d0f6a2554862508d9c9636d46cd8f531a0a1c8c84690ef1cad39267258fb71e9a2c8c6da8d9b1a0a087c3918b4b191e39246338a7b18b6304c5628ae91ea615847ef4e499c962d2c6da8d9b1c963af483d8bb51a0a1c8c72b8a7f15b2163c77e8e490ac2426a725ce4b17562a9c857859d1436319c5328a63163e2c745d58fb71e9a2c8c69e83d51b5a36cc2e88d05161a3c9c8408e5b1bda36445748c5f1826323464191311ae22dec7f050af954e392c50d8a6514c62c7c58e8db51b36341458690af1fca393c50d8bab19da1fd461c8d5e9c9f42bc56c8aa71b6a366c72790649fcb396c7f2907e9c9f286c53d8d0518be3ce46768f54a15f2a9c50d8ce71b6a341472b8a9a954f392c50d8db51b363fc46828723151a2a8c7938bd5154e42bc7258a8d1f82286c53d8db51a0a1c8c7278e56a15f43144aa8baa954f30cc85690fe9c97286c53d8bab1b6a34143918b4f19da1dd46af89391d462b6461c8e571c9530e67db8f4d1646341410f8c389fbf3bf45598f02975734f41ea8dad1b662eac71c90c1225236447ef8aa718b643a47f78c5f185e42bc4e090c4a15f34f41ea8dad1b662eac71c90c1225236447ef8aa718b643a462f90971a0a1c8c8578d3d07aa36b46d98bab1c7243048948d911fbe2a9c62d90e918be425c7f78c2f18da34143918e3b175634f41ea8dad218244a46c88fdf154e317c6f28db31c72316c874890f19a2396478d8c631b8a425c7f78c2f18ca4174682862b0e462bf457f86a502fa30c46f6882f1dd2342c472816b19da0b8c6d58d3f1cba20dc23d8e99156636fa71dcd871c7640fc64b82e31cb942be7f990e5215d325e49c8e98954f34f41ea8dad1f6e2eac86091291b223f7c72c8f1b1b6638e482e8f4d164634145538c79191a323c6418ff321d2361c64b8a8d1c4a2e9c271890f02fa39046f6882f1e1e37146518ee9040633b48b44c979a7a0f546d68db3175638e47db8f4d16462a9c64790e9225236447f78c2f18f232846418d871bca1a946468ff3121e05f482e8e411bda20bc4e08d5f21823ba47ef8e591e3634141448c971b8a239464f8daa954f34145538d131a7a0f546d68bab218244a46c88fdf18ce304c5628e59029241c48088dab1fe643360c2802b21992a9e69e83d51b5a2eac72c8aa71b5641c669e83d51b5a2eac8948d9121823f7c64f8d04954f34f41ea8dad1b662eac71c8aa721d241c478b91291b2243047ef8c671a0a304c72c8f1b159623943fc8dc51cee357a565cbab15d234f41ea8dad2252364484b8acb158a43047ef8d050e463ce467c8da91a0611745568e5c9b532eac5748de502b634f41ea8dad2252364484b8fef185e36cc71c905d1a0a3b740628dd31b52371c54e8af31f3a265c48e8f32953b357c565872317a643741718a9c954f41c478b8d3d07aa36b45798fb7175644a46c890c11fbe319c6828c1315d2425c7f78c2f1bca2b2c72c8f1b20ba3d34591821f1f3a2a9c6d58d731a7a0f546d68bab225236448608fdf18ce34146098ae9212e087c84c8e429ae73fcc6b98ffb218a390c67c89e31a160ad47288dc505e603146e98ca501d636a47bf8dc717d6265c7b54aa79f6e3d345918d05043e101c72150719a7a0f546d68fb7175643048948d911fbe319c6828c1315d236cc71c8e591e9a2c8c1b88afd15f641c469e83d51b5a3edc5d591291b223fbc6178f4d16462bf4682837115f637945538eb51daa20a44e090c4a0e343a48388dab15d63fcc84c8eb506763aca575cf4d20662bcc57550999a7a0f546d68bab2252364457490971b6638e484c8cc71bba361a84ccbab1bca13ac69e8e591e362bcc7db8f4d16460f5415a8dc5010e431482e8f9d1ada45346bd82931192113c84c50719f6e3d345918d0506e22bf457d840713623ad2553cca11756396478d8d3d07aa36b45798fb7225241747a68b231a0a0dc47ce8afd15f6028419d89b11fe63acc6d5890f19a2342c8a6882f1dd227044fc8d5f0d9634fa5d5cfb71e9a2c8c6da8d9b1fe234f41ea8dad1a0a0dc44f58afd15f632245d58bd31bee2a9c5d58d351fde36d48388ad71cad41c65d58d351fde3edc7a68b23191236d4682814920e2344c7f590111b8141c682e8bab20e243145e98df71f6e3d345918c89192236d46cd8ff11a7a0f546d68d0513d6087c7418bab1a6a3fbc7db8f4d1646322482e8db51a0a0dc40a48afd15f6310482e8bab20e243145e98df71a6a3fbc7db8f4d164632246da8d3d07aa36b4682837115fa2bec807905d175641c48628bd31bee3edc7a68b23191234f41ea8d0513d633f43fc89e31af233b480a8d1d1b8e166c46f90fb1bbe286c0ad8ed918c60b4c6ea90cca01f36ac3b184ff1b82) (ReplayFast.packedGroup 6 0x3d567aa8d04a2572d7489550c3a18634128a6cb9d22993a565a48e949f5f42347d74d279692349a7d8cb491f6142b65a490aca2132d2488450e7a1ce3412701cb491c05315662a8d0497833b8c6824c2b9856341289ccbab227141ce5a4907296372d2458d4b55a11a2d525afcb4916bd2a965ae8aa499ef33dc6825051973a414278ccf191a0935f65ce8d7c9a932e746a45047973a411a695d08d1a5543ce84690f2989b2d246264f599eb2341286cd0d91a0944168828d04a1fb43f468250cf9756433a6a7d08d1a9d446e88d8d04957f2afc5e08143051a299a845cb5d211534b65ce8d2c9e733ce46825075a0ea341283bd0771a093d167a28d049b8b371478d4d65a11a3592612d08d18493cce5ce8f329ed72e747b54f31973a3cc2716cb9d1c593da65ce8f689f932e747e44bad973a2eb2704ce091e3536ae6d58df69ba32e746e84e439756390a7a7cf4f1a09301e5ce8c06955b2d245564e6596ba399261ccc391ce5341e78b8d069e072eac781501d96ba407280dcb5d203540568469014a02742348094efd96923bf27a6cb5d20213bd67a68ef4a01b4234806500ba11a402a760cbab1d813afe5d58ebe9d5f3edc7574ead9f6e3ab2751cb491d453a867db8ea09d3f2d2474f4e9996923a6274bcb491d2d43265ce90c9219620ca608d08d192e3042549ca931bb5441e5ce8d051a363f9c5ef8027220d36f68158dbc9fdb316c62f8fec96333edc7568b191b1543a636a906a9a6738e46994bd3a1be34127facb491fe93c6e78d8df79bee2f4c8748e5d1cd239645ea867d15f52f567348e591bee2f4c8748e5d17aa167457d4e699cd237dc5e990e91cba3b54623908d14de35a46fb8e6917a641f461d8ced226244546c390e91cba2b6476a902d20163214699817d15f6329c4e08eb5127205ec7ee909516fe30743808d5a988f3f046ac8d90a1d343a46fb8c47088612dc5ea50e99cb202dc0978bd4988f311c64390e903fa365a623d08d1a0a44c456b8bd3188e2a0c676900b184a40b462f8e111e8a3f7430b8d24992f2e7482887c71b993ad65a48b4f226239a46fb8a831b0238946ac8d909dab437c6824afb9a0a44c47348df721d231546ac8d90a26337dc86e50859a0a32445729084964f42547ee4d9785c62f52692cb9d1a4a365c6dc5095a12a2f845934afd9f121b4c7674b27973a37345938d291ba140b645a902c962342348059013191238147ee83370ade414a734ca1b1cd138165ce8c071c0a2e746038b1115fa43e2702ce0517b636e2549ca93153241127c1cd0514f6271462f8f8299c72e746038ce3182e43e46c78afd97c236e2725cd051436004c67c8f191e3636b46e28dab19be43fe6828fef1a6a425c7e08ca5131602dc7bf90ff1cb9307666b902b178e30727f5ca851a093a4666e86d51d21365e6e88ae997be34a286acae921a936d65a98b511ec12c8e6828bd321d23b8c72e4f4d86e234127dbc87b1a0939264bc8d049e2f0a246824c3988ca3412846c9eb1a092d760a48d049757087c6824b498e4634125a3cb4716923ba271bc2ed1c6d2dae5b59006a05f36b47348f1b1b56371414c902e9ef7341439190731dc641927bccc8f010e03c475f502fa14e262c6528f7e97eb316c0788bf49b6f158432390969f9f2b8c7e74c1598c629ec60a4ae795ce2bdc6db5009a0ea426a8b9cd7122520ffc88a4eff9b66174486b4d2597b62f846948d249c370c6470d4fe79a0a27ac6e88c071bb234a264acdb30ba12f7e5eb8bdf1a59367e5e386971ca543de86490f69843432461050e7a192439a828d0c920a143e687c8d9e9afb43246be4ac99592367a6a4d0c91a91411e86490469a5b43246964e059c0a367a692cd251b3d3f668648fd895e343245784f89a1923e227dad0c91f6937468648dd09eaf43247ab4f7da1923df2829d0531b3d38d671a8d9e980f4324603511d81024472761cc8915c6405275cc63d1d72209c76151078c2e32548834c1d968a3d9282acd9f20aa30746058e189df334143918a1b1fde389469a8ef91ed93cb66538b7b1e5936666cc8eff1fcd303e68290751b8a34f41ea4d9fa1921b946cf4a619916316c6338a6514c23244607915f22e640244d4902f1ef63de2864d0c9175602dc5ae90c9175633b43ba908d1872357a5aeca1b16b943268648f171c923edc7a68b231a7a0f546d68db30ba236d46cb8feb1c96397457e8c8d191e37048988fef03fa3db257ecd971a263edc7a68b231a0a0dc457e8afb1daa3ad44148c972189392e8648f171b2e3fac7258a1b1f6e3d345918db51b3634d45da90869b2f392c50d8e491f6e3d345918db51b36365c725903315e62eac8648f17218e2e0c6e3812f1755371e7938d750d2e371a6cbce5d210e365c647908c9c973edc7a68b231b6a366c682821f1d7a392c83d8c971abe33b48468c8f010e38fc62c8f53033a398a725cb5d1756392c5a58c9f158e30e264fc19521892ed65da8fee992f39245d58db51b361dd40ca87f5161543267258bab219243147248fb71e9a2c8c6da8d9b1fe2325c86490c5032a2eaa64bce5d1ede323c5ae8a1b1b2e1dd48434b5d96ba39246da8d9b16a62d645854b5d9a7a0f546d68db30ba2392472e91431b6a366c7f88f1516b943267a68fb7159243248464bb59b2e32346e0508d9c922eac6da8d9b1fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0e6668bc29aff1b546bf4a659b5a2992826d04d1b5b36b454bcd3d07a92e9e8af8a911a9d29ee2418a7a951b37847954a7b87fe3d4a624c5611ea52a567f88f15152a3c247b68ad914fe24e475c8a7b189143b65a186971f5243b2556d0b90dee31fa84dca951fe23c5484d4f219b6a2cfc7908f62a1373c240bd8a7f1d462ab484d4a91931e3d4a74fc58f1d3d31265488c48a19f44747fa8c489aff33745e58635097a382a547c7c7186d32660e88c98a137191c7a94d599ab23642532ca651b661742532ca951c0e366a54aca9514ca2a3c84d504da09a35fa8a2cadf22892a4688e909a95a3305c5684ebd9fe23c5450d8ebd152230a488e909b01e2433a7b6cff122a23dbc7b68a8d174e375a548ca91152e426a673c19120393a864218d6495eb074457a8ea097673ffc5d990029e572c7458f8f2aa12f32547f84fc1990e263c6124d359b6617447038d9b1fe12a6e54d8d3d07a92a6e78a8ff11b36381c2e88dad1b65325664a8d9aa103367472e4b37968e3c8c7958b3719423ba27f7c9150d5a29d2740c8af0ae6301c6e64ceb93fa307c6f1cde3208529d653a8ffe9b2336446264c95992a381a626cc4d19d63a02683c0131a0d3a067408a1b1fde42045518a9b1fde42040978c4c9fdf3fbc69a8fc11542425c7408a1b1fde3db462d8ce71b6e2f048568e99156641d478c8f03191e33e47408a1b1542425c8568c4d20aa37dc6828e8114363b8c5508e4b1a7a0f5267cc3d51b5a36ac7408cf9189a338c7258df699c7371467190ff1bed3f067e08e5c97b328248238dcc9f8302dc626514989f610247b54c4d989a36b469e83d49feb317c86c4c4d989a3fbc7408a1b1fea3db48a48fdd1f823a0450d8fef1fea3db462691491fba36cc69a8b4f17b2397477c90dc9f833f046158f0aa29345247408a1b1fde3fd47b68f191b5613ac62d9061189a38646d985d11a6a41cc712908101e2335c5a28cb71d02286c7c190dc996f39742699119196e32e463c8cc71d7e0f546858a2901f234fc6e287e10532262c76d8dd31efd3afe75f85331b0e35c471c915f1b0943765ee8e3921b93fd68308c4d1c320f548a48ca71b6617447f78d351d02286c4878ff51fde34d45ec8e5d1d02286c4e090811f823d5486f91289feb3f748398e2521020b8c72e8f830f6a36148948ae31f9e3fd45af8d271ae2339455c8dab1c121a940be9013023a325c7928b7f183931367f78c4d17563a0450d8db31fde34d462a8bd91899315672e8c5517ba38e486e4bab9eda270447090809f073a0450d8a831f0624e475c9096989b357c8a49073210238947408a1b150636cc2e88fef1a6a31348a4907321022d1466b8e251b6617447f78e8114360b8c7b68c5b1e3236ac88c8cc719a638145d585331ae2361c6c2909f1c71313672e87b5127231346c2912917ba41dc7b68ca11f02349468583371c9144662698b7d0466329c88c8b331662400c380836f1af640ac7b8844f1eca2f2c35691631c5944662698b7d0466329c745911914aa06fc825883b1ee22eb2839ce8114362d3c7e08c5f19da43627aacd851d02286c5a78fc11502317c79c8ad919da3d527c0ce81121e33447e78d710d4a05f4774882f1bda400c8008b7f1a2642548468fb6a13f3fbc7b6909f22be3892564c5f715922bdc7565149a2923a0450d8b4f1f82317c5408f390f7633b47a2509f9fde3db47408a1b169e3f0462f8a811546321c84f8ad7162e309469251499fde34d48a48e5d1d02286c7128f8119da41ca7c0ce811c4a3fbc69a91491cba286c6d98f811c724372654cca917962de285fcd251fb9390e6c78f9d173237fa8a4d14905c6420261acc971fba423484a4ff3a12a37347ee8c071eb234b28a4ce251fde36cc2e88e071eda45247f9912922be30d28a4d0811b6645246738e8114363fbc7b68c5b1c4a322c7218d0b217e38e486e8ad514c217642698a83181e33dc14c898b194a374c7bf8f0b19be357c0438ce294c33a0450d8f191b5542fe62d8add217e29828a4cfef1eda389469a8e811436397477c91491f0234ca74ccfef1a6a39747408a1b1eda36dc5e08a4b1d313aa6645912c9d573aac5eb8ea89d9b20e429f8ecb1d9a1f1468c4e1b9c363fda784cf0916b22d5c7784f0996162d4c5a88ef09a0f318c6834f178ba2381c6cd5089990a4222683c4491a0d29ee53d89131d452f0e5c1833f178644f43808ded1af63c5c00782e1200e3c245fe91231ed53c5e0b380891ed53ae63da8c4c9fcf39748af90449ef7286c7f8890f14ca2a0c79c8c5b18be42746768f7aa1ab324471c90d495cf09647fe508d83a2210c6924f799fe23dbc8af8d4f131e41125d5cbab1ef12fd65d58bf49f9f42347e74c15982a34127dbcfb715cd40268048d04973b2e747f34e499c923ae2761d08d1d853c6e78d8f171b31303e6078f1a955f42345574d81969236028a7cb49229d29f65a48a7ca0232d74808511da23a3412896cb5d225945165a49144a14742348514a9b953634128b2d1651e3534fe69f8f1a9bb342346ec4e61a11a3982708ce111a0943de5ce90f6993332646824c379f6e30da6e7cb5d1b9d2a165428d0498432e74610504196ba410286fd0df1a09452e5a4914aa18f2e748634bdd97ba34127c0cf811a09455684691549de72e747794e9b9f6e3a6a629d08d18a5) (ReplayFast.packedGroup 6 0x2f4c6194ca3964a04dc651916d000d2c3e6d985d11c0e366c7938b0b1b5e37b488a8b0f1ae1378667c8de11e56378c6d54f2b9e56251c5178f6c9e57286c6d985d11e5630548948ba3160e2a8c6d985d11c0e366c7da890f19a6286c5cc8cdd1d962f2c66e8a831c362b446968dc518c611248048ced1e893b2e380853f20023b2c592817d1a1637147668d0717bd3ed65518a1b1f6a3cfc70888e11b11305650d8dad1fd93cae7958d9d21a23f4472e8fed164a30546e24de39b6617446f18cd3175a22bc6698aa31672382c3408ba316062fcc60c4b39915e13ac6698a1b1b662ce450d90e91b1e42d48948ba316063da46aa8fb5212a3cfc5a08db30ba2381c6cd908d1ef12ce638082f30b3614fc8008a7902fa2ce482185a5097a37140098b2318a638e25d6cf271e5637b47488e33175a2c0c5d14de39c0e395a60ccf6902e214fc60c4bf389d62fcc1698de298a736cc2e88e071ae2366c62990a3182242347ee50879d36382260cc90f09c63062829c1d120a5304684a8d8f19ba3b2c25e8fdd1c2230448324fed9e323fac6194ff195ae36cc2e88e071b363fc47f68f6f210e3f045408b1720a52d065e98e5c9bc336cc2e88e071b81306666a8681115e3062705cbcb19ba335434086d51c1533e685b8f031d5233e46f08b4104d22a6c7848ce71a26333c5c08b43170e2f046458f71154a36ac61484d318b6303c7ce8cdf0b4a3b2c37f8dd3206e3f1c7e49031094a33b489c8d3e96832a6c67c8f091bc236cc2e88b41153633e47848de119fa40746358db30ba23b3c7038d9b14c931ae5e08db30ba2381c2ce8a9b1b3629946768efc968336ac7b88bc11c0e16746cd8b411615339e6a482691781382e31a8e0aa03b2a6c56a8abd1b6617447038d9b14ca29fc7a6901d19ce31ac6368c291e723e241578a4b1ea200f474b4f099b6617447038e569ee33c645528c289d9f2b7c6d985d11c0e366c84d8ecf1f121b4a673cad519cd404656a901119ce30a26a4cc8b225937866f08f02967b2d0c65386a909a62ecc380836f1af6351c6de8f8b089e005c7478b3d1d15378667c8be11bc235245d14de1999e2dec5c38db30ba22ab46ce8de11cba3dc41348dab1782425e6d985d11c0e366c75e81951abd378654d8db30ba22dec7038c4916822f046f08daa9ee322bc7b84ebd9e32265475e4dad9b5a425a69acdad1a6932566d68c95210d29965328f089b2336446d69172989b31346d68efea05f2a5c81750d7a1ae3132622cdad188934fe69e8d3ea09b413481450c19b5a4302894cdad225236428aad15518994276532909c9b8b2a5c6e24e7194ca39c26d9cdad1b653cfe532904d1e7d37066e08c4c9c132a5c7044dab9b5a36aa614d04d14ca30a26b8cd711b21395e72b8c4c9e8341345328f4096833134532904d1b36395c56c8a7d1852380e7f591091ea531266cd8c491dfb3134532904d1cae2b646cd8a7f15363bf47018b409ee3329c3548b4309a635347ff870106de35ec6de90e91ee23e2c2278e8f1ed22cf64668b3c97c336b46268db30ba2381c6e04ba19b9a2c0c6ff4c498c8e3122837d06f1fba2e846dc4bdb97b62f8487c4f6d9816363a5e0cdad1b6617445e08f6c9bc322bc6538ccf170e307c34089fd0e0237b46f08ceb105e2cdc4aa8b3f177a2f3466d8bcb177a27f46688f69030a3fba66dc701183e0614457906f1b9634b47ac8c069783381c6cd4cf999f22f047548cdb19f22f047548f031a2631346d68a97199e2a8c50d8db30ba23e747038e57150a36ac7228dad1436333c6788db30ba243a486785a5181d391629f8e450b4a303a722cecb19be41d46e24cdb99b636b4532904d152e364469e8ccf1e563f4479390371b6617448688d9d1a26286c58f8b1d170e39145c08b4304d206547e38ced1b123fd472d8c3320ea322c62d8bf51b8a3b046b88cdf22c9336e6038ba29c8b2a5c6d68d13191e397456a90751b8a337c76585a51b5644245424c8f9b5a31346d985d1191d2c0e6e88be1160634a2867cf69219e1bfc7658e4519b616047b550cf989a43a47b482d3199e374c8679043000e2ca47cd90d70be23082542d04d14ca2a147da8f3e964b337c59250cf9d96391466d8cdd1ed616047e44ea99e0635245d14bc199f2344c5e08b7b199a35b46f68ab31e0635245d1507f89d604742858e8e9b7b1ab46de4cf99b5a31346d985d119f241fc7548e071cad41fe6d68c4d1b6617446478dad143636cc2e8907f19f236b46d985d1219e381c6cd507f9b3a39747038d9b19da380a754cdad1b66174409782691c0e366c754907ea023430c6369010991f381c72b50cf99da1fd42ce8d5f228a433c6474c218faa01ac77b4c8fa10e3972781cc07174533e65c38cf916862e047818ca7199a08cc0978f271bda40dc8868bb31f8e323a67ccc4d1b5a286c5418db30ba22f0467c8d1d1842381c7db8af71b36395c72e8adb210e3ab462f81c919da3d1267ccdad1b6617447038c4d1cae366c50d8cf9189a36b472b8d9b199a2dec50d8b6b001e1bdc6f6913d1f3a45347798dab180e14e46e58f7b176533e65858ced1c05323e5de8fc89e0731346d68db30ba2381c6e050479746411c6af4ab3801e3c9c5b5cccd16f62daa74ccca7179628bc8278d6d215b36f43804bc19b5a31346d985d11c0e37026dbca851865)) (q (ReplayFast.packedGroup 6 0x29ec68d802b179618d484d819509a609a45a186a9221629d48868fa910920d545c98f0ca13718d45e5802b17362e645bd8ccd155a2e1c653909b178227f460f870106de37b46bd902b1f0e2cfc7c58f911a8620bc007844f1eca3dac7b08d6f200e0aac0b08b4717fe2ff47478a0d1b06407a5e4cbc919c23c825f5cb3f1e423d845f58b4711ca3ac26ffcb991815442e31a802b09a61aa48854de19a3a3ab46f08d1d1d5a2e645e18dfe9d5b2bdc56d875313623ab2799c16701123cca68bc1611a2d37866c79095218e36e2844cccd229a2aca53dcf031b66174453d90891a3a37846428add1c0e366c55791551522422468e8de114f6321456e8aaf143633e45428daa95233d4c11b8a911abd33e66f08a7b1b6633e486a8abd14362b7466a8cfd1fb229ec6128de099ab3c0c6d985d114f6422468e8de1190a2b747038d9b155e455466a90891a3a378453d8c8515ba2abc50d8aa31bc229ec56e8db319f2435450d8a83190a422468e8d65201a33f47328afd1a3a321456e900d157a42145d188c71afa30dc6af4e6595ba32147328f571e9e26b457a4aa3950a36aa66acf53046e357c6be8ba2952335f45d14a7b99f244a2844cf091e062a6c6d98de119f2356471c9089153636cc2e88e071b36378467c8a7b1ab238e46788a91178233545518c4d1b6617447038d9b15222f0467e901115fa410480a5011990a44b2626cdab189a40448618a851a2631946318b55055237146af813719be2c94003853f1b4a38dc0208f5ea11342246144aa39b3a2a8c7e74a919522457c8734a7b9b6617447038a7b1cad309656e8c851e993c9e6ba8f2694f73c0c53d8c250e6237847558add143633c466a9117189a344c83a86a519463712612ca1b1b5a37846128a9b1ee236da612cde11d5630946428afd22593d3e55e8a8315fa3d5c7328af913de3d3a612cc85174633b46124a7b94f6323a820cc85208242346d58e0b1b1d3f665418fd915fa2bdc8264a7b9b6617447038d9b1bc2286c7558aa3150a29ec7558de11d42321457e912c95472a8c7158b0a9d43321475081d11eaf2bc485b8f5694f73aac6f08db30ba233b48aa4a85a16e2a12755ccf92251378667c8de11d5629ec6d98d591c7234745d38f0894f72a6c6d98cf91d56356471c8de11a3a36746d985d11c0e366c7848a7b21e62f4c7a981c922092e9e6d985d11c0e366c5d38bc1202b2b5c6768613202a404c8798c6d020e3d4c64990d9217d3aae6f08d1d19f236cc2e88b1d163e3aac6698e07225238d45be82331cae428c6b88cc702fa400c3808ded1a8e3d8c1758017092612dc6a84e3599f2334c8948bdb1b6617447038e35180e381450d8b1f163a347472b8ad721463fc46b88cd1121e05f435290a50e020dbc7b18e231f2a37345f890f91a5224740838fdd202638442778c951cb92fc65f88bf71ded42964878cd11c8240045bf8d13214a37346d58af70ea63ab2669cd1d1b66174466991291c0e36b47bc8b7d0466395c8518d7102fa35348014f79a252286c68e8db30ba2381c6d68d9b1cae428c6b88f79121e1a9461c8db30ba2428c6b8817d15ae334c86f900106de3e545874c39987235f487b90951fba384464a8e951cb930e66e6882b20de384464a8e951cb93e5674d8e0914362a0c633908515ee2b5c551874d1f2a04746d5875318723abc1e788c715e23e248068f571e8231bc30b8f5aa1bf2bdc68988af1d5a1d4c6d54f799ef2397486f8bdd18653aae6d985d11c0e37026a8cd511d5537866f08be115c63c0c6d98cf91ab238e45d18b031526344c457894703aa36ac6ff8dd115ca2bdc3a98ead1632446a549cf091b6617445d18e071b362df467c8d591c722a4c6d985d11c0e366c5be8ca716862e246e88c872102353c750911a97132f045c487011bda351c81586ff164a371464c8d2d19b22b32549ca9317822e246f68d7b0dfe0b843098b251b8a33b487e8f5321e6367c8288b26984b2b946e88c2522364052548c89d15212a4e8408a92a23707445744a8f95ca2a3a549ca9315ae321c8af8d4f184a3d4c88d911d1a423df42f45081a2be2a42571cdb319f237846ac8e3917c236745719081180e2f6c6218d1320ae373457b817b1f6e2c648294c439b6617448408e07180e33e46f08be118863c22840cde117c242047844d9d953636cc2e88e5d1b3a450c8b05081953636cc67c8d591c72174484088af1b563a2c7038d9aa103334c54d8db31ab238e42e890811606381c6cd8a651b223a2c5e98dab02f624e487a8cd320d635fc2cd8fdd14f2425287ad0f516fe29e4170859b1af63da42878ffca1eb366c6ff90951fba12f487a86ff193636bc77e50819b6617447038c42a0cf2a6c6d985d1150629fc833908098872a6c6d98d591c72366c5328e8b1b562f4c0bd8dcd16fe29e41708d7b1886307c6248bc097a729fc56b8d811ea62f4c1ff8e9f18513a2e532825114fa29fc6c08c291f9f2f4c7a94d919b66356471c85d114ca35c46c88fcf1ea537866f08cf91e063a2c1198b7d19a644a45d18b031b5a35346b68bb3145e4322745cdb30ba2381c6e04d4d943635346d58f1904662df45a18b1f163a1c046a38f63002e124c25b8e8b03fa24542008c33209e38446c44d4d96fa334c6a688af09262a346b64de19bc23c0a7f8cdad19f244a47f88e5d17ba) (ReplayFast.packedGroup 6 0x30d489450f3a25233b461a90f29edf44a48378dcd0f8e39827f3caa1225236cc2e890d11fce3dbc8328fb11cb93f9e8948aa117ba3f9a648cc91225336b489490c10cfa454469a8f14a2a345447849129169e30a45528bc0a2a32d4c5508dad16a244a48608c3b169e36cc2e890d11e2a454478c90751b8a40bc60b8ced016e1dd46c49145180144a65a791291b5a19f46d68a1b1b6617448688ad51436333c6478d1b1bc1323e64790751b8a36b466b8299131632945a28f03191a373c8968e431a262e0c5e381471ca60b846ba8fa919823dfa56acdab1e323dbc05b8c8f1cba2b548848a84999f36b450d8ccf1d5241d46e28ca51316337c14c85a51efe3bb408c8fd11d2239f47ce8fc89bc337847214d1b9b9e3c0a754cd1b1d512d3e5a78dad19ae2d445a98db51b6617447d28f2322522dec6668bcb1b56302c41d8ae714363c648a54ae79c8636b46538c1d0e022b9a605ccd7179636ac6668b7b18162f6c74c8d8e9e47381c72b4fa59b6617447038dc09b6b36d47d28c3b1e463ef44db80670e021d445f090c1199a2dec55f8b4519523cb45d987b7122a33b405b867d1ade32748138bbb176e34047048f0916a22c6c54d8e70a18336b48609124a29736b46d985d121a233b405b867d2296459a5e5cdad19ae33345bd8ca7168a2f2c7198701205636f47b289151e512f2e5e58c0b1b1d2f6e6058bdb1f3a363c5e18adb17412f6e5ed8c071b9532a66d68cd7168a2dec6548f2d177a3cc25e5cdad19ae2d146538b7b179600ac89e870120563d925a7cb4f1b592a865508dac96a32d446d64cd799ae36b25a9cb531b5b3c246d6912b15ba29ec6468ba3216e3764557512b953644ac6148d9d173236cc6ac8e391a923c22895cdad14f644ac6d98d9d1732356471c8f2717023c22895cdab22563c22793ca7b1b5a3234793901b15aa3c225cccd9d1b6617445cc8b851c0e395a5cccb9914f6390c36785fd1ead36768948d9d21862c7c6474d9d9b3a2b7c77e8f2695bf36b456f8a7b191a3d32861cdad14f6373c7214b999b662e648618b991b6617448638b851c0e395a861cd591c722a6c8618c291e1235266d68aa504d22f02861ca7b1b5a32348618d4917023c22861cdab0ec6430c78c8c7517823bd432689551abd2e066d68a7b17022e1c6788db30ba237847ce90c904d2303c71e90d7178a2f1c6cf8cef198a43b42cd81fb155a32b47b589311f1935267848a7b1b5a346c56a8f271a922f047218ac90c26357a793cdad14f602847214b859b5a29ec5c2912b1b5644a48648de11b3e04bc79350c79b6617448638dad14f62e6468d8ad52252390c0508ac9032a357a863ce071cad2e666d98b99218e2e6458f8c8ea18f356471c90c71e113bf678490c79b6617446ce8dad1c0e2e0c67890d7198a2e8c8638aad19da3bf258fcdad14f62c7c58e8cf11b66174489591291b562e0c5e381471746431c8648e5305c2435c7078b61198a31fa864cf9d0ece213c8644e43a12a390a5cccb991b5a29ec6e78ba0973336b453d8b991b1e373c84a4dad95e236b26ecc02703063742578caf11b6617447038e5695e329ec56b8c8915e229ec6ec80271ba22e8a578caaf216f29ec85b8af11746441c7a04dd195d237426d6d09b1b5937868638ba29b5b36cc2e88e071cad426e6d9909b225229ec6d985d11c0e37046d68de11f3a34746668b7b194e2e1c53d8d1b229a3ccc68e8b7b178600ac31a913d0e0235ec8a48f87089e3fcc83f90869e67363c79990951d36382428590c91e5238cc35690ac9bc336ac7ce8de09b5b33345bd8ca71b6617447038d9b143636b45c38a7b1a362acc6f68d751f8a44f484e8b7b1f3a422284ecdab1e32427450d8feb15b244247f68c2f0b3a375a84ed09d176640dc5cd8bbf177a301468b910ca06f36ac81b8b8714363f247e38b431fda1674585509b9ab22f8471c909b1792363c53e8c49170e33345bd86a9181606145d9870121722cf2624cdab189242548638ba294fb2f246c78a9b1b6617447038d9b21362e1c6668b7b194e29ec68d8d9d14fa2bdc6d58bd9212a36248638573152a27f460f8db90e0237b46bd8bbd217220bc5f54bc99b6617447038d9b213633345bd8ca717921c046ff8ca716f6333484d8bc90e02347453d8ead15ee36ac5358d9c9bff2f646ff8fdd162629ac6d58ebd04d22f02589ca9b1b6617447038d9b1b3a2c4c0158db30ba2381c6cd909b16f636748338bcb15ee2f646ff8fdd152a24e475c8c1f1ea61c0439a90fd15a12c4e53e8daa94d700ac5354bc997362e1c53d90b922922f247b58b131abe3d647ab4ad195a2371257bcad91a3a29ec57b817b1d5e0f3c8238f591ead426e54d8db30ba2381c6cd909b1b5629f46ce8269212e2f0253eca7d15b2380c6144c4994f62b6e75686cf0bfa3d5a84dcccd16f629ec68d909b15b61aa462486a916f633345568b87194e2e6c0158fff0e0206545e48ff31f423daa624cd8f212a15cc7ff8d7b05c2367a56dd09b1b6617447038b7b199a2ab46ce8adb213636cc2e88e0716f633345568a7b1a3600ac6248bc11f72307c3808f8712aa3fca56dcd8f212a15cc6248fb91781426e6d985d11c0e366c5bd8ccd155a2e1c84d8adb1d46302c6c74adb99da2b6a751c18516792b6e56d8d9d20ce05ec751509b95b62e1c6668b7b194e))) (q (q (ReplayFast.packedGroup 4 0x3c2478b915f17823ec45f088b515322b5c85386ff18762d4454d8a7f09063ebc0918d811b56404c8a78b1118de31b4644817b149607247408d1d164a3c6a6e0cdb30ba2370466b8dad22522a847f382e3143636cc2e88b451c0e366c72b8ca716fa42548518dad194e3f9c2218c34a147428c6b88cc72232110c6d58fdd1e3239848324dc19c0e37025becdad2252329c6d985d11c0e395c7f3823316fa2d1474d8dad088630d274dd0a31d3635c47048cc702fa0b0c3618d36994f36b48948db30ba2381c72b8fe704662df4653916b183a2cc4380900319da331c88a8d709fcf286c6d985d11c0e366c72b8fe722522a846338b031b6617447038e5715ae366c668890f16fe39046d689c1186939068518d7102fa390487990451cba32844178ded2002344c7db8b9d1de605c25ced129173a2f5c7f94ca19b5a44a43528ca114363ba46768b5f1d8636ac3408c0698cf286c6d985d11c0e366c72b8fe7154244a450d8a8318ce36cc2e88e071cae2b5c6cd8b7f1b9a42147b78dad138230d27b7ce4120de3dbc5479045118e397427790129c8327046d64b7f9b5a44a46d985d11c0e395c6538b7f183a1c04720817d1ae233b488a4f17954236cc78b8f52953744a454d8e8b1b663c5a5a8cb51188a39c42e890d11e293ec64e08dac986b) (ReplayFast.packedGroup 2 0x366c6428aa115ba2af464891291b82286c5418b0719da34ac5aa900b1ba23d0457c8acf13de422a6cdcaa11b5a37048948a1b1b6617447038d9b19da2d54873904520ca0b8c4e08e5d1d2a41ba56ecdc115ba44a2642cdc1190a44a255ecabd1b8344a46d68dc11e123c5c8af8bc105c636b45a991291b82)) (q (ReplayFast.packedGroup 1 0x32145e08b5305c636b26cdcd9b1e2d2f066cd8bc096a72d445a94c85990a3ebc894515fa2be44a25a9cd9b16a630ea6cdcd9b1b6617447038e569b37) (ReplayFast.packedGroup 0 0x7848d9b22be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040060000000000000450000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040060000000000000450000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [8,34,58,66,77,100,102,106,161,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102]) rfl
