import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4555189)) (leaf 35738356211759)) (.fork (.fork (leaf 4407791) (leaf 454113813233)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4391293)) (leaf 123710025179351)) (.fork (.fork (leaf 141304358969569) (leaf 713101823203226734181224775704)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 48933972287557)) (leaf 5014110)) (.fork (.fork (leaf 469013799703) (leaf 5021876)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4588003)) (leaf 67627683438675)) (.fork (leaf 123709622509721) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4473271)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 123709622493337) (leaf 4342041)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 42817151055) (leaf 132506789388489)) (leaf 99509896388659)) (.fork (.fork (leaf 4432411) (leaf 871577492225609516479219892256)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 693292364427837482149534138376)) (leaf 46732801122309)) (.fork (.fork (leaf 464852542219) (leaf 4456841)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 57793401) (leaf 53286355050)) (leaf 134705544077493)) (.fork (leaf 48856629288) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 113810124955783)) (leaf 437603017411)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4292891)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 54139323) (leaf 140200686117023)) (leaf 4587989)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 140200551833759)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 141304358969585)) (leaf 4456887)) (.fork (.fork (leaf 58203051) (leaf 106115557138605)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4587983) (leaf 57730333745221)) (leaf 445254361817)) (.fork (leaf 132506789388457) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 140203907735759)) (leaf 615)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 46734412161093)) (leaf 58384669))) (.fork (.fork (.fork (leaf 54696447) (leaf 1109252612881106658073752371264)) (leaf 4407719)) (.fork (.fork (leaf 70927023825015) (leaf 95115071037483)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4342045)) (leaf 124808194449539)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4374849)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 87421577420827)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506001) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 57252663)) (leaf 131407143526567)) (.fork (.fork (leaf 136905372803241) (leaf 130306155323469)) (leaf 56138415))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332555735117)) (leaf 443509318355)) (.fork (.fork (leaf 34638307647527) (leaf 99517815234611)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 432904823479)) (leaf 141304358985975)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 141304358904033)) (leaf 4260225))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 112705378295821)) (leaf 4342043)) (.fork (leaf 62127843385361) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 472235418401)) (leaf 72019286728707)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4571571)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4424193) (leaf 1238016210762704572061983604852)) (leaf 4407743)) (.fork (.fork (leaf 129207986053219) (leaf 138003542139035)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 66524816023605)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 18144022454287)) (leaf 4309291))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4489713)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4555177) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141304358985967)) (leaf 123709622493385)) (.fork (.fork (leaf 31339772813353) (leaf 985462537371051437238592258062)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4538837) (leaf 127004935774343)) (leaf 35737953542169)) (.fork (.fork (leaf 439213826761) (leaf 4555255)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 34638307647519)) (leaf 68725718556749)) (.fork (.fork (leaf 136905641205941) (leaf 4268551)) (leaf 4555191))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 140204444672215)) (leaf 85214231765019)) (.fork (leaf 583) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 58384719)) (leaf 141304358772929)) (.fork (.fork (leaf 4571573) (leaf 58384737)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4325757) (leaf 4407723)) (leaf 131407277777123)) (.fork (leaf 713101823203226734181224742928) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 54712833)) (leaf 52822711)) (.fork (.fork (leaf 53008689) (leaf 141304224768237)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4506083) (leaf 72019286745091)) (leaf 4571537)) (.fork (leaf 70926889525345) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53188935)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 66526426882073) (leaf 767577834835439091427274276902)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4506095) (leaf 42280214599)) (leaf 4260193)) (.fork (.fork (leaf 56187573) (leaf 1228113899115955198962762645616)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 134702322327605)) (leaf 135805189939383)) (.fork (.fork (leaf 4227457) (leaf 35736342732825)) (leaf 57269049))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 40266702889)) (leaf 39035280089091)) (.fork (leaf 4538777) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4538829)) (leaf 54532587)) (.fork (.fork (leaf 130307497500845) (leaf 649)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4506097) (leaf 43891023967)) (leaf 136904835801289)) (.fork (.fork (leaf 464449839883) (leaf 30239724199943)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 455858856691)) (leaf 4210987)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 57629541)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4538779) (leaf 1084509830141125496230477217846)) (leaf 4596271)) (.fork (leaf 4497955) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 62127843418185)) (leaf 57449295)) (.fork (.fork (leaf 135805190037703) (leaf 461630923525)) (leaf 4473301))) (.fork (.fork (.fork (leaf 475054334761) (leaf 123709085573325)) (leaf 4407783)) (.fork (.fork (leaf 641) (leaf 54499815)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 85218258280459)) (leaf 29140078370853)) (.fork (.fork (leaf 457201197817) (leaf 443777786579)) (leaf 4325657))) (.fork (.fork (.fork (leaf 476933612333) (leaf 35738356146207)) (leaf 127005875314855)) (.fork (leaf 53959077) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 54893079)) (leaf 35736342732817)) (.fork (.fork (leaf 51407077454) (leaf 4358443)) (leaf 4309293))) (.fork (.fork (.fork (leaf 58384681) (leaf 4473337)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4260191) (leaf 4473257)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4456895)) (leaf 134702322458677)) (.fork (.fork (leaf 99516339658901) (leaf 132506252353737)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4292987) (leaf 447939044063)) (leaf 1153833264669796396540917596242)) (.fork (leaf 91818818592899) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 950815326183454880137596502112)) (leaf 635)) (.fork (.fork (leaf 35738356211743) (leaf 21442020302851)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 460020114175) (leaf 136904298930391)) (leaf 58006419)) (.fork (.fork (leaf 58022805) (leaf 132507057823917)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4538781)) (leaf 54494462076)) (.fork (.fork (leaf 444985893593) (leaf 16516641038191779955)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4456857) (leaf 66526963769429)) (leaf 461765157637)) (.fork (leaf 70927023611969) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 99513654517813)) (leaf 4210967)) (.fork (.fork (leaf 54663675) (leaf 34636696870927)) (leaf 4571535))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 78624276406403)) (leaf 4588001)) (.fork (.fork (leaf 137997098901619) (leaf 4489665)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555249)) (leaf 140204578857083)) (.fork (.fork (leaf 4276565) (leaf 464584073995)) (leaf 4571563))) (.fork (.fork (.fork (leaf 4424185) (leaf 119311307448473)) (leaf 4391251)) (.fork (leaf 4243835) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66527500509225)) (leaf 132507057627309)) (.fork (.fork (leaf 4424177) (leaf 53332287348821)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 70927023743041)) (leaf 4530727)) (.fork (.fork (leaf 132503030833297) (leaf 70926889590881)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 475188568873)) (leaf 52229017165851)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 66528037642313)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1257824460501553204927940493436)) (leaf 101717107974313)) (.fork (leaf 1223161534422098876556561989742) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 140204578791547)) (leaf 68726792233005)) (.fork (.fork (leaf 53205321) (leaf 48934106112023)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4358523)) (leaf 4210999)) (.fork (leaf 1228113899115946189564484649072) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 72019286777859)) (leaf 4522397)) (.fork (.fork (leaf 4571549) (leaf 118207768879239)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4325685) (leaf 4342039)) (leaf 123709890928845)) (.fork (leaf 136905372803273) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 767577834835439091427274178582)) (leaf 4391247)) (.fork (.fork (leaf 57056031) (leaf 105015642841255)) (leaf 4424093))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 135805324288227)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 4407767) (leaf 66528305913909)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 116008879808643)) (leaf 4407759)) (.fork (.fork (leaf 141304224751841) (leaf 4505991)) (leaf 4391281))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 55237185)) (leaf 122608365592731)) (.fork (leaf 18143888236565) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 440556167885)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 136904835915945)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 101717107974297)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4456905) (leaf 33538661785629)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 53689057392)) (leaf 129208120270947)) (.fork (.fork (leaf 48051224604) (leaf 4440525)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4571523) (leaf 55630449)) (leaf 99513654485013)) (.fork (leaf 55073325) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4456911)) (leaf 68727329169461)) (.fork (.fork (leaf 53017886822) (leaf 53332287299657)) (leaf 4440493))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1188499817268455151218130681952)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 53823291506) (leaf 1188490447982663666200514658400)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 136905775325399)) (leaf 4505993)) (.fork (.fork (leaf 132506789404841) (leaf 46173003905)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 56154801)) (leaf 931005867666333555936184696888)) (.fork (leaf 655) (leaf 926053502972490749277473914934))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 47782756376)) (leaf 139103053652125)) (.fork (.fork (leaf 4243837) (leaf 990414902064898750246649167888)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 990405230067978467210733617168)) (leaf 130304007577645)) (.fork (.fork (leaf 128108608643271) (leaf 841863304062557166928214392852)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 56695539)) (leaf 98416693764227)) (.fork (.fork (leaf 50601672770) (leaf 54843921)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 46574649350)) (leaf 139105067163771)) (.fork (leaf 4276533) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 26941055115281)) (leaf 455456154355)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 105014032031887)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 70926620958809)) (leaf 70926621139049)) (.fork (.fork (leaf 44535523123217) (leaf 51129505521691)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 911196409186092210184164016176)) (leaf 127008023044231)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 950815326183454880137059500096)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4325659) (leaf 57072417)) (leaf 138004616012003)) (.fork (leaf 53332287348809) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 51132995575837)) (leaf 4227373)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 99509359386645)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 39058595863)) (leaf 46843117578)) (.fork (.fork (leaf 4358441) (leaf 112705378295877)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 119310501748873)) (leaf 98)) (.fork (.fork (leaf 44) (leaf 140203907735783)) (leaf 58384727))) (.fork (.fork (.fork (leaf 450892194535) (leaf 67626072694811)) (leaf 990414901474535384244131266576)) (.fork (leaf 140204713140347) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4260121)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53565813) (leaf 53331750395921)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 48934106603545)) (leaf 114912455172233)) (.fork (.fork (leaf 4588017) (leaf 11545744547843)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1143923699357457876775989264462)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 575) (leaf 61027123585063)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 76424849481731)) (leaf 55958169)) (.fork (leaf 4522457) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4506027)) (leaf 4538839)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 138005018534011)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4588005) (leaf 139105067032699)) (leaf 454248047345)) (.fork (leaf 68727597867061) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 132506252353741)) (leaf 121509793849421)) (.fork (.fork (leaf 112713566101581) (leaf 1158785629363652716749034913876)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4440571)) (leaf 103915996749877)) (.fork (leaf 4358505) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4334095)) (leaf 4424149)) (.fork (.fork (leaf 70926889525313) (leaf 53221707)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 467537224469) (leaf 53385567)) (leaf 69823350956063)) (.fork (.fork (leaf 113809185431687) (leaf 57432909)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 123709890863261)) (leaf 58186665)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 112707257475149)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 52642485)) (leaf 141304224555201)) (.fork (leaf 132505178595533) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 827006209981051255601953849358)) (leaf 141303956300021)) (.fork (.fork (leaf 56548065) (leaf 30239724216359)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 441898509007)) (leaf 120407194820635)) (.fork (.fork (leaf 4243811) (leaf 103916265447477)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1084492905179650891422031331382)) (leaf 137997233119347)) (.fork (.fork (leaf 137997233119323) (leaf 99509896421429)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 140202833862863)) (leaf 56892171)) (.fork (leaf 58384761) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 125906229502117)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 55614063) (leaf 140200686117047)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53331750363153)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 122609976598687) (leaf 123709085573321)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 460154348287)) (leaf 138005018599603)) (.fork (.fork (leaf 53795217) (leaf 123710025113807)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1143928535577249675704961974350)) (leaf 66526426882133)) (.fork (leaf 473577759523) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4211027)) (leaf 4309361)) (.fork (.fork (leaf 453979579121) (leaf 1247920940039705221737177874552)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4489723) (leaf 58384753)) (leaf 121510330736837)) (.fork (leaf 110511187435657) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4292929)) (leaf 139103322218701)) (.fork (.fork (leaf 53332689936415) (leaf 836910939368709853920291733522)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4571585) (leaf 123709085556937)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 56335047)) (leaf 123710025162959)) (.fork (.fork (leaf 44535523156041) (leaf 62126769446957)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 673) (leaf 4522393)) (leaf 4440573)) (.fork (.fork (leaf 53332690018391) (leaf 56515293)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4342021)) (leaf 457066963705)) (.fork (.fork (leaf 70926621024345) (leaf 1208304440598833875863278780520)) (leaf 54335955))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 70926621089889)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 70926621089897) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 17044242358287)) (leaf 24740152582149)) (.fork (.fork (leaf 136905775554777) (leaf 56875785)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4227393) (leaf 466060649233)) (leaf 4276521)) (.fork (.fork (leaf 4588027) (leaf 4407779)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 123709622395033)) (leaf 4440531)) (.fork (.fork (leaf 4522451) (leaf 4309347)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 122) (leaf 4243741)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4555201) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 132506789404873)) (leaf 56531679)) (.fork (.fork (leaf 67626206978075) (leaf 135804116164807)) (leaf 53582199))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 891386950410734484999266664520)) (leaf 53332555767885)) (.fork (.fork (leaf 4522497) (leaf 136904835899561)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 846815668756404478836625522758)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 34636696870935) (leaf 66524279119897)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4522453)) (leaf 4456927)) (.fork (leaf 30238247673863) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 124808731320451)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4358513) (leaf 117110136348821)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 124807791796355)) (leaf 436126442177)) (.fork (leaf 4227417) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4555259)) (leaf 4309253)) (.fork (.fork (leaf 4374789) (leaf 110512261243017)) (leaf 4456919))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 43435608825863)) (leaf 18144022437905)) (.fork (leaf 871577492225609516479488393248) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 41743278143)) (leaf 4260215)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 42334217674757)) (leaf 4456943))) (.fork (.fork (.fork (leaf 52828443) (leaf 48930482233367)) (leaf 70926620958785)) (.fork (.fork (leaf 35737416622125) (leaf 112713163448397)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 128108474425541)) (leaf 54303183)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 121510330736797)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 85222151577731)) (leaf 822024830477183337389646970892)) (.fork (leaf 76425118900227) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 43354087511)) (leaf 80814775779332)) (.fork (.fork (leaf 107211712913411) (leaf 15971647750865510403)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 55974555)) (leaf 136904298930377)) (.fork (.fork (leaf 4374813) (leaf 657)) (leaf 4555199)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 118210990497927)) (leaf 4391267)) (.fork (.fork (leaf 99515801968661) (leaf 53762445)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 118209782145159)) (leaf 103915996995637)) (.fork (leaf 46734143692805) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 54319569)) (leaf 121509793341517)) (.fork (.fork (leaf 4440533) (leaf 16084304263614980227)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 2698708711537573147103288501221146424141955106)) (leaf 69827243532351)) (.fork (.fork (leaf 127007083520135) (leaf 1105924)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 26941189365801)) (leaf 645)) (.fork (.fork (leaf 4276505) (leaf 4366867)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 136904835670185)) (leaf 114912858317001)) (.fork (leaf 136901614297269) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4407707)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4292909) (leaf 133606435217507)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4260137) (leaf 133605898084451)) (leaf 58384685)) (.fork (.fork (leaf 52212482138) (leaf 140204577906811)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4424137)) (leaf 134705812644067)) (.fork (.fork (leaf 117111747322053) (leaf 125909316690019)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 14844950634499)) (leaf 841863303177095435342177665044)) (.fork (leaf 101716973494325) (leaf 1104319288916514748262167855166))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141304224751857)) (leaf 100615985488007)) (.fork (.fork (leaf 136901614280873) (leaf 67627817787491)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1025081454921766890906921844766)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 119311441666201)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 53328528793617)) (leaf 4227353)) (.fork (.fork (leaf 461496689413) (leaf 62125695688749)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4325761) (leaf 4440477)) (leaf 66527500640329)) (.fork (leaf 58399683) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4440499)) (leaf 138004481663099)) (.fork (.fork (leaf 7194383321030331514884) (leaf 577)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 57809787)) (leaf 133605897429091)) (.fork (.fork (leaf 448207512287) (leaf 109410601984131)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 140202699579599)) (leaf 58384717)) (.fork (.fork (leaf 58384725) (leaf 4506057)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 97318390276241)) (leaf 42336097181701)) (.fork (leaf 841863304062539150880236142612) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 122609976631495)) (leaf 80823433846787)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 445120127705)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 478275953455)) (leaf 140202833862815)) (.fork (.fork (leaf 123709890896077) (leaf 7129)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54155709)) (leaf 99509627953173)) (.fork (.fork (leaf 57662313) (leaf 4555261)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 57990033)) (leaf 136905372803301)) (.fork (leaf 101716972740661) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 226)) (leaf 35737416605737)) (.fork (.fork (leaf 623) (leaf 72018481422339)) (leaf 55433817))) (.fork (.fork (.fork (leaf 51809779796) (leaf 841863304062557166928214507588)) (leaf 87421443301511)) (.fork (leaf 121509793800269) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4309289)) (leaf 35736342749201)) (.fork (.fork (leaf 53330676293663) (leaf 34637770743847)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4538769) (leaf 103915728511021)) (leaf 452368769771)) (.fork (leaf 85214231748619) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53328528777233)) (leaf 61026049810471)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 92919001325703)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4489629) (leaf 92919001391241)) (leaf 45501833335)) (.fork (.fork (leaf 45636067449) (leaf 4489631)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 69825498701903)) (leaf 99517413531813)) (.fork (.fork (leaf 4210971) (leaf 4260209)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 57285435) (leaf 109411541508227)) (leaf 851768033450251791294591041608)) (.fork (leaf 1188499817268455153417153937504) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66528440148023)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 120407060602907) (leaf 85221748859011)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 470893077275) (leaf 95118293082253)) (leaf 4292939)) (.fork (.fork (leaf 29138736029701) (leaf 473711993635)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 43433863553039)) (leaf 132505178546321)) (.fork (.fork (leaf 4292907) (leaf 53332555702301)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 66524279136309)) (leaf 52231030431771)) (.fork (leaf 4424105) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1242968575345848894931856703606)) (leaf 4342105)) (.fork (.fork (leaf 118208171532423) (leaf 673482905652448238364382052364)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4506029) (leaf 931005867666333557035696324664)) (leaf 43432789811215)) (.fork (.fork (leaf 31339638497305) (leaf 732911281978543932467369508872)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1208304440340565946931072008296)) (leaf 4506061)) (.fork (.fork (leaf 647) (leaf 4260135)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 443375084243)) (leaf 58383297)) (.fork (leaf 4211023) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 132506252353681)) (leaf 114912724033613)) (.fork (.fork (leaf 47834058006599) (leaf 137996964618331)) (leaf 4268551))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 1049828770395719859609753681960)) (leaf 4358525)) (.fork (leaf 631) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4211043)) (leaf 53332690001951)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 137997098901595)) (leaf 5021748))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4227369)) (leaf 4325755)) (.fork (leaf 121506572230797) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1010224359954776731096469012504)) (leaf 35737953558581)) (.fork (.fork (leaf 131406606491791) (leaf 141304224686305)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 138004750229731)) (leaf 4555181)) (.fork (.fork (leaf 4235779) (leaf 87421711769627)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 467671458581)) (leaf 136905372803303)) (.fork (.fork (leaf 4489679) (leaf 812149115899509319876720754696)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 56367819) (leaf 1163730740281207899548793618518)) (leaf 673482905652376172523805573128)) (.fork (leaf 85214097530891) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4505987)) (leaf 55401045)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4522395)) (leaf 54680061))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 51132727140421)) (leaf 448073278175)) (.fork (.fork (leaf 58384693) (leaf 49259331630)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 132504104607917)) (leaf 95111849811981)) (.fork (.fork (leaf 140204578660475) (leaf 29139004465157)) (leaf 4325717))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 107212249784323)) (leaf 4456953)) (.fork (leaf 47830836371463) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 54628696190)) (leaf 86322065793051)) (.fork (.fork (leaf 57465681) (leaf 140204578889967)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 455724622579) (leaf 85214097530899)) (leaf 106114751766673)) (.fork (.fork (leaf 53332555767837) (leaf 85218258296859)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4571565)) (leaf 4587977)) (.fork (.fork (leaf 4530727) (leaf 643)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 53926305) (leaf 61027123585067)) (leaf 653)) (.fork (leaf 56908557) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4473299)) (leaf 4424169)) (.fork (.fork (leaf 53330676293661) (leaf 125908377215173)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 42145980485) (leaf 688339999733990172990103502854)) (leaf 110512261111943)) (.fork (leaf 4407711) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 95118829920301)) (leaf 57088803)) (.fork (.fork (leaf 57105189) (leaf 633)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 114912724066501)) (leaf 91819355463811)) (.fork (leaf 101716973658265) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 84122371432583)) (leaf 473846227747)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 625)) (leaf 4227333))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 100615985504407)) (leaf 56171187)) (.fork (.fork (leaf 68727060930605) (leaf 4292941)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 452637237995)) (leaf 53331750395977)) (.fork (.fork (leaf 62125695672361) (leaf 53025075)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 134702859460661)) (leaf 469282267927)) (.fork (leaf 4260169) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 29140078338053)) (leaf 4424161)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4571575)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 53598585) (leaf 70925010280481)) (leaf 4325661)) (.fork (.fork (leaf 120406926319643) (leaf 53975463)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 48934106505287)) (leaf 54876693)) (.fork (.fork (leaf 127008828317795) (leaf 138005287166179)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 43431850270727)) (leaf 4456921)) (.fork (leaf 935920755438411884356153589818) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 66528306077785)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4424089)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 985452865374135659451705769998)) (leaf 127008023060679)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4407695)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 70926084087873)) (leaf 53778831)) (.fork (.fork (leaf 4473239) (leaf 113810124972175)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 112711552868493) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 133606166782051)) (leaf 434515632827)) (.fork (.fork (leaf 4276503) (leaf 55040553)) (leaf 4407803))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 451026428647)) (leaf 4522491)) (.fork (.fork (leaf 118208171548823) (leaf 4555257)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 29139004497941)) (leaf 55253571)) (.fork (.fork (leaf 51132995575877) (leaf 737863646672391243276268879882)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4538849)) (leaf 95115071070253)) (.fork (leaf 138003407855771) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4587991)) (leaf 135801968320663)) (.fork (.fork (leaf 44964896879) (leaf 469148033815)) (leaf 671))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 141303956250849)) (leaf 136905775440087)) (.fork (.fork (leaf 136905775308983) (leaf 1129071441495734758279226654792)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 112706183602245)) (leaf 62129453998121)) (.fork (.fork (leaf 70927023349823) (leaf 86322064891931)) (leaf 56351433))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4243717)) (leaf 4473241)) (.fork (leaf 140204578824383) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 38521659407)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4489697) (leaf 4563499)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4292893) (leaf 762606125262424593148619816980)) (leaf 4260161)) (.fork (.fork (leaf 123709085556881) (leaf 56924943)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1138976170883411369896697168012)) (leaf 4489643)) (.fork (.fork (leaf 4555179) (leaf 120406926254107)) (leaf 172))) (.fork (.fork (.fork (leaf 4374827) (leaf 1267728283084220674327277469824)) (leaf 55056939)) (.fork (leaf 95111849844781) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1124119076801887445271303995462)) (leaf 69826572574767)) (.fork (.fork (leaf 4227361) (leaf 58219437)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 140204578824415)) (leaf 439079592649)) (.fork (.fork (leaf 57613155) (leaf 53332287348761)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 136905775440055)) (leaf 4497955)) (.fork (.fork (leaf 99509896388629) (leaf 693292363247137775041065943048)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4489645)) (leaf 4210959)) (.fork (leaf 83022322917507) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4243797)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 92918464454791) (leaf 97318389293101)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 55450203) (leaf 119311441764563)) (leaf 629)) (.fork (leaf 4227405) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 137997233135739)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 112707257344069) (leaf 135805726941411)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4358445)) (leaf 599)) (.fork (leaf 48933703852101) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 87421577519247)) (leaf 52883652708)) (.fork (.fork (leaf 57729796874309) (leaf 53328528744465)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4276485) (leaf 67627683438643)) (leaf 87420906365063)) (.fork (.fork (leaf 443643552467) (leaf 141303419248833)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4407687)) (leaf 4301323)) (.fork (.fork (leaf 4473321) (leaf 53332287234073)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35736342749209)) (leaf 123709622509769)) (.fork (leaf 931005867408065628105368862776) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 139104933028021)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 4374801) (leaf 139104664461493)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 30239321546759)) (leaf 45631544647683)) (.fork (.fork (leaf 4325697) (leaf 585)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 42951385169)) (leaf 48934106603603)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4465183)) (leaf 55024167))) (.fork (.fork (.fork (leaf 48453926946) (leaf 438945358537)) (leaf 30238650343447)) (.fork (leaf 130) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 476665144109)) (leaf 4243763)) (.fork (.fork (leaf 17043571204103) (leaf 2163392811492445440261135065858036871672676356)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 4424189) (leaf 4456951)) (leaf 639)) (.fork (.fork (leaf 128106594902153) (leaf 931005867666333557036501762104)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 679)) (leaf 57645927)) (.fork (.fork (leaf 4587981) (leaf 58039191)) (leaf 55827081))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 62127843434573)) (leaf 70927023743073)) (.fork (leaf 99517816021045) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1247918824308831417896466317432)) (leaf 66526426767385)) (.fork (.fork (leaf 42334217707533) (leaf 1049843277800703140339202981928)) (leaf 4506085))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 26)) (leaf 51944013910)) (.fork (leaf 437334549187) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 127008962797667)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4456839) (leaf 58384705)) (leaf 53002939))) (.fork (.fork (.fork (leaf 49796268086) (leaf 141303956299993)) (leaf 4555235)) (.fork (leaf 1163737994057491022556762914902) (leaf 136905775554793))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 5014111)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 4588021) (leaf 136903762043093)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 673482904471784551806394269704)) (leaf 61026049810447)) (.fork (.fork (leaf 4489725) (leaf 4260113)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 48933972287513)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 44535388905489) (leaf 1010224360840251973481320742936)) (leaf 4506063))) (.fork (.fork (.fork (leaf 54352341) (leaf 16408554645524209763)) (leaf 1188499817268446144018875940960)) (.fork (leaf 16079734143533146123) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 112705109844037)) (leaf 4522421)) (.fork (.fork (leaf 58384665) (leaf 1109271653573455062323789299776)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4563499) (leaf 47830836387863)) (leaf 114912724066449)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4456849)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4407683)) (leaf 70926889607285)) (.fork (.fork (leaf 70926889607261) (leaf 47380054034)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4571561) (leaf 16516702610843853027)) (leaf 250)) (.fork (leaf 4473315) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 55810695)) (leaf 4309265)) (.fork (.fork (leaf 4325683) (leaf 70927023808609)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 16084238292916330507)) (leaf 4456961)) (.fork (.fork (leaf 136904298930329) (leaf 106115288703129)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4465183)) (leaf 464718308107)) (.fork (.fork (leaf 4440475) (leaf 140202699514015)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 127007486189767)) (leaf 53942691)) (.fork (leaf 4424129) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 50467438656)) (leaf 139100905971885)) (.fork (.fork (leaf 105014032031895) (leaf 4440501)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 50064736314)) (leaf 53330676293649)) (.fork (leaf 141303956250817) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1158785629216065251710269030484)) (leaf 66526426865737)) (.fork (.fork (leaf 66526426865689) (leaf 437468783299)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4555237)) (leaf 911196409186092209084383756336)) (.fork (leaf 665) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e46b3cac31acb18f457f4d63941a119a6b0cd510752031c42287a30c7a1b2c57f8c6b04f235726afca530d820b226aeca871aba2dac5b689e50aaa023c2784d5d9a4626340818891011e27945b885549a7b349459982a103521e2c6994d5b9aae35446ad85bf158618f44a680c71a6a2bfc13c808f1a7a15545ca8c65058934f639485bf158618f4063894d1a79356e6a88d57129a16fc0638b99173e35661628c610d95355e3948d51846a35564868279150e354c6aa8b6d16e235426aacd5505e22024486836f04f22b7c0478c330aa9355608184f1131a348c5b589e5185a30bc2aa8adf0dde0dbc4044d5396de2dcc6a8cb231a4627946a7c8911319353618c8407095d352e2c3889a9a93129c1d4812110462ca432d80e114ce03e44bf4d47894e31b46338d469a7f26543448a17113634fa6a3cb4700721adc6a2c6cb172a0b126a1c4670aa935060c584fb0dea161c69fc40f1966089269ec6cb1a6a31ac57f855504f2023a69dc27b00d534de5408d369a731bac69bc81f090134d669a8b95173a0b146318ade9a6b1b2c6308c69058a2e5c56f4d3399f63404698c499181e20ea697cc11182a34b624c8cf9107534ae6958cc1138134ae1928c11138233f424c4d29955e349e51b8d2596660e4a691c7810ca534863c685de9a3f0e5c2ef4d1d926e177a68dc1ad0bbd346651d85de9a2f1a942ef4d159062177a689c4910bbd344601f85de9a1f2bc42ef4d0d8eae177a685c2610bbd34262ef845303b9341e2ef8a7503b934162ef82db03b9340e2ef887903b934062ef84d903b933fe2ef897503b933f62ef85e503b933ee2ef81e303b933e62ef83d503b933de2ef84ad10e533d62ef80cb10e533ce2ef8ac710e533c62ef872d10e533be32686d699db092436b4ceb8fba1b5a674c4390dad339e03086d699cb2c6436b4ce390e61de42ef4ce190e6246c2ef4cdf90e616542ef4cdd8c5e21ca66dc22910e53366208887299af2bdc4394cd58eba21ca669c36510e533464828872999f15c44394ccd910621ca665c4e310e5332607a8872998f1ee44394cc590e6258c26a4cc390e6074426a4cc190e6298c26a4cbf90e60b1c26a4cbd90e6219c26a4cbb90e6131426a4cb990e62b8c26a4cb790e61d2c26a4cb590e60d4426a4cb390e623bc26a4cb18bbe07ec0754caf8bbe0f9c0754cad8bbe006c0754cab8bbe2d440754ca990e621f41e74ca790e613841e74ca590e603cc1e74ca390e625f41e74ca195421b5a64fc3390dad327646d86d6993714ec36b4c99829a1b5a64bc9d30dad325632186d69927102436b4c918dae00f416a4c8f8dae23ec16a4c8d8dae159416a4c8b8dae05ac16a4c898dae27cc16a4c878dae199416a4c858dae01e416a4c838b0a03aa640c18901d531fe50a80ea98fb1a1c0754c7b84fe03aa63cc80f01d531de1f580ea98eb00840754c73897a03aa638c0eb15ae25ba637c0eb068e25ba636c0eb0a9a25ba635c0eb13c225ba634c0eb0c9e25ba633c0eb049625ba632c0eb087625ba631c0eb00c625ba630c0eb163625ba62fc0eb110a0f3a62ec0eb09ca0f3a62dc0eb01ee0f3a62cc0eb13060f3a62bc7a10dad31561d386d698a7252c36b4c51879e06e40754c4f879e292c0754c4d879e1ad40754c4b82020f3a624c98b079d311e2fd83ce988b07f41e74c4387d20f3a620c01d079d30fe5a983ce987b1ecc1e74c3b876e0f3a61cc959079d30de1e789db000130d61e78243000130ce1e78433000130c61e7805b000130be1e78773000130b61e78383000130ae29181dc985304cc0ee4c278eb60772612c36103b9308e16f81dc9843137c0ee4c1f83ba2d8c2ef4c1d83ba1efc2ef4c1b878e077260cc1dd14d6177a60bc1dd059a177a60ac1dd099a177a609c1dd15d6177a608c1dd06b2177a607c1dd11ee177a606c1dd121e1352605c1dd0b021352604c1dd030e1352603c1dd14261352602c47905a9300e38082d498030c1c16a4bff89aa154c4394bfd84a213525fdc1dd029e25ba5fcc1dd13aa25ba5fbc1dd0c8a25ba5fac1dd047a25ba5f9cb4505a92fc60c782d497df287416a4bed8d1a0b525f5c28705a92fa640a82d497cf11cc16a4be595260b525f1c6fb05a92f8618182d497bf228c16a4bdd85aa01f436b4bdb85aa29dc36b4bd98dba0b525ebc2d509b61b5a5eac2d50bce1b5a5e9c2d503ca1b5a5e8c2d507ae1b5a5e7c2d500121b5a5e6c2d516c21b5a5e5c2d501c61b5a5e4c4a905a92f1e2e5896e978b071c4b74bc394b225ba5e0c6c712dd2efe15e896e977b21744b74bbb897225ba5dcc0d512dd2ede568896e976b1ce44b74bb380ba25ba5d8cb1512dd2ebe3ba896e975b0e144b74bab92de02740754ba992de2a5c0754ba78dfe25ba5d2c96f115203aa5d1c96f022a03aa5d0c96f0c1a03aa5cfc96f07e603aa5cec96f005603aa5cdc96f167603aa5ccc96f073603aa5cbc96f127603aa5cac96f0b6203aa5c9c96f0a9e00025c8c96f13c600025c7c96f0ca200025c6c17905a92e2e50182d4971319d416a4b8784de0b525c2c7ff05a92e0e22e82d497030004373896e96ff16240004b7d943200025bdcb3500012de600089b5079d2dde0008623079d2dd600088f9079d2dce00089f1079d2dc60008663079d2dbe0008451079d2db60008077079d2dae0008a73079d) (q (ReplayFast.packedGroup 6 0x58444385d7098d3bf6263816100dd3bee67f8d09093235364e08d251a9a1902755ceab05313be662f8ca9195e33d40f34ef7821a297277acd7504ad3bce5338ef19046038432d8b289ddf226c2e64d2b8476052c69584ae9ddb0fb41df4eeb8d963b6c4bf4ed3810a2c5c76987f89dd304342074ee79c9a13da772c6cf1dc72b9412c8ee18f0a120c6ab4edf9646279276eccc113813b6e72b851110462ca432d80e114ce03e43fe822d0c6219cc2738887078a175c43484c711e20584224806f033e1a74554830f00721e8c2538ac3028e18f469a8a0d1a862b7c57f82791d320b9276cc173010628a424e8ed7934a250a76ac5c903bd3b4e45f83449da3232c1344ecf9cf61eda766c3c913a13b2e29c81489d37315474d4ec99bb6076a763c15f02613b164bf81ef110e259a75dcebb16d627942788d5b0a22208c594865b01c2299c07c897e9d87307422b4ec19bba32e41df87b706822b3c46f86251b9a31346288c929ac335446b087a315be31a43654ebf8bba30f41684ebd9706387c1c88bb7833a2edc14a4ebb9a4626340818d5b0a22208c594865b01c2299c07c897e9d73399c56f4eb7958616fc2888eb5904625fc59480f90cb6299c0704eb3985a1552758caff1ace3abe31e884505893ab614c8eab9652196c0708a671d5303e44bf4e739ce62da2753ce3d05c627646ea816e9d4b0f4474b81d29d473a3c4e84ea194ae212274fc3dd02be279a6a9ce0712d5350e5ba8d431aa53a766e182f3114e111269ac3a90eca108431e8ac3108a1e8c69a4e9b8e9e074a74ccc31186a357274bca5703e53a0e62a83571d2a3a0c1644e9598aa33bc276835711ad3a4e74188d69d2336245e78b8d17e62ea433080750236091444b8d809d1f0f245b44e8d917e2b12745c1490a72195a744c20313262b3c3f3859e9d0f0fb42424e8594ae0f72741cac5117e2d7a740c5c90be139fe3a788d69cfb0d1473dc8bf044539e611188bf0bb539de3f389e7159e295c4c983dd040637a43644e758e7639ce1e480149ce30f8429c800e9cdf2da41e48b589ac730dc61a8adf16ea2e746a985551ac6119c69a8a0d0f4639ac3b24e6d95fe2b7a6b3cb95172e1b2c56f87a31acd39ae561863c9cd335442df8511039d399e57f82789aaf073c4d581bb1aad399665c8cbf081e089450b810c9a5727046608cfd1a0634ac72c883b181e30547314d2b8f52146415086a30632101c6954e6389320c946928e618632101a72fce591075352e65c8cbf1a9539761508319080e12bc2148641159227045a58cfd1cb7146435184989cb32ccc3c54d259a4a06a2693cd270161395e4a68d569aa3031c6a84d55939e355272ac781145d394e0568aa49ca31c241854e4f915e142a726c11d134d392e30b82169c930ffc01a4e4796861e72722c3a51291390e2dd81b69c8329243594e3f8556210a71ec4a3018538ee55d87209c730ca44674e378a5e050271ac419009538ce57d87609c630dac4844e2f8aee05ea716ca070cf138ae13988029c5311840454e2781fa2622712c5f703ed388e5a787ac9c430ec44aa4e1f94a61b0270ec2b510ad386e2e08d369c3306fc69b4e17949e34da70ac6bb1a6d384e1588d369c23213c69b4e0f9a6e11fc36b4e0d9a6e02a436b4ca1994234da705c6131a6d38261098d369c0f0fec69b4e05806234da701cb3f1a6d38063cc8d369bff0e8c69b4dfd928a34da6fdc5b91a6d37e60da8d369bef0bac69b4df59a6e222469c4df39a6e13a469c4df19a6e03ec69c4def9a6e261c69c4ded9a6e17d469c4deb9a6e07d469c4de99a6e0f8c69c4de79a6e005c69c4de59a6e2d3469c4de39a6e1eac69c4de19a6e0ebc69c4ddf9a6e170c69c4ddd9a6e20b436b4ddb9a6e122c36b4dd98f02021a6ebca7d1a6d37563718d369ba70ba469b4dd18f0218ea6e7c781083d37363c08545079d372e2128d389b932c1469c4dc786ea34e26e2cd39006e0b525f9cbf31a71370e69c879f05a9370655e8d389b7f1c8c69c4dbd865634e26ddc8d11a7136e62988d389b6f050c69c4db5939634e26d9c6371a7136c61188d389b5f106c69c4dad9a6e1ebc69c4dab9a6e0ecc69c4da992ae34e26d3cd390b8a34da6d2cd39038634da6d1cd3914aa34da6d0cd39056e34da6cfcd3910b234da6cecd37096634e26cdcd3901a234da6cccd39159a34da6cbcd390e6634da6cacd390a8234da6c9cd39162234da6c8cd39108e0b525e4cbc91a71363e69c82c31a6d36362608d389b17036c69c4d8995b634e26c3c7411a7136161a58d389b07239c69c4d818f02081a6bfc71d0b6a184440e8293134a05cc4a189d9093a020a6a4cd49028d35f646482e49af7115c24c4d79802a35d61e485969a5334a46928b330076188418c8325054206a43c58d2e9ac70ea461b8c35186235844228adf0c7a2dd46a987651ac615526bbccc313821cfc2e68cbf197235dc6928b331a52331465f82a1035235a43c583631a5e12fc19283bb0c4213ec159814b1ae935de18c803b0566052c6a5c40f1a9608926bac587044935b64ca8cbf1ad935ce1558843194a32a44cd4d71850208926b7c9951adb285c1124d699a4a2ccc60b8c13054206a43c58d2c9ad735445d18ba1173635ac5d08b9b1ac20b146308c651ad21b2a6b5cadf18c631a416286cb0f46031a6b4cd5d0f46) (ReplayFast.packedGroup 6 0x407e483847ca03b239458e501b903a269280ccbc904b5405e6e18db700d613cc2348d589a4f349c19250158f0208ca801ce0d1ba6315c44682029fbf35647ef82c49daf02f440e8ed69ad71cfc21e86970a0e1e5c41f8d0516ee0b9409d81cf0ce63aec3fe8631017a250c4d2881d163a2b641b18d6b200625fa809ce37194a329c18950118a4a367438b4feb9c4e3faa73fcce91cfd403e5cc8b9f1ab204844118b290cb6038453380f912fd4036026857d0302350c2108ade9d43324c46b8ea10a3535b634484fb07760364126819b061200bc35789c5119220fc17287971ada141c2e686970e7e10f2805c10309e226344f28b6b1a45402672e8d339a9a397a697cd2f1a65401e318826ca00b2ca44115003910e0c3c800c5d71dfb3bf434e4fff9c662c5c61f864a9e87126441d89331e8535661d48ac3108a1e8c6ac4ffd98020fc40834ffb994238b44b04e61994e328c67786ed11ad35a660c8d691cc20c927fcc22d0ce53fde6188ebb039d35966508e2d14bd359e6388c6f18da319c1d48d351ace28341628d43108a359456f4d3180e2367c4954d258542349472c8d309feb387c09e8893123d3bce07c8ef29fe73b944bf4ff18a720f827f7cb850de2247a7f6ce7312d53fae4858d529a772fcc7168be11b76140c69d4fe989a237ac5364fe79c5a370c5dd8bc70ca92dfe5e48b7f0cb93f96713890b1fb53f767168dc31fb93f8e46086df02693f8604d8ce91c3e30d461883bf001e0d0415d8b2707c205245328b091c3a21845184fdf98ae38345d488930bfa0114432888d1ba6080a7eec98f1b7219527edcddb12d63f667398d5e9ddb3bb42424fd79f8a39d46af4e9787ba3a5c6af4fd59c4604d2756ce3d1952328c7828b251d5a088a7e9ce25089d3f4670f8be30c6606727e7ca0110fd3f362fc8ea69f970a843874fc9836624c45374fc799421b240ad89609f8b328c65282469f87383c2768cef13713f061a08b5d198d3efe6508471124207327dec19f15513c5e7168ca112c135f61e489689e430d8c790824d03360c2401786af138a35f441f8d771e2d353667c8d011a0612646a683249c6b2db471a4fbb887e20341a74ecd9d9a25a27dcc2e31f4e2c5c7bdcf3912393dfe7168ca1161e3dec7bf4fb7898e156a7dacecb001d3ece2888e570d953ec66ba8b589f5f00b43708b169efb38b4650858d09da3df276ecedd181e39727d6c65f05b13dce0d98f729df734244e08d070c823bec2574fab9c7228aa793c4c71e4e0f027d4c3ed01813bee6828efa9f4f37544ec87049df73bec6078c1110760c9472c8f37880e0a8418c4efb9e6e3bea7d2c9d91e153e8e6e58b649ae335c41024f9f8b563e7a7d0c519091a3e7e35189331a61399666189c10f5212bc3208e649f3b237454f4ee9942e3ba27cdc7cf05013e6640e81189a7f34fc2e64f978636002c60d4f95932a17327c9cca11c5a25827b8cca3194a1f5a76ecd33095e10a43208ac91dba27047b883249f2338f41e94ed38dc23b4a7c7ce3d16c93e365a580cc9f172ff460d87450cbe07a27c4c5c903d93e1e2ba887e9f0b35b42e64f1d9e3a0b927c1ce4f10553e0634b88ad04d13cc679889c09eff2c3c2cf4f7d8b3e3dee74f86c89ef325fc44385d69eef02e424c8d250e1d3b4e70987951da53dd64008df69ee70c8c02f4f719696340c7b7c51910763506499848c9a6716ac15083190f52101c28c8325091a1a8c4998d329e9b38f47a64ee58be63b92771c1d51dc53b864f48ee09e3f3c7c0114d299a521af26abc2991aad34ae6958d409e433c841604d3d9a7a1bd27b6cd2b0b0d3dae19288c5080e21427b4c73b0792095a7a8cf511365352e6958d4a9e032b245a583249d5708b433984e7078a21a447884490b423aac780830f0ffa18f431882e51d32399c6b14f67800614e43e04f6585ca3d8e31887fc9ec333c467a835e9ebf383c6778e1913723a9c18f8f5d879218a27adc91d1eb314e40014f57890a0fb42234f1d887a3c727aac94309393d4e2cc88ac9ea320ec7a7c933105d3d366038c0b00093d2e06b8f4982be0f427a3ce3b1df13aae7558d569e8b0f2439d4f37982a33fc6828d09093220ec79b89c09e8720bc56489b312a534be2d5848d0d4624cc6974d2d8a32123435189331a593d06586828104493cd615d87109da737747694e359c6a1f6a79dca7b1e75397672e832519f63b743208f3509313cfe42888c49e7b0c3c3d14efb9a0e3bec1924f3b9bba386c4a08ed29d5b22fc3f34f0f8f2e3c3a75bcd571d6e355475688649e730aec5694f379cb2190479ac6a3095e14643d44f338f9e2042798c4af0c813aa67548a669e5f383c4dc4ead9aa63ab41e04d539bb6354a796c3ed06093cae18781611e5301bc34e4f2782c201bc5194d399c5234e2792ce3f025934de56c8b1c9a73118c4028d3902a634da791ce3f04413c865ab8f1f85f634f60c58d2b9a560acc694c03b1a5234f418c4f0b817a250c78589a49e3b1a5c09d85071e371e5c41f4f19894e0ea41878eff9dfe1a7278bc7971e2b10f4789c6970a0d3c46766873a9adf35bc4ae80449e1f0aa40414d27880e349c05c4f0d94ae2362785c6971452141c0b987971e0a0aa417180829e1338041684f078b921dea782caf51bea1d62781c86911e13c0656185bf0a2228cc77fc06f12fe))) (q (ReplayFast.packedGroup 6 0x21fc05c8c9d1c0a1b22822c83b147e0e6405c887f1c0a32743645049a09230542d78f6aa09320ec72c86a3093230441f88f6aa07f3fdc3fe80490e3a16d430880a70efa319c82183630692330c6a5895d008a173456c8b1d103a26944a180bd052629747328519198a342c3338341081a1cac81f9049208a08b43398e650a32318474c8c37186a303c24c897f0d4616ac53881cf1e323b6c0a386cb201a1ba4825874718a639fa822c83b1cb241143518c05093140fe7fb87fd00921c742da8611014e1df4633904306c60d2466189c11a4a0c646a5895d008a173456c8b1d103a26944a180bd052629747328519197e35c43e78cc51a16199c1a0840d0c0a412481f904d107539fe6538ca31cfd40fe6628e59208a1a8c24c8c1118023daa828ce5320a2390c82450519fee1ff4024871d0b6a1844053877d18ce410c1b1834919862704692831914ba399428c8cbf19723314828903f18ea33146618c671a16199c1a081511ca6413c3e889d71c0a3fdc3fe80490e3a16d430880a70efa410c1b183491382349418c8d4b12ba01142e68ad9163a20744d28943017a08b4339849d052629747328519197e35c43e7840d144e318474c8279186e30d46078c1509320c944bf86a3080e221c2d588510bae29c446284c702c2073c0378f191db61a740a386cb061e40343748d6315fe14dc350904b0c2a00cc3a38e41016a2194820870502e60db4823505190763964351849918220c9420384af0c82103c0868a17044935ee6548ca302e6375c70a8568a07f413c7298ff70ffa012438e85b50c22029c3be8c6720860d8c1a48cc31a4a0c646a5895d008a173456c8b1d103a26944a180bd052629747328519091a33146858667068210343028ca91946413441d8e5912661a8c3e284991b8a301481f8d7aa08b12346548ca31cb224cc35187c509323714761903f9b5a372c0b98dd70ad1413611686731cca146466189c1197e35c43e78e0d18c22ea474c8279198a30dc61a8c0f182a1264192897f0d46101c44385ab10a2175c53888c5098e1a840b081cf00de3c6476d869d028e1b2c187900d0dd2358c825861500662bfc3a380b50a6e314c826504f9ca63fdc3fe80490e3a16d430880a70efa319c82183630692330c6928d4b12ba01142e68ad9163a20744d28943017a08b4339849d05262974732870f0a32331468586670682103447186051c1a31845d48e9904f230dc61a904f1ca63fdc3fe80490e3a16d430880a70efa319c82183630692330c6928d4b12ba01142e68ad9163a20744d28943093a02f41498a5d1cca1c3c28c848d198a342c333834111c61eec6308e4318ee2a0c0b9903f045a19cc73285191d3209e461b8c35181e12644bf86a3110e16ac2eb8a71098e05840e7806f1e323b6c34e81470d960c3c80686e91ac62bfc29b8e431ca61a0c8228e410c2a0ff42438a35020a020c3a3886511aa327c6af503f9076396449986a30f8a12646e28dcb180a35ea827d049209e3fdc3fe80490e3a16d430880a70efa319c8218363069229746618d25198a399428c8e590d4612640e78d4b0b9a2b6458e881d134a250c05e822d0ce625fc44385d7098e0584037869d061e0ea474c82791ac62bfc31e88451e3214dc61a8c37028e40346e2848d12661f145778e53140225743878d0b0cce0d0439586051752329c6518c5719d2235c602874f207e35ec3a3887f1b3e3f7c5f6806aa09f20ec607849912fe1a8c44385ab0bae29c42638161039e01bc78c8edb0d3a051c365830f201a1ba46b18aff0a6e412c3a38c53209e0414826504f9ca632a4651803307fa38e472090451e0a05ca826c2031ba62192825c893146a00ca824cff70ffa012438e85b50c22029c3be8c6720860d8c1a48cc31a96257402285cd15b22c7440e89a5128602f41168673052629747328519198a342c3338341081a18147068c6117523a646548ca3186e30d439789110a7a12640b986a31e0a375c2d58e591c8229c441d897f039e3c6476d81470d9640343748b411126080c6298746a08f182404150459ca6329465190450c12266404180b90146192a822cca5194618541fe8487146a041404182470e8e0db4432504398c2304c24c8ff70ffa012438e85b50c22029c3be8c1712fe20ec8218e5914ba1a8c28c8e64a087319c6328c6311ca0d2458e8363103a2e840e789a50d96250c05e8edaa08338f46548ca302aa385447f4fed9c4e376c70f8fed12c940fe7298dc506fe2c3c05c80451b8e1cbc761503d8dca0f12804cc19182e304c804503b96de2db43bf831b05162e9a81cce29141140de72988189aa335441624e579c460a426a2cdc3023e2f8412a4eb798620b9431887fd1c46073c7558eb714160f02734c1cf18da319c2888e691cae351281ac43709ed3b8e07c8ee29df338ec4bb8ef8a0673c340f9503197520912817ccab1962235a758c81b1bd22a7a69ac3a9094e051c69a900b05e219fc0c08d5d186631946358eb115bd40b64118b290cb6038453380f90ce62804443887f0bae36dc793502b97f62fd460185d30b0539b657f867e9ac32db45ba8b7917322e7c5918d591aba358431e827918c639b26b0cb99173e3584162502995621fcc5ec502793d6157418d848f051623b412a806b17722ebc5d350258cbe1572811c55d0cbe23b2810ce290cf5) (q (ReplayFast.packedGroup 6 0x3844b383cd04be1fc4206872b077e18147068ba9194e328c6b890491d562f6c6458c8d19361d1c5ad813d170e223446b8fdf1f553aae7298b9d1c5a097c6548ca3209a297c6f48deb1c02380c38f8e051c560f0443281ef0172173c75582531b0a230472082ff11fe05ca6b8c97f1c5a0efc7068c611ae22c3c64e904d14be1c7c71584409ae308b43398c771d3230dc61a88871ae2175c80684c7028e0584253806f07521a7418781ce9ae308b433988870bae131c39583bf1c1a329c65188231652156c6b88e050eda41345ed8c8b191a326c3a38b5b170e223446b8e3912523b440ce4d718c0a0efc1168673110e175c263816100de28cc8248cc3138232fc6b887cf08f610341e5872701723c243028ba920053c264328f09198a32a46518dd11b920bfc2d28789016e30247b54dd182e603fc7828dd70ad239042188dad0b4a20e40414f098782376c64a8f0918c230dc61a8dd105fe361c4608135176a1b2c76d81ce9ba338345d48ca9194630c40b980ff1e0a375c218820318a63742784cf09197e32e46548ca31c922a7480b817301fe10c47824eeba0a23fdc3fe80490e3a16d430880a70efa319c82183630692297473285191f3e2bbc12f87f11986270469283191a96173456c8b1d103a26944a180bd045a28043398119052601943878cbf1ae21f3c6628d0b0cce0d040ec8447081a0f2c3028a2718c230c48058d5b1d3209e461b8c3510fe370c7758e650a32330c4e08cc51cb21a8c24c8c11064a101c2578641197e32e477482249dd720ec60a832512fe101c44388510bae131c0b081cf00de144478c8edb0d3a051c365830f201a14346b18aff0a6e3bac4bf8ff7140221fc7298939035e35ec4624eeb9dd636ac8168db91b76219405c904f1b7602e448b8dbb207e02e2827cdd3067e23143828bef1216111427987469dd714346e18ba90fca263c80188649d572f243aa8169129e112c28a8d3898ef30c48058d5b0a22073a80bcdc905fe169263ace49153941265d490490eda02e46e0900310c941266d58e0d1752413464a83c11b7a400c4324d7b817222346bd903f2092390419f891910ca15bc4c78d8712be0c82824ce470f06167c5568e3910d609a43a3852b09e62fb45c38a2aa07f19cc44388231652196c07089671b5636dc8168db91b5e376c64c82110bba21940f7833f1ba63fa420b847ca0a33fdc3fe80490e3a16d430880a70efa319c82183630692297473285191f3e1f145778cc31382349418c8d4b0b9a2b6458e881d134a250c05e822d140225743878cbf1ae21f3c6628d0b0cce0d041df8e0d18c230dc61a804520a240fc721904918ea405c6338ff70ffa012438e85b50c22029c3be904306c60d2452e8e650a32352c2e68ad9163a20744d28943017a08b47cf86731d3230dc61a8c77201a051c78c81ce98ef31d46628e0d1986319c685866706820efc4e08cbf1fee1ff4024871d0b6a1844053877d20860d8c1a48a5d1ae21f3c73285191a4a1c3c18c8d4b0b9a2b6458e881d134a250c05e822d140225740229051207e412463b829318c230dc61a8aef14e21f1475584990d46396441d8c15064a101c42888c5039e3bac618900b1ab6144472180bd045a19cc74c8279186e2e7456f897f15fe1ba478c904f0a6e224c8228c9b0e8d413e72186a10065405e43f8dc3202e3fdc1168a0110fe330c4e08cbf1ae21f3c6628c37186a3054192897f080e21444628bef039e3b6c365850d1d39405e41d8e590d461264608832512fe101c42888c518022fbc0e78ec31db6367c36582f300d53e7e7cf848c9d57390c6088dc5064a101c42888c518023b0c6e58a8302e531d66628e0d1986319c685866706820efc4e08cbf1fee1ff4024871d0b6a1844053877d20860d8c1a48a5d1ae21f3c73285191a4a1c3c6a585cd15b22c7440e89a5128602f41168a0112ba0114828903f209231dc7218673052612346308c312016356c74c8279186e30d463a8ff7017a08b450086731862402c6ad8e9904f230dc61a85ab1cb22bbc538883b12fe221c2eb84c702c2073c03785111e323b6c755869d028e1b2c187900d1ac62bfc31e8537202e411263ac6a30932303c41d897f1266221c12f8aef0f8a175c2638161039e01bc2888f191db63aac34e8823028e1b2c1878b29201a358c32d8aff01c218f429b8967202e31d4716904d14be380c38f8e0510ca07bc05c81050b9e02648084c7592fe3714721887f05e631d45ea8ec31b962a0c0b94c758ce6221c4118b290bae131c2ad844513522d6a80bcbdb1932327c64e83c10e8e405c43f50458dd241148268e031c0a219405c810501320ff2822c6e91fee02f41168a010ffa012424e887f1b860bcc286844507fa00cc3f28bed1c82289471c902d0e8e020c3b18fd6a09b38b43645049a09241343058b392089413624c86a31cb220ec51f83992089412669283192091411643f80b9193a3814364503f9fee1ff4024871d0b6a1844053877d18ce410c1b183491986270469283191a9625740228a5d1cca146465f8d710f9e331481f9049207e41447fb87fd00921c742da8611014e1df4633904306c60d246618d251a96257402285cd15b22c7440e89a5128602f41168a0114ba39943878cc51a16199c1a083bf1c1a41147fb822d1402399428c8e0d1cb21a8c24c860b1672) (ReplayFast.packedGroup 6 0x3c460d51518bd6306a8a7c4c317f945360fc8da8a2970d6c6d4514984c62f628a3c45517b145162b18bd8a287055c81851418a8e40c289fc8e1206144f63249030a2771984818513994422e9a89bc195174d44d62c88ba6a26722746c051318c0e3602897c0751b0144b60b68d0aa2570d7468551298ace342a893c981198d449622f8df6a24726dc64951219616434a88fc1c918e5447652d8c72a2370bbc5bb51198d8a373288bc953159144565868810a227081452e5111928602f2887c9850bad443609083a8a217129c0a34f4f9e9e04a40e0510990d20d4a6abcb291aad353e2be8d4ea20f28346a7c4671a9d441670f873b096e00542ea4ec79c7a3b1a7ebce331fad3df67238f7c9d07387c7414dd19c4e3742825ce4720953ab67238eac9f5f38cc7d74f9d9c463e72768cdc91da13b4e7198ced1da53f8e7118fe29fdf387c7f74bb79c3e2eda7fece4d1ff9440e7238b249f4f388c7d34fa39c7a3e8a71fce3f1179440671e8004a1ff390425a50fd9c9a2c2287dce4d0f9543e6726876aa1ef393421350f59c8e01b2879ce47071538de71b8312a1e338dc28950ef9c6e22d2876ce37135943ae7118ab6a1d3390415c50e79c921412872ce1f0ba9438e70f8a64a1c3387c36650df9c3e259286ece490e05436e720858aa1b3394c54a50d79c820a0a86ace29027d434e5d58912a1a3387c48f50cf9c7e009a866ce291391432e7148634a193388c46050c79c7a15a2862ce0d0405430e728886ea18338f447f50bf9c7a05ba85ece3d06bd42ee7238782a173391c49250b79c4611f285ace23014942ce723859ea163391c59250af9c7e266a856ce3f07dd42ae71f820aa15338cc21a50a79c662c5a852ce33048d428e719805ea143388c382509f9c66192a5bbcb7709dd42767288b2ea13738a413a50999c5205f284bce5308ed4256724893ca127394436950919ca2039a847ce410d8542367238b40a117388c09a50899c460c82843ce47042942167238614a107391c1fe50819c7a078283fce51071d41f67288788a0f738cc05050799c662a6a83bce33051941d66d68950a0e7393408350719c9a17fa837ce53085941b67298056a0d7394c4eb50699c8e1e6a833ce470065419670f8294a0c7393444a50619c3e28aa82fce1f0b35417670f8698a0b7387c0ce50599c6e1ae282bce37109941566ee8084a0a738cc3eb50479c9a014a822ce1f03a540366e1900ca07f313c70e8926a09b32848264d459c5a35125bfce2716fd359664d8d64a0632fcc81850199c4e40627c9ce031f253dc67198f709f8b38cc7e24fc79c5a3f1a6a9ce271aa53d8671e8f609e0b38f47824fe99ca23fa2827ce231d61376662c8dd89b0336446c04ec39b8a3b0a698ce511a6140467119010a05b38f44b98da70bc53af65f88ebc9fd7325c7f54e659cca110a6bdcd7b205a21cc4ef85dea05b40b40ee8a990bbd40b626a811710e535ee6bd902d09aa267c439502d83ba027c2ef4d7b90e605642ef4ee99c7a2fd45fc83c31b1a178a72ccca11c06413280bce4d06f13dae7508df31f8537465e48dbd16553a867078cc3186a329c6518cef1d2a0d5c62a84ed055e3a842f68bcb0db2178279ac173145226927e1cc1d194e328c74a8fc31e6a12aa801c5390d3d3c2671186cd002a0f841e485390b2e195c54f8c7d12493b4671e8a6109fe2d92806ce2d00d60a5c32a50019c9222aa820cdd520813b1e6548ca31c063e4c6ea83dd1d8e15a26accd430c7a356418781ce9e5738a44664d67993e1d3c62a8d5e9a8f38a42964d23993e2d64650837f20993bce77987fd12fe08b431886731a46351c4438279028e175c6b384c71e56073a6a3c97f1a8e221c80088b29f570f244204fdf93522f847ee4eab850a0c0469250498ade26943ef881c9ae3041408881349ac3318c6328d5f1fae1eec69acdcd07da237a759c7bb16be0fb445f89710c4a324c6288bcb0bc13b7e71b812296e331442f0500b8dde0bc4278900b16e22db476f500b9d66402a7dec86911e211247de4d2b849a036469583ba9dcb3b944bf4edb877612fa779c97f1de639a278cc77d1ac7029c790c6111fe716d438e8f639ec6116c7f94d6d82ee3bae7758d6d20123c82775cefb1ad93d8e02487fd082a3d8a75dcebb0ffa18c461b82e49ab7073c6178d5a9d77073c6178eba9ec73fdc1724d2f8f5234bc28c4d239d320b925bccb791ec6348a5bccc3505c9399e0e78c2d1ab7402c2888d5a9a47073c6168eba9a9f353c691500fa0a2403c31e5051a0a2399c5bc8b6d1f3d41465ba8e6515bd3e7e5918d5c9ccb39947cf80eb14460f3a7cfcf9f12de24fc0754f9f8002290c1e74e659cca3e7c00086ab079d3e7e4b7839f01d539960758197079d410e5ef8e27179229346d8865c9a9739441674d439d3209e461b8c350eca2bfc5068d4315bd34966618d250632352c2e68ff70ffa012438e85b50c22029c3be8e9904f233146338d0b0cce27d41a08acf11d2410c1b1834914ba399428c870f12ba2b6458e881d0526269408c8943017a127411686731f3e4144775897f110e175c263816100de1a740e7830f1ac62bfc78c8537045a19cc4bf88870bae131c0b0806f0d3a073c18783a91d3209e46b18aff0c7a21146188c61186a30dc76d86cb173a34d46b08c771466208c594855b0cb6)))) (q (q (ReplayFast.packedGroup 6 0x3cf46358c6918c23e7c7578eb8a5232e8c5cd8e6b1aa24a3e6328c631d723e7a946cc550f0e357a945cc9519363c9c7338d5b1cda3e7a784ce471e113ee671989d91f713a265d48e0d1d1139de7168ca11ced395659180691ca93f763408e1f17da3f747dd891e9fb7325c7138fda9eff32747238f7e9e77339479d510780d215544f28adf0842441a6a7c0690aaa27943a3804d1a9d407e7118dfd203d3f9664b8e071fc94a266e18e2d080219527b9c57b1c663dca943cbcb101a1b4457352859b26197c3e9876e9e5f30740af8ab31e5d4a0e671853910ea2dc2940cbcb01be075c573527f97962a8c5348ae6a4fb33dc2f68a51019d43165d485ed05f2431293dcce307da25c45b8527997961c542648ae6a4ef364c335842f0edd49d660e88bf0a3a3cba83accf1117e1e9c83a527399ee22fc42980cea4e3338c45f80ed16e149be5d488bf13264312936cd93047e1dba935cbcb05962b9a934cc1d025e3cba933cc1d01663cba932cc1d0e223cba931ccf1043e41d2930cce309ae2dc292fcba91132431292ecba90216431292dcba909f24312758ce23100e15cc758502b90522e2c8154ea5992e389c7048c551bb6387c3b1855f13463a941684fc99bb6389c2bd8fc89f7f38b47df4f5f983a1bb47af525998b638841934f8399e63e0a727ccf31c9e069292bce31194a06c292ace31194a20da929cbc91c4e1faa928cbc91c4e2caa74ecbef1c5a3a72927ce45195a0312926cb811c3a127a925ce310c5949266048e4f0f49491e7188226a48b39145fb8676972338845c8897aa48738845c882e0a483370c71687e4a47f370c716806aa47b370c7168444a4772f247138b2aa4732f24713865ca46f370c7168254a46b370c7168654a467392c670801ea463389430d4e3b9c7632bc2f4522f9c5a32842e8522d9c5a328452f522b9c561102914ce2b0fc5489e7168ca1039948967258ce10771488e70e8c4f146148866ed8e2712d53b267138ec8a43f376c7138a6e9d7f389c6ed8ebea43b389c6ed82d0a437389c6ed85dc9d37327c70f8e9a972738ec5c98aeca43301a42aa89e50eca441a6eccd8f117e1fec6ec52179b1e19c46ec4e3597f638d282ac15f13fe415290ac5390cde4152794c8bf0ff241527dbc17520a935b64bf81ef1ada1b943de4ee392fe3b8c0f7503d92fe35b481e4d5796b60f047db8d56a2132d6c8848f28a00b2d6c7db90049dc32d6c0708ee09e070f0478184490b41484e1e08d5701c2196a79ec1cf1e7a1b2a7d9cfb3039d3ef67de81cea423073c18783a8a41f073c28885bea41b0b1443286b70a6d35561628865108a3552905c2c50d6e051a7c6c3251f1a231279bcf370649482619283ad066d3b6e20780451136257269ec40f06c634f476d4ee5881e011469e87b49ddf3bbc2074ef79dee103a6b1c3630ade358c56c80649e3f0d8c0228f1f097d3d4e1b184fb1db534de69b83629e333c641a483629a5705cc1348d2b1ea53fce0b982691fe628a408c4f219e420a4c0b94f9984d23e647f9500785ca21fc8038ee49e370b9478d813aa40f00e43654f4f893202e441d8f4f066d481624c80b90d4622e27a8cf510931350605c883b1a8222e27e5cfcb0171480e3ef856e9eab020c7aa8f629f3727047cd82249a5327044628d290c813cce79989c0a403270402a8096a3ff285c1124f6d9eda08928fec04509f61ed28fdc045132a25727c3c8c512a60332775ceeb1f0d2ff64068add17f92f66406866917b1360640684fd1b0147e6406846ca3ef203447951f58cbe1d145fe4da98cbe0f946d451f38cbe043c6c051f18cbe1dda8f7c65f017547b632f82a2a3d7197c1334d0b82be23f46854cc782be17bc6634f7582be3dd2649c15f0a36324a8f4c15f0e61479e0af8b66a3cb057c59851e382be1d0a8f0c15f0d61477e29c871b0271477629c81f1198d476e29c812b19252dde29c8a8516ed373629c885b1b99476629c8108a3af14e434a51d58a721d4a8e9c5390fd1474629c84a4a39f14e425551cd87920f7c66351cb8792034c6e651c987920a3a8e3c3c910f547161e482a6a063037c1a19030a387037c17e8d80a383037c57051bf81be1d328dec0df049d306e5518979183546ee55180dd17f946e655189f717b13b0e551856b1d8546de55183f4a36b2a8c13e51b395461d228d8caa306a937de2f682711bed46be2f688bb1925434e2f687cd21a546b62f681c51b9946ae2f68658a35317b452351a787da199c68551a587da14a409c51a387da0dec8694c7387da218c63951a187da223c5bb519f87da169a8cec3ed0401466e1f680eea3330fb43c8519787da15428cac3ed0ac1464e1f68b26a3231c544758bfc974f1c541458ba6a31f1c541d5518d8e2a1c628c5c71508b1462638a85b6a30f1c5443651858e2a15e28c1c7150e15460633583d9183545fe335834d17f945f633580191b5145ee3358693174d45e633582651d8545de33589dd206145d633589971b0145ce3358876a2e319ac3b4516f90ca0ab4198516d90ca129c29b516b90ca2b0c6aa4e6d95be1d1c2108180a0172b7c3a38e6d201545a645f89f51a15459e45f8013198d459645f8a7f1bed458e45f86251925458645f82bf18e5457e45f87371b99457645f84dca2b72404761515982e23b0a8abc7f51d8545563e28ec2a2a7) (q (ReplayFast.packedGroup 6 0x4f966dd900d247e397c0148d4ca7c731b49f0cd371ef24f7e80d8673222208b29eece430bf244ec6c58f20a6eb442c7bc9374a7a731dc6528ca3214a427c57e8e4927a54eae5778bed170a4eac91f53db9c8617e489d8d8b1e694f666618f311a5e2bbc6628f37172e350c61b8e99221645b47368d831b722fb45c2913b247e40346118d32a7a34f4478153d79d1a1f9a7fcd35927164f1c80d8ff8a7ab068c79f53d39e4e4f466db923a97032bbc3f88bed170e43445e18b81246a2e4c9e7cd9d225d4f364e68d24983746cc5cd8d831b7245dc91f900d1846306a9e5c63304a54f2685a8df521214f1e8048efb1a6d4f1681e8fbca78744245c3935a97032e0461b8c31173a08bc88353c18b5e0fc44ce92b097a73294651937f2151417e3ec9072a0bb41745e9905ea77f4d449a48cc31a5e4b347988f791f0a19cc1169111203634dc67f8d051f414ef65c29064a777300c77353b98d7e4eca9dbc4b1276b372c8aa53b39b062e3489d53b1980a45529d7d351197e32e48ff8ef6a75b361412953ab9b3a44ea9d4d23f17ce3de479353a79a0a33fc9d2cf37273b4e7473152bd9a864e8473553a3a74631b495e8d36a747350c7358f791dfa4e8679e8b9525f54e7e7bb8fcb273b303c72f539b968e48348b69399972a481a9cbcbdf1ba14e565c68acb22754e4e5f089a924794e46305839926f3397c72d4e9d914e3a745e39066a71f350c9088d5922da4a5c9ac8c771fee330c7988d2f15de4e3c888901b26f234da9c7c22d0ce63f3c7bc8fdf20094e369a88cbf19723db476d538b997e32e49b15389994e328c67488d6a70f329465190a90a6a427a9c2cc030fb23b9a9c1cb87176d4e065fb8bf520cd4dfe7a5921ca6fb16ac30583991a594dee6618f311a5e1fc45f69064a6f332fc65c8f6d1ddd4dde6338cc31a5e3cc47bc8f851daf19cc69b8ed704594dd677e9210a6e731846a18e6b1e7a3de477e5371994e328c67488f511ad4dbe61b8e991862353e7368b6f16e62dd46a7536d80224b829b5cb87173e2e743f8905f045e094c9b4cd8526994d9e9088f791df94d967b68edaa6c73db47775361997e4b627fcd1111ff23de29afcd77087a3fdc7908f3525a74b4c69b535d97c604f482e535b97c604f48305359a6a232fc65c92dca6af1a2c6925355a6a232fc8ff91faa6a72fac24b9070a6a33fdc80e8f1920364b4a8d7d1af1796338c2f686d916e14d3e6548ca31c32431a9a6c5d3225d4d2e9378b5f21bd4d268898cbf19863e6a9a3d0eb23da23b29a2cced010248529a1c5f9125243d29a0cc6b18d2457a99fccb31ddd4cf68048688a6772fac5f793291e4d4ce61b9846b21e94cde59180691cca46b299ac72f0c164552999ce0924354cc686292faa65f31946318dcca51f45b49478d54a65b2e6c5d08f3d1aa14cae2009236a6533bac7bc53279a42345c8794d5b98da469a733cc771cce356c8af5325a1223b3480b5323a41e3ecc8b58c6115123542990c939041a34ca749ce0704ee325c1ab8c551a12341c74c8fdb1abe24c46218b5f002a459c7478e93199a4872749ce1f196232ac6768c5506ae3a4c4b2531f84ee282c8b6900aa63b3d5480d873f1a6e10f47798f131e1d2e4e5c18b55176d435e7c7910121ae133c1be91871725435e7c79101099e435a98dce57263335d492e53179e7a354298acc9704ee382459e8d5f262739cc90e53118bf227b417190a51e0a230c7a3530fa41e3ecc76ccc611aa13d8e7b180110ba63b626bfcd7f1ec54c367ad8e56a58b4844962530b9b6e48e2984d01b1f3204dc7aa530791ba0904982cf351ea9420e3749082a60736e484553019b6e48e297fc1bd24714bf662b926ea21f39ac8878efd25f6318479e52fba4223aba97ccc0322894bde88892f525c23cd297ad11100223cd2979d2071d5d4bbe90892eea5e33ecc9078b951aa14bbe6aa92e922d54bb65b78b7325d72c8c90c52e9972a3cf278cd01d1e32406c973d1111de54b965778c050e5e15fc8aa8d9f247d4b8e35f8ec2a5c32e2c6c6912ea5bf293469c4fa18b563e8296ed1ff1ded4b6e72d8c151cbd4b667b691fca5af44047d184cf17254b567548ef0a5a7444495f52d195de16ac8e08e5b1f9600a46e3915a9c7733d471d52cfa59a306460b8c13222a3ccc9048cfd1a063d42966d2931832305c60991171e0233ec6808f50a59748445d08b9b25894b2670d80810bf242fa963cbf517ee421c3e39084a58b45ac6aa8c611e794b0e5fd8bf51806160a960cba11f662e6c630920f1aa14afe1168f650ce64af677f9296a577374c85052b99a86459a957d2af1cc54ab65cd8d51255a2e849038eaf1a863c6c79e86731dfd4ade9568ba1240e45ac8b68f3d1a864aae77e8f1b25554ad662c8c5b1cad4ace60b8c1325633f2c7bb92af99f2397a619ceeb1ef23bf45d08b9b1cd64a5694a8f3ca017402c61987470eca0602619cc2f18663572956d03d1f794aae3398f78a55332d46768eb2a54f1eec00a91951aea3f4c4838e56a54b143c2b992a3a1be4a866bc8e56a53f374c64b8c571aa63f943e1929d8d0649ba94dcc571c1a319465a8cb919da3acc86f8d5f18861a0c6e6925aa5333804910529797422e6c6ac5295a42231847574ba3974a2e8c7328e5584a63952949cc17182616ac6965291a5222e8c5d08b9b2422) (ReplayFast.packedGroup 6 0x50ac6af846503e63494786944190c243f2a4fcdd7150650aaa58caef18c24e2c7758d431cd631dc79e94b128024012a21cc672716374ca158a8326be1d3c64f8c6117521cfc21e8f13278a29c4a218aef27161d3c64f8ce918ee5004a4f9004a88735649038efd1ef219cc1169111203634dc9638e41288550ae62b94251cfd527e62b8e0d18ee330ca4f54a58e7e10f47898ff71e1e4afc98e54b19a8639ac9088f3d1fbe45b25e9cafd17a552769c58c611dd6350c7358c77198a34bc6b493a715de3bf479e949d29624abc9c99004a963315c71c938b198a35a46308d431cd64e9c77e8f3d242234bc12f8ca7194652c4a52942b26a952766628d6927164e9c77e8d2f1dd6329c651949d2882314c95794ab295a4e3c6e994af218a349c157946727d952769c58cc51ad231846a18e6b274e3bf479e92111a5e097c6538ca3293a314ca52935506ae50aaa58cc611a8639ac6628d6927164e9c77e8f3d1a5e2ea4a018b8126dd3f966298fe4a71f2ea4633938ea95b34bc6338cc508ca2a0c731935f180a52b2a57cdd31a5e33149c58c67194e328c86282af0a42235c8208bdd19de4d7c73194ad9b964cd2a55cc5318c2350c7358cc51ad24e2c9d38efd1e7a34bc5388c670f0e157c969931d05da419c846853d1c821bdca54d35f28fe349a957cf370732182c957544198c2350c7358cc51ad24e2c9d38efd1e7a34bc5d4940317024dbaa15c88d2606349ca15916d288236ec6298aef04be319c9c58c050052371c8aa924109622efc9af8dd71d12390480854419cc63a547e182af1bea4312a15ccc51ad234bc12f938b274e3bf49088c611a8639ac79e8c5306ae22349818d2718ce329c6518dd31d12431412082af26be3a5446b8dc91cc62f74014942aa60722341ab8c5318ce4e2c6a18cc51986529c8b68db9260651fc74490b326be37a46fa8d8f13ce51048458fc31a1626c449a8d62a607390498154a79ba60cfc74454a59a5e2bbc6628d6927164e9c63b8cc31a52327c3a78ce9200a314c6308d431cd63bf479e8e0d271631dc661949f26e5528e5f38db7201952869a88cbf19723db476d549f97c226a491a8db71e4e376c4858eb31abd52766308d431cd633146b4938b274e3bf479e8d2f0fe22ea4a01936f17da4e0aa4dc88d18ae3a22a4ccf37031a026c9ce54979bd249baa4acf370df21a2c9ce53bd9a86442c9de8eaea6af1be49ab5493831a026c69253eda7da235a7f0c00f239e326c6308c551c9a3f82a48cd4324224bec88593bc9d9f39647679040a69f1bb49a7548f9f023d52a46ce851cb1522e6ba92ba9cc3386473086ed239e4992a44c647213d521e67394859c2249d2a41cdeb20993f863a78e7f1fc251b2a40d0431d8951fe6eb8a8328d251f68628520a887314c6a18c310c120444787944322d951ee8f38d4aa8f328d49b75477997e32e47b68eeea8eb3d7c79a54739d0a497aa38c8cb20c151be62b8ce9194a329c651838d21e2235c430946d88ca3492a35d2072215519e3978c051672519aa34cca91946375c70a90c0a8bb517479b54679b8e4552a25cc030d7e371ca2554659d021562a08cb8d17ca2bbc990923f247a367408f913b2822397a9ded36f17e2068c9de54639c323cba9ebcc5511ea39fc9eb90f2a8c34dbc14f9458a867350c8b68d8328654f965f093e4a8bf390c9d9545d86020a149ce5455a8aa3cdaa2dd0411a4d506ea0d8ec4a80f2e34a035459a6de2f8ca2bd3bd26dd515650d8a9127394f466748c9f1d96405c724821127a1514e10d9222a8a339c4916544fa002405aa26ccbf19723db4777544b8f1e4552a24cd87288f29847d154419d1242cc6fa82571afa352aa13cc9f18a638344468ce9284e510473f5445939a488c871544386da3582a20cdf1235e0abaa1fce77216550f66eb80ff1d1150ee4358c9f287323741b68fd6a86b50d479b4f1187f2405c788909ea86f3e248628de9209950d6238858d273950ce6e0908aa86332fc65c9362a85f3a8c90e542d9e724292a15c4b122a950a60d1935aa84f315c4469371284b473c92d542388e216346925421837a094aa0fca1b15223492a0ece012099506e8218f26a8332f8ca0bc13d21a12f4e30788dd17a550567bc8673045a444480d8d3719fe34149bc4d338b5e0fc469952e7a5a63e04973541397364e467bc8673045a444480d8d3719fe4e42a08c6bf1a994fa604d818d06fe4e7a9fecb9f173a4ff48088d8527d14fde2658c9b1c024fdaa07cb9f173a097c9f793f304a54fde3b193f6a72334149c853a7a74e4f82981cb9f173a4fbc1298d8526054dce6a18cc31e624f1c697901b15de444411686731ef24dcc77e8fdf281b48448b652d38e7e10f47fb8f991f024b4aa05cbe11b7248faa04cd8319864c0c12f8d2f1e624d62a03cd8b10aa44ea7f7c6331fdd501670a813123ce42429d1c53d1f1d500663394009ddb3bb487853eb8fe2097c9f54c339a864a5c97d8c671a6d3bae7fb8d431dd63f3c619822d2222406c69b8c6727454f7e9e393df1ef1500e9e28b472216482c9088c6718c23bf4903940197424f829ffc9d91e694ff66de908aa7f7360c9ca53f982ca4fde307937fa6fe3dc29facf4b20a54fce6c293f197164d329f7c1cb20214fb66778e62a6bb4d746ac53eba0ba2ef480853e98396094a9f3d3291df9))) (q (ReplayFast.packedGroup 6 0x52445c6940726be4f74a558e41048250248b654ab86ae31b46628cc31952329c6518f051d5a26f47ae8533239e3a5489651ab92da2bbc9c58eeb17de300ca4e8dc30e7e10f478993c51a864ab495e8efd23564e4c91e923f20e6481c6cd89bb1d5e2e348a251ab841a24e4a0a4ec3998a4d449a48f01293a4e2c7758d4318ee330c76191ab295652c2761cd2f277e3cc479f8efd26aa4bec95e9005198a4d449a48f01170231b45c693bf1dfa484488592cd0b564e2c60d902f193e21ac6748f6b1f42396c29986bf180a4f5c2fc935f1b16372c89f90311d8601ec2ec802925ae3f2c53094a50a860fe485c8e8b202d530642a8d8b22ed2e065488a1b1f41306e5f08c6d171a33149a893491e024efc77e92110b56350c63b877f0fc22c7c8d98c1b22da33a447a94431b7636dc7e58f27122e32645c6938b18ee36ac6ce8dbb1b6e45dc7e58f270d7e215419f82111cb64d7c70c9324a88731b45c6935126924b342d58cc51e024e2c91f900d1ede3e5c29986bf005245dc7e58d8b067e4d7c2fc8eaca96340f4636938b26e644249f0d29727c14dce8028c76a95746ac9c594ab29724f7c9d754aba7163bac5f0949d235631b49ba87f126de2e1c832537b9522286c9bc547f9ad24e9aa5cd38b1dd652746a18efd25f65284636938b280e4d7c77e921117c24d449a48d431952328c1ab8c550bf252e4636938b280e4d7c77e921115de350c6628f3728fe303c9dc8e5f22da14cc1208eaca9733cfc9b880c91eba3c147208241281245b2739ce73244151fe636938b1dfa4a5c69b901b222208b4339921118ee3bc46a18cc51e6e398c67c8e5f294640347938dbb1b5e36e46938ec522da1f54483890b2082413c76bcf070a414dd69e28b4724164dd45cd8ed6a8a7350c90892fb221651628d5ccc526a24d24780949d27161cfc21e8f13255a4af481e8efd27be4e9c9aa8f3f23564422927c501249d40be9b78bed28ad4f0ea4e903d22124af28d5d49d27161cfc21e8f13255a2bbc3f88eeb278a350c5f088f5235633a49c58eeb17c2527481e92bd15de1fc49e28b471a8630dc61a8ca3172a4f0c4d48fdf24164dbc91a920d18aa36dc781890b1ace1eec5af8e8d205e31ca8d5d20722163abc5c6945927ba46ac7298917152248f491f811f1b76397c7e553dd995634dc9ee51ab98aa327c67488f518624dc49eb82af10923a048d58f0d21c6514c87e53ed85da1f6405f90569a5b16ac10689391a595276a4e8e53271631847758d431cd6330c9ac8ff91e623bf46978f3d15de4e4c9c754b388623ab2a4ecc6118ce4e2c7758d431cd6330ca4e8c11182a4d647fc8f311dfa1ea469792111e7a2bbc53894b31a522fbc9f688a70d423a7491f853d18ae36ec6dc935f256245b40aa947ea7db52749ac8cc3296634a47988d2f05a632fc7b6938b1752500c633935119723b6c9f689af03464b4c9b781ff16aa52dc6c78dd71e9a4d7a9f6ccbf1eda4d4465c8edb26b2330ca598d291e6234bc577825f0f523fe477e938b1dd64fb45d194b8a7db4e2c7759359198652cc6948bef1e6234bc3f88ba928064fb49b754b398ce4e2c65f8f6d1ff24d645d494031dd64d4465c94b31db64dec51a84870c3a4dbca5292d3271e52ac9b9537b997e3db49a88cb927163bac9ac8ff929663b6c77e8cc31e6234bc5d4940326f64dbca2194b0a6f72e1c9bd54b399863cc46978efd27162ea4a0194b318c2350c7358f3d27162ea4a018b80a967509c9b7549da7163184775949d2966229c61494c123220572a59d38b1dd652746018cc526a24d247808c671a8652cc93c89af03fe4b4ca5e8dd3296e4e32a5ed38d297a52dc2d592cd26ee37d46eb8efd1f864d7c9088e5b22da372c10691791b72155c9815279998a4d449a48f011a8649e4a538aef18c24e2c6a18e6b198a330c5d193551e624f7c79b8efd264252d479e54a7a97a4e3293cd2cd26ee3bf49089279198634bc798935506ae22342d58c5717de300c633938b194e328c6e994a724b63a247e591cf048236ec0898e9526be48fc96884b11cb549e68b68db9260646440ae54b3a7163baca4e8bef18062ea4a018c611b864d449a48d431cd64dbc5c393ed0fe21dfc3f08b1f259a4ddc8d98efd1e7a2e7ca599393247e49e46cd9028a9834e2c9a89349259a31846a18e6b26ee3bf479e9393271d52fe485929e98531a844538bef180633149a893491e024e2c5778a7112da48fc91e90731b3e30a499a94bf1dfa4e04a0a54bf98062fbc4538aef247e367c99a86a112da41cc91e8c291b3629c46e18d431cd64a5c79e9153173e4e4c74e9281012a4512981c5ab17de48fc806820d1a5952f6577825f198652f45f78c612716350c7358cc51ad24e9c77e92111e7a45b49818db91a4e044c91f54bd9e624ebaa5dca61205952e65f78c611a8639ac94b92111e7a45b49818db9247e40341068113256152de1ab888d18ae329c651926f24b61f9c8e793cda1e63a549e654b5a7264e3a5d1cdd301d2315c633938b194e328c446835724de496c74487e7239e390446e8241070243cc74a94a526be349453089cd25a641dc970826b13fa2e8c6b154b3841a24e47cb53ed83462e1c83254af957241c2a4eccc3293a3cc49d7538fa07a31846a18e6b18ee401488494ada8023cf2a55c74f193e33a462b8dd306da) (q (ReplayFast.packedGroup 6 0x51647579207170e4d6a9b8d49d193a315c4469437055e4dc29ccd3c522164e64a01546b9e72003aa2cd3c5172a51aca2c53739eba41029dacd2f276a398a817d38b1c8617e48bb8d8b26bd34ee4858fec9d8732ac65690f2a0af232c3ec9056a93b52749c58eeb26a2350c63b8cbf198632e47618c11182a4d647fc8f6d1df63cc49e38efd0f5234bc80d921125f64af45779111280e08b49af86731a76330c9ac8f311a5e1fc4a4e8ff91dfa4af46a192fb24224e2c77d93751dd640bc9c59359278e406c888822d0ce63bec6618f311a5e350ca4e8ff91dfa4beca03935f257a484477593731b36390ca558d431c820904a04916c9b372f845c68aef18ee3bc46a18ca919464ecc89d916d1b1e367412092891d8a407c0cc8e7b0bf23c12817d02f26de38e45f6829f024a52946cd92d29a773b6c9ca8d8f1b3a360c8b6900518ee3bc45f08d3b25124ac47628e0b20820554483852127233c1c85b537d8a66468a761d49d27163bac9a893491a8631dc6628f011d864df4761949d27163bac6a18aef14e24e445f788a70d4248fc6148d9d272a4bec77e938127c54e465388aef0fe23b0c662935126923c04a4e938b1dd64f146a1939117362e549ca8acb207a369c6ce8d831fee51fca0993e31e7e48fc92092bd240e4e6c5ea8bdb17ce442c99a8f0328f25054703890b18564fe4833848729493fde7fb900518ed4df62d592cd277e4df477e92fb257a2b2c63693d11c72121ca529005171a3bf49088cc526a24d24780938b1a8632a46518be1258e0d3c2ab91c123ee45dc6d38d8f1b16360c8ad935f22da396c70c89d927a639f486053d1959633149a893491e024efc77e921126fa4b342d58c7727a231b45658b8d2716350c6548ca30aae46cc8e091770e0e369c6c78d8b1b06419c834935f22da391418e8e411ac60d9c8ad8d731cb61bf470c8e7b21814f4680292c7971a2f8491f923d1b3e367408f9031227a3e5c8adcc0522b551e6a3c902ea7233fdca4e8d4325f640f48844ff795de3b0c662935126923c04a4e938b1dd631dc7788d4317c23fdc5cd9395280e34ec6c78d9d1b0648fc80692892826182c9588efd24224af48b68c6d1c1634dc9af901b208205548888521045a3c1c33990b7120e3b127fbd38b05a62bbc7618cc526a24d24780949d0e7e4f145a38ff71a8632946618ca725f6482c77e947f1e7e4e4463692c71c7228d4488861d26de4b4c64f8aa716aa315487193e30f762d7c7f88bf9257e3a1c746911121e243bc73f901b1a3a0cb489492030dda4d7c51c902ca58f4e2c6a1949d25f63bf4662935126923c047618aef272240f463693c5168e482c7758be114e205a43f88ca519463dbc9b78c9f258e4f145a3949d24161fc49c58eeb17c23dbc3a7936ea58f33a49f18bf717ea4b1c8338e41122a394c95993d1137a2e0478894a497034f145a38d43151e1824906904126bd34b66b39033202d3dbe5c39064a723350ca4e92fb1dfa3abc9c58eeb0e7e10f478993c5255a481c9c893929d8733149a893491e0252749c58eeb1a8632946618ca71d8638e47b78d2f277e3cc477e935524224bec95e910b18da34b4662935126923c047b793bf18ee4014662935126923c047b78cc31a5e3cc49aa8b81293a4efc77e92bd18da350c97d8b8d259a16ac761938b1836327c0ff8b551ed63e8472d853327ae17e49af8d8b1b9640c403d85d925ad306e9c58eeb1ede330c6978f3126aa350ca4e8cc526a24d2478093bf1dfa4bec95e8c1b17c22e046368b8d2422442c7618e3926de518409294a525a605140ff8b5517a6510c5cc8b971b06450c86891f32795510e8b688dd2172195c79c93d313d6058c81288ed288534b679f89af03464b4c9b78aa7028a43bc0d088251d023a349c58829294a4efc77e92112216068c9b78d2d18062e342d58e391a86329c65181ff18aa3a548728e5b06da4b8c8b693031b0652c68d9913e97a73bf49088d4318ee36ac6db8db91e4e2f4c8b64f6f9ede4e2ca588efd27be4ebaa58d38b1d8652c441494a5135e3bac5f787f11c7252746a18cc51986484497d92bd292231b49f092d3154e5044a03938b18da4d7c0b48d43194a329c0a2843121de3ab414d8e431e8a4ecc9e9916ca8234d5479894111e6d3dbe7b7903d221152c6a58938b29723bf49ef93aea9734e2c7758be115de05a43f88ec31c7252746a18cc519864a5c90892fb257a442ca038c6d27c24d7c69b94b926de518409294a525a6366c9aa8f3127b23cdc6bf93e527a6349c7458344a96352c49e14f6fa93a4e2c63b92bd27c240125e9cc9917a53a2e73d90409b3731b49c5940726be05a46a18431028a3ab472193ab2766394c8b690b91ed24f4a761ccc526a24d24780949d27163bac6a18c771d86366c9c58e8b1ede49e49f0903d221149e6a4e92bd207a44227b7ce8b200a31da6cdd3bf1dfa4bec8028b8d198a4d449a48f011806366c7b7919102b93dbe5c68d2d0b562fbc981923d1b3a047c89f8f6f0d7e33e472d52e38d7e2e346cf8d9d25c644fa6cdcd2d17de370c8d991b5260648f48398d9b137646e28d5cdb924693a2e761949d27163bac6a18cc519863a2c9c591ab27be4eba745d3551e624f7c79b8efd28224bea9f0cc6d27c146ae662935126923c048d58c6d0fe24e2c775949d1a863bf494b921125f6) (ReplayFast.packedGroup 6 0x39dc879916d1c820abc2808e951a4a4c9c68d922d0f6e2d6493791c51f5637a46c78de124b2422c86a8db31ad947067f892649edf35646298ba9293a326c9c58d431cd6330c6538ca31862484479e8c332802406c888822d0ce63dbc9c791c1001e1edc7c48ff1239e474c2ac8bd51cf63fc49c59401173e2e746ac8c5318ce527464d8d4318ee4e648b68dd324de1a0c6af836d1216529499a8f2697ab3cc49aa83572846223474a90e321e64fe469251c19ab2314c5d4949d1936330c8e08169293a356464d8c771de22f548bc51c19e624d541ab9423111a48b48268e77264e47029fcc9cd24454e667f8938b280235646298ba902d2097ca4e8c9b18ee330c9cc94a50abe357c3b18f2727fa39049fc8fc51a524d5c6159354a38337ac7e18d24a7a3508c61553f99ab2314c5d4949d19364d446628cbf19722fac6e880b71eda349c76d8eab18572234a1f54159c8235646298c6727163314237889f295151e69fe93971c8239249c3533597be05a49a88cc5197e330c65c94091a4e41049af8a6125c2094c0de9253092e34a496e4bd5a6a2331465f8cb9286a4d927b7d38b280205a4a4e8d59193631dc7789493271e3f848bcd04d1c0237e479390431d89456ea1e935ea483350c63b93f706da3c9c9cb916ca733319c9c58cc5281e3904237889f1a4e51a6a34935ea81336fc41c923a9ab34e2ca018d59281228d49b75403a216500c9cc921117364f8c77e53758132422aa04d38b281231b4630937526de3564662935126923c04a4e8d4318ee2e1c92087f10efe1f8458f91bd0b5634bc96693bf236a3bf490892fb159653048bb935f1b4e363c6c1916d1c06456c2908f8928c6401479f8be31806366ca099178a4834e2ca04924127c231b4630903d22124e2c9ba936f17c63dba920d40918c231dc77e9453200945e68bc8f96a2b741049a78fcb1cb62ce48ad5463993a41347e3818d1f4149a66c485d325a736048a05459a0ee09ac6b15409998650249c5939926de2e1c662935126923c04a2c938b27324b4c9b75459a57a516481e9108a81334bc7989358a8d751ac84f4d9b8b5e0fc47cb547f97e24e0a748cc9d1c02183c748904c98534ff479352e78e7e10f4973536b82ca183c80b52d3970e1fc49c5938f17c64192a2cd38b27324dbc9e28d43257a3bf49df87f128b24d6c97954138b5e4d7621b9072a7ab18249af4d59a71635649ea8c6d18c24dd49b7935d27164f546368c6126ea4dbc6ac949d26a24d2466281a328264b4a9aed35519863cc4a4e8cc503464b4ca4c8d28a7ab35649c58cc327324dbc9ea935526ba330c9ea93551e6234bc6ac949d198a52649b5535d834634a29ead38b27324dbc6ac8cc526a24d24780949d27aa4d749c5939926de35649a89349198a068c6148f3f28fe3bf2614c7f11a8639ac95e8c291e794f5669793bf1dfa4af4a1193d49f8b329465f8ca319723ce48eb909f1f8a0cbc86e535d9ab25274587936aa82750d45878f3ea8df16348b44d599ab233149a893491e025274661946f28263562a37cd2f1e624d54a3784710b1a3e826acd38b27324dbca4e8d431cd631dc6628cc3170e3564662935126923c046a18e6b26ba4e2c9cc936f170e52749a89349198a1fc46cd9435161e3cfc5f89064a6bb4efc77e92bd1e7a4d748c8877e9ab34d5479893df1a5e3bf43f89211257a3cf46ac8f27281252646948bf120c950265c38cc31e6234bc3f88efb281234a45f89064a883392490e52d39c723184636949d2716350c6628cc3170e07fc0d1829f024a5294969944118da33149a893491e0252746528ca7028a49a40a28c6118da4e2ca598efd27be4eba934cd2f1e7e32746749433209a48b46f58c7f124243bc7d08e8724d151069aa8f3127be34a46978efd193a33a490892fb280e4ecc9af916d1cb23d7c00787b71d9651048b4526989da49a2a19cce9198a330c00787b71f123b2c2ac90fd21e621842769168a9674e2c6a1929725f64f74a0394b326bd51be9c58c6d18c24dd49b78d43277e3bf497d8b85242216ac6548ca328de2c7c033902f298247b49af94331e0a04c473d87e7216642ec508853328c63e82a37cc61277e3bf463b9453200950ce72087d5048250cc7e55413a71631b4630937526de2e1c3f8941327c251bc832541398c21fc463b8efd28a64012a37d03d17c64422748cfb5202d515e3f8936f172e2e64a2b905d1d22271c12953d5a6e24f52614d38b27324dbc5c3941918514dae71c938b27324dbca4e873f087a3c4c9e28d431cd64dac3f8938b27324dbc7fb92bd27164e649b78b87207a5064884536ba40e3cf477e93df26aa4dc49568eaf170a4f740ff829f276652948b68e0311ba3dfa7fbcb8727161fc4a0c938ea813527470087f1271632746749409209a003c76590171fee527464e87f12716350c9b5916d20ba396470e852b001e4b4c8e7900328dd3fde30794a49ab32fa49c15409a7160e34a045381a8e639626cdccc526a24d247808d9b27164e649b793c51a861fc49c087f1198a4d449a48f011b364e2c9cc936f17524d746ac8efd28fe3cfc5f88b8720c94e0695e8efd28fe3cfc5f894571d5e4e0c903535d97524e2c9cc936f28023bf49ae8c29a7164e3aa04d2d30a5641726cdd371257a3bf49df9371207a4af43f8910927164e649b793c51a86))))) (q (q (q (ReplayFast.packedGroup 6 0xdb46bf8fd69f17350c6b98c611dfa4beca548c6d293a356464d8cc526a24d24780938b19862e347c58d2f1e623cfc9aa8b0f19d23dac7d089210a6648b49eb9433001e3e242fc902f25ce3b2c2ac935f070e405c85c8a611c92390410e90789f17350c6b98c611dfa4bec90894a918da52746ac938b280e4d7c7c58d7318da4e2c6a18c611dfa4beca03935f295252746ac8c9b18ee32fc6188e031baa4f748028c5517be516c79353dd9ae631b49c58d4318c23bf497d940726be37545c692971ab24efc9aa93dd048252aa7c5d16d277231549d78e61998a330c7988d291cc633a4a4c8e60a8b7242c7ed92a71abd4efe6ac8c55293a380c6a18d7318c23bf497d8c9b18ee33146618f311a5233a4a4c93bf209a3c9c3db8e7b28b530ce7d88fa6a9534e2c5d18c77200a350c6b98c611dfa4beca548acb171a4a5c6198c031c7235649c5878725ce1f647c586f3151646d48fc8d9b22ee1c1c8338da7111645647cb4f8b97ca4a5c60194131ffa3e2aa54cd5926a232fc65c835726c94e9e485921c9867356466193af0e9e34a29dfd49d1c0635cc6ac8c9b1942330c6ed890b1d66437c63c8c7f1cae3ec47c94c29a6a232fc65c92dca8b735cc636938b198a34bc0b494072812516c9af5469801e1edc7f88e7b1abe51a43b18c289ae74e2c6b992bd1dfa4f7c9d750139e0e3e9a6b9cd73198a4d449a48f012716350c73590130d42121ca5293bf271635cc8098487294a1a846ac8c531c72527464d93512692350c7358c77198a097c61993571e7e35a49d38efd24223cf48b694a9001e1edc7f88e7b1abe51a45ea8c28a95335cc71c938b202630cc66286a126a24d2479f8d69274e52a29dfcd2f277e3cfc77e933524223cf48b68b9d173e518a619d38b1ae6404c6ac8e39293a3f84a5493df275d404e6ac8c531ae638e4a4e8c9b198a4d449a48f012716350c7358cc3194e328c809938b18663bf49ef91c4986705a412f8d5918a62ea46b98e39293a326c9c593512692350c7358c77194a328c9088f3d1866500480d9111045a19cc6b0938b1ab24d449a48d431986087441492e7296e3564a4e8c9b1a86330ca4994271fc24d5472c8f3122da5054a0754b79e7e34a49aa94b722da5054a074d61a94a52049ab916d1ac2003c3db8ff11e7239ec6af87631e4e4ff4720909f1c9237445f593991e7d35869c594a52802097c6ac8c53293a326c6508c771986358472093fd1e4e376c7008763209a3f1c6af8d251a1e3aca6b0d49d1ab2326ca3c938b294a50046298c77186235843b18f27272e4e3a809c5ab1a5e4efc7988efd26aa484479e942320263a5c8b6942b1e7e26bc8ad92e7209a003c7c4888d239e15649e65013a7164d449a494a51052509c79f539782d2331466193af272e3cc469480b71a4d4d5e629949d1936374c701836d1d2e357ca11935716be07cc9378e8523d2404aa40d38b294a50040b4949d18ee4fdc7938fe1293a524c64d938b18ee3bc4826938f1bf2520274bcc9b1cb20db474b54b7a93a508c6e994b69ae735cc6618d2f1e624f52a34ce4128d23f129d6c0b727fa4e5c8fb86a8a8c73564662935126923c049df949d18ee4fdc7938fe126a24d24966938b18ce34dc80d9111045a19cc6628f010b5652746ac8c9b18ee3bc4a3194791bf23f2c7628099275a29048d89043271d404e7e38d1120d54cd6a4e8e031ab233149a893491e023f84a31546998ce39040889468a8f35274702935720994f569a88cbf197247fc77b4f6fa6a232fc65c92dca2b75274a118c67271631dc7008e051e4e3f2c5f580b71ba246c452093fd1c820bfc8ad542b998a4d449a48f01277e3bf495e8cc31a5e3cc49aa94271ab135ce9c58d73257a3bf49ef9351197e32e48ff8ef698573cd48884d73a71635cc9ef93ae9ae730c46b9800f23a635646298c2b293a326c7f890e32446357c8018f3923a21edc9c5938f28563dbc0b4825f1a8639ac63b8efd24223cf45ce8b9f17aa3c9c9ea916d28f2373a9eacbdf1cf6319c4b68a711ab24e2c9a8934906da4f54a528e45266a404c79f8e4b1806125c7734d7398564e2c7b794a927be4712a54d49d1ab2326c62994252716319c12f8d431cd631dc6628cc31dfa484479e916d27a63c9c9fe93af1c82026408894a91e614f4e629949d193632846618ddb1c022f547e38d5f1a4a33bc7594c2ba71635646298f6f293a326c6a18e6b0d061e1c2af92e7294a2e8c77e92111e7a4d3e9a792590f6e45b46e9926ea69f319c538949d2716350c73592111e7a0bb492c916d1ba6380c72c90c51f8e394c290934e97474f7c5d151799b7a2fac24b923aa84b5274a128e58a7ab314c633938b1ba60db493794a51c862a0c9ea908697ab4e2c5ea8d42a84b52746538ca31ba6380c7e38d251a1e3444a1288d697ab242c3b18bd4a69f3494846934f27a92f568b69259294950ae6ac8c53293a326c65094931fc233a43a7922d209a379c6f491af28560cd423290fd1a3e34929d6d0111b660ef49d6908aa4b32a3ca074f6fa7163dbc95e8efd27be47169a88cbf19724b7268dcdbd2471493e859924f21e54c9e5f580b724752e8e9a88cbf19724b729e2d351197e32e496e4f6f9ab24e2c7b78efd27be4d54a4e9423278a4e2ca00920718a62ea412f8c9b1a86329c6518c3106ae22345d1943f286e) (q (ReplayFast.packedGroup 6 0x390c0ff88971db652ac72087d508624ac4a528ab920f139de6ac93591df64e2c6618f311a5e350c7fc8efd269e318497d940726be3754a4e8e0328fe326c9b88d29079a1ea465f8f6d182a30446048c0726a232e41ab855f0d063b6ca5293951b3a39dc82081551c2a14847638f0718f539de95893c10dee41f263dcc7b216d4d5e1e18f90a69f35647fc8efd1a8639ac79e92bd293a51fc64d935919864dc469492111e6234bc3d48cbf1eda3054608935118ee32e49a7935722da39dc76d9479197e3db49a88cb91cee3b6c9c59259294a350c7fc8efd24224af49a7935722da51fc6298e6b1e7a527464d937119864d647988d2f04be51a463b5479a8f24f4c95890051e4e02649d64e77a7164964a528d431ab23fe477e9211257a4d3c9ab916d28fe314c5d48e6b1e7a527464d8cc326b23cc469786d51df6302460c8c0b2846223473b90b321e639042c78e451ac6257c79252599a863fe477e9211257a4d3c9ab916d28fe314c5d48e6b1e7a527464d8cc326b23cc46978cbf1eda4d4465c9259281e3b6c72093d0a6af51fc629949d19364dc46618d5926b23cc469782d31df632fc7b68c0b27164d4465c8dd326ae5094a5287b724de390c4468a831db652ec9af534fa8fe3fe477e92bd18a6350c7358f3d293a326c9088cc326b23cc46978cbf1eda4e2c9a88cb91c720d5c3c3855f0d063b6c973934f294951fe9ac8cc326e234a47988d2f0fe23fe477e92112716500c9b7947f18c24ef2a3fcff91dfa350c7358f3d26b2330c9b88d291e6234bc3f881a328fd4dc66ac8ff91dfa484466193591e6234bc6068c071a8631dc9b88c6125f62fcc73f8f2717923dc463b8d591ff2401473f8f2717be330c9ac8f311a5e350c77e937118c24beca038ff70e9e3154a4e8c9d02d21ea49c593c7182a3044a2f949d1c064d6477d938b19863cc46978d431ff23bf49b88c6125f6501c9af8ff726e6348aa2fd2b128124f5a73fcd431ff23bf49b88c6125f63fdc62a8ce9293a327466193591e6248446978ca11bb63acc8d78d67055e242c73f945f22d94dc67fb938b1ab24d649e3901b222208b43398cc31e6234bc1698ff91dfa3bec65f8f6d181652749a88d431cd632e495e8f3d29264dc4a4f94811db64d7c29e94bb8c1252ea7fbcc771ff2401466193591e6234bc3f88efd1df632fc7b6938b28064d446a18cb926de3fdc5c38eed18c24beca299461146a0494a528edb25ce0514a594f71a2da360c6de914aa8af390c93a4ff79a863fe477e938b28064dbc7fb8c6125f6330c9ac8f311a5e38e41c6945725cd3fde66193591e6234bc7fc8efd1a8639ac95e8ff71e793bb65c38cc326b23cc469787f11ff23bf46a18e6b28323cf26acd38b1ab24f7c9d74d599ab23bb47b893d51ae631846a18c771dfa484497d916d171a360c7938dbd1ba202dc8dd8a41085644fc84590eb1596215453c90da9ba331dc6ac8f271a8635cc6308efd25f63dc4908916d1b062e349ea900517ca4a5c7268c031ba227ac0b191bf22ee1a1435f81ff1f1535666ac8c5527163bb4a5294a91ae631b4a4e8c9b194233146618ddb1c021d8c5d18d5ea38b4d4465f8cb925b93bb69c58eed27be4712776d3d510523dc47268c031ae631846a18c771dfa4a5c90892fb22da2e346c1900517ca3bb46ac8c55295235cc636949d193632846628cc31bb63804a6093d518ee40146ac8d73293a326c9c58cc3154e320463f92e71ff61f647c485591ede4f5463b900517ca350c6b98c611dfa4bec7b8921122da360c4148c0329524d4465f8cb912da4ecc9ca90731c86394c7b690f31db53dbe6978f311edd53065d190e29ddb3c9c8bc849713d6058c8df91770d0a1afc7c5d0351f2d2e8e5af81f31d663a146778fc722d13dc69ea8e4d295235cca4e8d5919364e2c65f8c311972380c62a8f7127162e8ca4e8d591ae652a462a8e0327aa31846368c9b198a4d449a48f012716350c63b8efd200a4bec5f28b8d1f163c9c776896d1516024c2d594c1204a4d7ca048dd51f96055482089bd0a423fc478393bf21c53bb69ea8c771a8635cc6308efd25f63e2c7938497293a3564a54900517ca20a46018c9b271632946538ee726a6392c3ec8e5325ce3bb472c4f71a94a0db47eb8d5f0e6a1eec00a81f3232a3d148e48e851ee23fec86e869b1fa63f6a9dfcc79216d3bb65538eec9f1752746ac8d73295231547018c6d193633149a893491e0232849c58cc31bb6242ca2d8d5f1baa07cc759935f1d0a33bca038fc71f414f569c593d527be4eba9ead3d51ab231547c58d431ae6318477e92fb159631b49c592971a6e4844a54949d193631dc9ca94072766363c8b68e0328b63c9c9eb8d431ae6318477e92fb1f164e5463b900524222b2c9d9916d1b1e2f7c9df8c28a7ab330c6978f3127a94f5e9eb94a4a8b732fc618945a9f174e2c7c593df275d3e2ea548d7318c252746ac8c9b198a4d449a48f012716350c63b8cc31dfa484497d8b8d1f1652949fb938b1f1652946b98c6d1dfa4a5c69b8d4318c24bec90894a9293a356464d940726be31549eb916d27724ecc7308e4326aa10c4a5553f78b5634bc7988f3f26aa4fdc5878f2718aa33a47b5943b200a3e8472d916d17be248435f8d831b7a48b48bb800f02c63b2ca19502fa3b64a0e5e59282a86748ec7249016a7af) (ReplayFast.packedGroup 6 0x39da9ecd1131f363ccc9ec54cf90164c5a979c10501224bcaa66d20715123abaa65d08b14f243aaa64d01d278e4f4280ac401202a4a22a63d1011b5a3bdc67686e1005a3edaa62cc250f8e408e5ef84012086408c91b54bd98324b34a5e92d724113ba66c68ee8a9873d1c85e50299c82406c21e83950c12480c79a8af91baa42d2968cc57111a522a82bcf8d1f021dfc8c79056a96b3a147e3548b9ba6522c92e4eb98e7e10f478992911a6e31bc6388f9f28fe529c78d8672a8ff51fc5ba8eb8a5234a4477e8f791e3619caa53ce6b27ca2e6c5ca8f791a6e3bf46368f3ca6ef2f7c91d538d97be502292bd1991f5246848658cdb24ad39fe7a88e7ea97b16ac60b8c131a8233e490252799832464411b53e5a7ca34dc5d08f7927873bf494a53e598ce3bfc97d532d9d164cb46358c6927c93a2e6328c6327cb51fc6ae4f41a22644547a093d999663bdaa5cc0811e0942be4e18495091242bc86591e108e950466c287e1163e019c8d8917523da3daa8c5cbe10efe1f848c591b325122e427d7c57b1f5e3dcc95c5491925a41948439303a37a02aa774c3c31dd2470c03d52e399de448a9e5ce39125239da94ad2951cd5510e62b888d083a49bc3f3910297a708ac31c91a29b9736f46c28b6b04be05a4875908b208629e45c891bb13f14b3e96692cf25af330496b4c1b98f634dc75a8e689e232f8c5c1813d0bfa4342a0bcbe31706505a5c0cc07181a45f29e6cc550abe1d8c739ce732089456e6d983bd21d550ae3f8825f225e41941fb908a9ac338046b04e7598aa157c33e88c321c639d4852538f9a5e16ac2148f311cba445c67e8d03182a3d429cbcb3d1d7e3b547db4edd8b563b729cccc07181a36a29fecbdf1b7a4bfaa0ac88d292d35866b09298a96f48846b0c32f2435525e6af8fdb292e2d7aa31ce41113e50f4790533597c248d25eac55f1c021d8c7ed51599e424c4621893109b4f33bc8fccce920d55196a3290b0a7bb422c8758a79172150ce7008fec9ed736f491d89a11fc539866d985cf21d53f7609e89a91fb94fde8568977219d4efe62b8dd7150649ba9a3c98f0b9e36e49a392349edf48ec875908b1c92257c7208f97a146230c6b152d7997a3e6c8895173a2e6437a612cdb717be410c81192889b2f31541ab8d5ea04f31548c291739fe2380c8c3c00f1ff546162af8d5ea98327641718ffea0ab33b43709054a5db36346db900f1ba24bb496a8c7b17c2370c1e194c11bfa3b8c2008a4d208627ac0b19025230a461c5d3917322ea23b47a690271ee22ed484c8d391b2e309496b8f96a98336dc6e992bb1cae3904710875f1dc61004526904313d6058c8c291732132365c7c74ba39eca35ce6b9916aa95330ec85b4f8b972a3d94a5951bf98ae119467790db9926497a7d8cfb11cad49ce6c99272a24b33c467b9124a6d733a49b5545b98ae22344f6945aa5ab4b548f8513f9d6a47c26e8ce6b1ae74b5490753d59416354aa59ceb51f6551867549212a8a70f0c8974eed99c6337c8b154819646441a9b9cdd504824282a2fcce9071a405a9b2c8cb26c93fde31990d09ee336bc9444e7fa4123d029ded113225a32f47cd54bb82d244bc91d8e2f1c92429aa3ccd8d28f142ee85c83332175509669b8e45028a18e47cc8d6311960c541359058a7a347ec34491ff19663b6aa07cd2f05a61ea47a68f8f1f4637247bb8cfb1a4d4eb65ef93011c4a47fc19191a0a7a7410c7715469892e40da92ccc07181a452aa3cc3c31b0244c436d8f4d232147c69078d509a77381c69d5459a46a40563e39236a8ff4bb475c5331900e3ac46bc90dea8033d94807900b1cd63aa4778920ea0174bb48054c7b9d6a4b027e2cf651d513b5e6ea8ed6a6cb0c5482d5351a6a232fc65c9364a7af374c62b888d28464e02763cec71f8a4f5a767c6f126dd3b1e6a18e6b28ee500c9b78ec71a8639ac767947718f6500c9b78d5909e63bac5ca8ba1170e350c6538ca31862319ca008c57111a508c77e921122da380c6e9933124de0abc2908ac103321edca3f904d26be2f6c6468c9511ae38e44f68929294a40549738bb714c24aec0338e41070247c4a2c4c7ba57a3fe477e4ecf9e7a3fe477e4ec79d8e2e1c6ac8d43198613cc4498eeb26aa3cc49e38d2f20361fc4888822d0ce63de477e9211257a45b46e98e031d9e34a45f881a3176d3b1e7638f3ca5c300449704ec79dfa4f7c8e24ecf98ae35642798eeb170e31dc6748c9d2926413400787b71d9649bc341846521fa3494430900525ce2f8c0928bb69f8b3fe477e4eab911a315c6e9925b13da2374a2d8eab1f89516e72388dd1ba63a229ebcd591a8639ac9088f3d221617f49b74e779f025276465905aa95736fc693537f8c1e2bf49bf537194c2182483c547f9952328c07f82411e093b5e6548ca30482428476b8f04a69f0cec89d4d599a8635647fc8efd269e318497d947f26b2330c9b88d291e6234bc07492110f523bec65f8f6d182a30449c593511972501c9af94ab28fe315466193591e6234bc6a18ff91dfa4d3c63092fb280e527464d938b278e39dc9eb8d591ff231dca3f949d19364d3c73b8c551c064d6477d938b19863cc46978d431dfa318497d940726be3754a2d8f2726e234a48028be5180625b40b487a9182a3044414940926a64ac47298ecea95745b46c193b3272a))) (q (ReplayFast.packedGroup 6 0x325c86d94f11abe3bb45af53a5a5b610a4a818d291e7e33049d252db98224b6aa81c20d2642396aa80c8071ba6496c9378ff103324394a7fcc411cad53f67298c5719fa30742328d2924be044c49c8f2f1c224ac2a7dce0b273e06bc0149378a9f32a0ca4554f798ae33bc23291bf24be37cc7974edda9ba538c8048efb1a6e406c8888f651d523bc49078f8b1aa2374c7d9938f16f23aec735947f1f3e2e2c6ae8aef0fe22f8ca7994611c0e282c76e8c99192a401c4d484f31ee248d49ad8ee31b7638e414f812503461d7c98e93091a5233f49cf8735134642d47bd90a29dbb538c8048efb1a6e406c8888b791d763d947548ef1241e39aca3f8d5d271e53cca308a0b1c0e376c7c58d5118ae3b74a78cc571ba638348df914b00a246bc895902f2249452e6e9925f24de3d24a7ac1991d6e311c72b50db98ae374c3418a1124b64a0c86d51bf98ae383423291bf2506496aa79cea91de23ecc3f890091df634dc80d911116f23aec9078e6b28fe3e7c5f18b93171635740b48e2325c244bc5db90431e42367471c829f1dc648ec98e8dfd1c9205fc7dc54dda0123bec69b901b22223d947548ef1241e3e2c6a88c571c1a3ecc5bc8ebb1cd651fc6ae900f271e538c21494dd29ca32d46718cbb19be33047808c07181a304460a8f6d1cbe53cca7287a920123bec69b901b22223d947548ef1241e3e2c6a88c571f662de475d8e6b28fe3e7c5c587f129c610a4a7a8be329ca32ec2148f6d196a1ea48048efb1a6e406c8888f651d523bc49078f8b1aa23ecc5bc8ebb1cd651fc7cf8b8b02d21fc4a718f190e7e10f497094191fea2edc8218f2109e63b6c71c829f03463b8c5419007260e3cfc6fe8f7ea9eb518476e8c99192a3cfc80381a329d153ce805880729e6402477d8d37203644445bc8f9f271e3c645ef94f517be315c6c88aef1b8626a46db9237229648d47298d8d05e63c8476d835729e153d68038c9b20123bec69b901b22222de46ae880718ae374c7cf938f02d210a488b8e0329da4c7497094091e4253bc90254f3a8c2376c64b929f1dda436c6218b5f0d06438aa78c241287953be5418155291553b67018807204e46143dd8015232e35d491594eb8ebe395aa74c4f326b53b765bc8ebb1eca3aa4778920f1cd651fc6ae94611416381c6ed8f8b1aa2374c7068eed03321f0c75b8c471cad4e3e9c78c111db9538ea7190091df634dc80d91111eca3aa47704ef996be39ec3dd919b218e3be485f54e19b0a2e2c378912f112e44ea8e0cbe91725538e8048efb1a6e406c8888ebb16f2538c6818f65201e3aa4778920f1cd645aca3f8f9f1aba36446c28f311a5e4fcc76c931d2016315433e855f238231845d5850f23e253845f99213192e41140f98e8529ce53a28e0d0091df634dc80d911116f23aec7b28ea91de2483c735947f1f3e340c7988d2f27e6470498e54e3a0123bec69b901b22223aec5bc94e329d63e845778f65201e3aa4778920f1cd645aca3f8f9f1aba4fcc76c931d2016315433e855f29da31845d5850f23e253849098c971d4a41149cf8b5f002a370474794ef1f4225b45778c0317ca512c72d8e5f086e1a9c8318d451c92534480354efa9de376c6508e011dda3afc3078d28a9df401c99193b91cb62f848068e5ea9db406c8888b791d76483c735947f1aba3d948078f9f1db2402c33e8c5515de3e2c7d98d511fbe401c64d918516be4efc9708f20a9d7538c8048efb1a6e406c8888ebb16f210a488b87a91e6233047808c07181a304460a8f65271e397c8078ea91de2483c735916b28fe3e7c6ae8d911b0a4fcc98e8ed920164704630850f23e22fcc8a58dbd1b82484c7529204a9d3401c6dc9323277249646a654e7992e38047e354e58f523cc2a68ce011d7d53867b28ea91de231848f88c551b0a2e2c0b49043225e3b8c44b93b31512439480381f3193637e434d8e851ff5470680d911116f23aec9078e6b28fe35747b2900f1f3e3b64805867d18aa2bbc7c58fb31aa23f7c8038c9b230a2d7c9df92e11e413b666c287f1170e2f8c76c54e3a0123bec69b901b22223aec5bc8cfd1c1e33ec60e8cef1eca403c7548ef1241e39ac8b5947f1f3e35745c58d8529c647048058c551a524e3c3a78c9f15de4fcc98e867d29c2143c74d80151d023acc7a28ddd224e0c8c41e94d120a547066c28b8b17c64e3c3f88ed9a25e3c445aa8fb320ca318437891f0a9c7402477d8d37203644445bc8ebb1eca3aa4778920f1cd651fc6ae8f9f201e33bc60e8e0f19fa538c5f28b8b241e068c9c787f11e2241947d986f11db1538e8058c55271e2bbc9f9931d0cfa157ca708c610a1e47c4a718d9118062e2c5f28bf3228a25b40b48c551b0a33bc6de923925c244bc2058f2116aa1bb470c90731ca64702a71d2131bb6325c7599044a383470487254e196f23aec9078e6b28fe357433e8c5519de383c67e8f8b1f6635447ef8465200e326c8c294df96be3acc6f8926ea9bb33f43d48f309f6b3ed487e54d79b62535a86dce0d1ba6315c86d54db89da5212a4dcdd329353ed67da922ea9b33bec9e8901ca9af293480c54d584f60bcc98b54d389e611a498b54d19c5e44ba7a1cd091a0a33fc9eccc11182a3d0c9ec4fbda07a3ef29b2cbe326c9533e5f18c6d18ce406c39f843d1c724f2c5db94cf299139de5f18e390b46) (q (ReplayFast.packedGroup 6 0x1f8493f91b8aa2b174c6c055139eca3aa47705511a5ae3e32a25c7c31d1e3d6477691252259460e85f90c70d1e3d1aa87cbe91b7a36145c585fd2a1e17f45f48dbd1b0a2dac3bf87e100ce460c8d891ed289648e2a87d0d123822ef46c086a921d5512e7309230aa073d946e8550d9eca3aa2a79c7c31d1e3d64776912522d233bc8b192619796498276ec7f1171a3b72a82c7f11b122e343788be3225e3b7689d895b20c941d68b48cb520e9538e5c3829f176d53de8048efb1a6e406c8888f651d523b84a7b94e320123bec69b901b22223b747b28ea91de2483c735900f1d7651fc9c7950520162de46ae850f100e31546808d0329e653dca7190091df634dc80d91111dba3d947548ef1241e39ac8078ebb28fe4e3ca82900b16f235744038f9f18c247c46c48bf312da2bbc0b48b8b1b22340ca728d0119f2388c5ef8f312a1a326c64f90071a5236dc6019259228a3534a8186bf289648dc9da8d2715e626ec7908e0b203241cc72484971c723ee498e550da03644445bc8ebb1eca3aa4778920f1cd651fc6ae850f100e31547cf8c6123e236245f9938f05a636446808d0321be4cc40f98e411d0a537492c8d4d0d7e54347988de51bce382c7598d2719d2512c694550da54a375479080111f4553ce9098ddb1c0e325c69d92a521be24c46f6950b8f764aa47e05505a0123bec69b901b22223bc463091f116f235742b995051dc153de8048efb1a6e406c8888b791d763b747b28ea91de2483c735947f1aba403c6808d0329c63e2c6a88e0d1ba6315ca7b94611bb6381c505950b20123bec69b901b22223d947548ee120123bec69b901b22223b747b294f728c23aa47788fb3271e1fc45bc8ebb241e39aca3f8f9f1716340ca798c99192a401c279935b034634a2a79cbe329c6402477d8d37203644445bc8ebb1dba3d947548ef1241e39aca3f8d5d29ee51845058e071bb63e2c6a88c571ba638347d9938f15de452c028902f123a003c72b93a50ebe401ca798ee2aa17402c64b929f229624c494d8051235e449aa84c1250a564182a79c4f31ee153de8048efb1a6e406c8888edd1eca3aa4778920f1f163544a718b791d7639aca3f8d5d201e53dc754938f29e63b82a7bd00b100e4b7c770901b22223d945bc8ebb1d523bc49078e6b28fe3e7c6ae938f02d23e2c6a888071cba401c681901b22222de475d8ea91de2483c735947f1f3e36449c78bdf1b863cc47d98db715de26a491a82f3246e35446ae880718ae0b4ca728d0119f2388c80492591a9a540c6118029184234a4693874f1ace382ca808015150635d4790801125da435a96fcdd319363dd49d24e5d9ba636347909043277e3b8c0cc94eb9bfa53aa9d2ce031f8d3dd662b800f0f6e3fc493794fd8d06357a76ed0091df634dc80d91111eca3aa476e8ee0aa0f43445e192349dbb402477d8d37203644445bc8ebb1eca3aa4778920f1cd651fc7cf8b8b1b223574807938f29c63b74630857323e22fcc6c4950520163154403850f2a0e2f6c6438c89193e325c64d9213200e36dc92c94fd1baa4b8479054fda9fa2fcc9c7896d15de10a47ba8cfd19824e946a292371cbe100479b8e5d1dc63cfc6028dfd228a395c4dd891d20e63fc471c90e4aa0f3b74a7190091df634dc80d91111eca3aa4778920f1cd6403c9c78ebb28fe2de46ae857318c247c4a82900b0a1e201c62a8f9f1b1225b416990df26622d7c00a8e411aea3a3ca8390091df634dc80d911116f23aec7b28ea91de2483c735947f1aba3b7480794e3271e15cc63091f12a0a402c287880718aa437c0f98e85002a35d49988e4116be3e7c6c48bf3171636445ef94dd25be39046c48b8b20123bec69b8ca11c06395c6f894f6a5bf401c92c94fd25be2d7c9c78aef1bca379c6fe8eed1dc63acc2008cef19d24e9491b52df9cae37c46f694f6aa0f484c6ed8e07274e395c7248ded1baa3bb479094e51e623acc42a801117ba33bc6748fa3281e34a472d8ea517ca397c98e882920693dd6a7e938f1e6234a4a7d8f371cba33c467d8cf728964e7c7058e571eea0e22a7dd38f15de397c9908d44a9fb10a4a728cc11e0153de6ea8eed1e423cc442a94790022503c39a931ca9bb3d946d88db71dc6401c34d8f92aa0b402477d8d37203644445bc8f9f1b122e2c6ae87f117c64b84897934d1afe38bc5aa931d20b605fc465904f1f324c24a16c91d0b4650b276ed0091df634dc80d911116f23aec7b28ea91de2483c735947f1aba403ca718f8b1aa2383462b8edd2016201ca8294e320123bec69b901b22223d947548ef1241e3e2c6a88e6b201e3b7480594dd1ba63ecc9c78aef17be53dc6468c9f1936401c4d48db7246e53f49d254f797be538c8048efb1a6e406c8888f651d523bc49078f8b1aa239ac8078edd201653746e98fb3271e2bbca7b90091df634dc80d911116f23aec7548ef1241e39aca3f8d5d100e374c7cf938f02d2380c97090431e423b8c9df875f0332395aa7bd007135236dc91a9237176a394ca7b94fb17be402477d8d37203644445bc8ebb1d523bc49078e6b28fe35744038c571ba63e7c9c781692a0e402477d8d37203644445bc8ebb1d523bc49078e6b28fe3574403938f0eaa461400a8d751cae428457c875f0e6a358c771939f10964b7aa83d31d28124b849cf94ef1e415416a308ddb1c0e) (ReplayFast.packedGroup 6 0x361469b855f230a2d7c00a93bf1e8a3c84a948163106a48ec7f18e491c8224d47cb555b9b0a3bcc7b28c7b1a6e3c645bc8ebb2a2e51fc6ae8b8b2a8a53dc96a8e0d18a6556c98e85d322ea155c41a94cf200e326c7b78d851716174c8ba883502c616ac6de938d208645e48458ee31e823904547889f1bf23d849e84f6fa8c209dc7c381a718863b8c86f8db316be422c9df889f1e413e1e7008ddb19364a647ed8e8f142249848914f619e4203fc6eb925d24be3d747428f61209a1634587876d1f423e347c38c112409556e7b292d51b0a3bcc63d8d912ab6314cab08f6f28c1556e8038dc31b72533c0ae855717024642a67cfdf1d6a3eca9b2cd851b22155c5c0917e9edf2f7cab18c9b0cfa314c6c28d371b7a157c8c28b5f002a4efc7a28f212a52058c41a8f6eaac73ecc7548ef0aac3326c33e8e0117aa46140d3955f8f7607cc8cb8e852abb48ac7fd5545aa8a5574aa28b9b0e7e10f47898f1b2abe444480d8d3719fe3e84ab08b992222406c39f843d1e263c6c33994a72016544c5f18b9b2222406c69b8d091e32444c7a192010e7e10f47898f1b0ce63de477e8d07183636245c68ba92ac60a7c2e9917523e62c7c583854b26ca419471a94d310162ec42c18fcf2992300ca678f8d161e3274aad556397c62e6c888901b1a6e31c4637873f087a3c4c78d8673294e51fc6ae8f791dfa32c46578cad1956306c6c48b8d17523c3c0bf956329a6202c7e794c91c06543446e9559163e527482d8f811c3a04dc59690ef1eae42c2ab1cbe325a555863398f79172a40147d9555f9f165512aaecf8b22223ae480d555b9d863a7c72c5559aa52556479a9013a0261482aacd52922ea3cd471789d91e09544e5cc901b0e7e10f47898f1b0ce6529c8058f791dfa2ea49778be30de24b4aaa5c17f11ba413a969cd89171a4b4c8328b1f22ea225c8bb5557a2ea058a969cd89171a07fc5aa92d2aa8b5514888901b1d725514aab91112036407496792cd2a95555eaa2911120361cfc21e8f131e3619cc80e8d3718ce3d0c6a88f791dfa3cf4aab9111203634dc39f843d1e263c6c3398f7919fe3e8473490052222406c69b8d09203a444c7a192011a0e32ac5b6873f087a3c4c78d8673294e402c5c58c1b17c6544c888901b1a6e40747a191910efd544ea8f8ff5176e538c7e794c91c72068c7878e032a25555e888901b1a6e319c6a886731ef23bf479e8e6925de40145b69111203619cca53900b1e2246443bf5555971636348dd9132aaa74b44aa8ce410482553e7748f34aa9b46bc7db554ba03640748898ef7196632d47cd5549971636348dd9132aa8f315caa391b71e6a53e64ec94f8a36f36348db5547a03640740088f351dee386ca3e54f59c0e05fc7d39189a77e0662926cb8b16d64344832812516aa49348c49130a8973dc49ee51b5992a380467e858d2a7a003c8264d41a0864f72a78c9ed11ba42c2a86ce031a1240748898f432402341c6558e39146a068ca8994c89f4b444479a8f131f4a3c3aa89c8dd1efe3e32aa2d54516f23aeca8b947f1f3e544c5b6900b16f23aeca8b947f1f3e3d9496a8ef318f634dc6ae950d29e23aa477854f19c06315c6e98e0d1de634dc5bc8ebb28fe3e7c6ae8fb329e250447018c5717c62e2c6a094e3176e4c7471c81ff024a05fc9848f4f1b1a46d2a78d4611bb6282c64a94f1237e3bb4a2594f4aa1b401ca0994612a1a548aaa2cf652a5d550e10c92349ee712ec8518f732a8300b4893553f946a4182a9ecf591f923afc01691dcaa77376c48e81991eb245949108e1b12624ae2a9cd52902c6410aa9bcffb2a6b003c5ac8f591f923afc01691ccaa672e2c29e9478aa633d94a97547d98ae374c541947d1d4d54be7548ee0aa5b315c8da552b963e54a47d38f20aa532e2c0088d8d22e952765f181252939549e7d38f7b9ef64292a92cfc91add548e63d952317161f8458f91b322ea3674a8d903aaa47547c7d98ea91de1548646e92d0aa3f13cca0b551da05e496aa8dcbe3135254662799234aa1b282c7038c570ba600446bf8f211506522aa09cfbb1f663aa47784fbb9b6e2f8c4d484f3246a3eeca0b504ba09636dc5f189a909e647047dd9234a0973ecc7548ef0a36f2e2c8c89130a36b3c846bf94f89e9f05fc62b8dd3171644cc6c091b10db6410c771875f1cae24740cc8f39277e49bc7908373214a414c7208e491f1e367c91d4d419c06315c5f18dd31e321dfc3f08b1f236245d46ce8d8d1cba48ec790817f18762a0c9df931d218a0664a048497216e46447a08155182230546a08f4f1f0e33bc70c818d24cd50467018c570ba6004498e8f211afe05fca7c55179eca3742a89d5131eca540c63d8f651ae62db48058b791d7651fc6ae95171eca50447548ef0a82353dc7d991f11b7a3bcc69b8f1917c636145c58b6b1e2217f409e877f0fc22c7c03391bd282246348c791b1236a46dc8ba91ed01564c7491d8e2f112e2d5417b885f00223f8ca6590eb1e8239247908e411ac6491c5e08a831bae41647cc85a328863ffc9e883452096026473d9095217e504c1f88e191c2a3d3aa8bd5172a1a3bc2a8bcef31a6e36147b28b8b1f6647c4a308f110bfa3f747068c571bb62c7c033900722ea47b464a8e010ba60044730931d1e423b8c2bd8dd7034e53cc94c51b9971636445b682f71726)))) (q (q (ReplayFast.packedGroup 6 0x3d9496a955b174631ec78c8b791d7651fc6ae92c70fe253dc5f19141200e51c498e94e31f663aa477854719ba62bbc3f8817f28e22e2c0b48e5d209644baa38d4611c0e5484a3884f31f663aa477854719c0e05fc7198be317163dc4a388ee326121d7ca7581a7123a3d645bb8fc91c3a418451a8d6e9edf0a7c8324ef39b3a48d2a38cbe3024a51c28a0cbe325aa31ec3f891411c0638cc0bf92e12a59450698e94e31f663aa4778555ba03644447b2952f20364444a818f65258e2db4aad900b15de45047c58f6518f64b1c9f9931d16f23aeca81947f1aba4b547798f6f2ac651828a0d4cf200d556e80d91111eca54bc80d91111eca1fc47888fb31d523bc2963d2c70e7e10f47898b6d1e3619ccaad91411b523d0c80d91111f1536a66d4955b172a3ecc39f843d1e263c6c3398f79200945067c591112036529c63752c79d72406c8888b791d76545c94ed47f1f3d55167138db7275136a66d4955b173636245c595451f16444480d8d37195632b462a929d06ae55dc98e85d3258d4a76aa28b8b0e7e10f47898f1b2ab636246d48b951f663bc47548f8b2222406c5cd8d371a0e342478c91132402482467f86731ef23bf45d494c915964a745c594ed263a174c963d191226155d664d8ca12ae94a767e794d5253a45dc2ab92c6aaf72e2c2e995569b53556c39f843d1e263c6c3398ba9172a3eccaa28da91f163de477e92ef200a2e6c69b8d071a123c648899201241233fc7d08f011e661cfc21e8f131e36306c6c48bf3171636445b795732af6315439f843d1e262e6c78c8d371e3619cc7bc95731a0e34248899201241233fc7d08f011e66444460d8d89172a2e2c6c88b6f01222b2c8a1914122ee44f46a095150aae14247938f0f1842376c64b855f1f9e3334650904518860c3494c8f811daa3a3c30e956d24c2448c8348ce91b363e32abdd4c92af60d5c62a8d091942326c7cb94c51d66377477b557b9f9e36e45449365184136a6aad901b22223e2a6a0d02523da47ac5b58dbd1a8139c67388ffaa50b326c62a867d230a2d7c0f98e85298a3fec6f3916298432f846dc8bf3201a502c7b88f510d7e30848a192851b5155e66229052aab7556c888901b1e8655e283acc0310524d4a7a1d01d18323d0c69b5579aab6444480d901d2af24b3473f9074aaf3556c888901b1a6e342480e8cff1f42341c7808f3322263bdc6598f9aa37f376c64b91beaaef201c46e90b10cae15647f88f0721ca3104aa550759e6641d2abacc552ae953b662a8c9b1c0632846848d0719fe201ca7690270abe461474b8df11bc21eec0f98e8125523acc7d4919723d2449c674922b00e641ac3af88b72199555eaab9042aaeb3e1ca998c4321bd55260089548a9bf314c70694df1f2d55ce33e8f0f18e3174c6c28b8b232244c2637c73f087a3c4c74592ad1a6e31bc6389571a8fe3572ab7d0452a8300547408e8f1d9206ccaa055159b0a2e2ca8a556d9c822cdc7b988c32405493e8c884929cff4b3496b8c19182e304c8898cbb19fa39fa666cddb1a6e32c4655901d16be00547468e8f1dee4aa46768de511ae333475f55339c0232846ed87bb002a4aa47478fc112624882a62cced1ded408e829908eaab7556c7b2952eaa7336e45f39238aab337d4937555baa8a2de475d951728fe3574aad88071de63d9463d8d371e3253dc96a8c532ab2556c7b292d52a8a2de475d951728fe35747798c7b1a6e53dcab3953928c1556698e8f61192e326ca3090072ab2408c6db8dd318a6201c1ab868324de0664a758ee3298a4f42811d0e5061a408c4468a831e4254cc9e850239b6e374c629950124de37f42de87e71dc6408ca628e53249e4f42678c373214941d68898ef719663e6a94ec3990c163d42ab5cc030d4241ca7b0cf6525aa314c4038ef318f634dc8f290071ec2374c62988072ad64a746f390daaad71a0c9a54f619f2e4bb696a8dd316be49bc72180151aea383454180511e424bb4a308ddb1ec147966e988071c0647947018dd318a6201c94e8683269547967cb87bb002a07cc8cb8d751d0a53ac9158ffaa53b374c62988071882395c94e8198a3c7310c6228c410abe374c6298e0d100e395ca80891d03320e241b98a8308ca3ce48f091e323ca414c85292290a922c4cab590cb24e645946789074aad7334472755699ba6201c701855f1f2e1eec00a81f3232e35d474294eb24563feaab3cc531c1a201c6ed8c971c0e436ca80918500a255967b08b5eaa73314c4038f191eca3bcca9c8dd318a6326ca765539a00e55642af90e5188a3d5c6f58dfd28fa3b8ca9c8f209eaf157c5ef8e3318a6201ca80952d1c8600446c68f4ea633374caa5888d263155666db8dd30f762d7c00a926f1aea53ac7719043298a058ca948f2101fe0234aaf8f41234d54de7009536aa1b325c76a8e8f1ee6005462290449ec33bb47594f41997a35baaafccbb1add3dbe6299560aab72e8caad8ef31eca2de475d951728fe3574aa294f71ede4b546298e0d1936557c64d92d518a6361463d8d371e322e2c5b78b6d1b7a558c98e85d322ea47cc0b18835208645e49c68ee31bf244e47a085ab020a3f8c9e88e41113e3d82aafd46104ee3804aaf8f869edf401c4c793231d523bc27cbcc551abd52de0d38dfb296d557e0d38c432abe437aab1d56317be326c33e8dbd18a6) (q (ReplayFast.packedGroup 6 0x44847908d751baa090485b546f82fe15cc0078b591eb235d47ce952499ef39ec8ae817f1c66380c2b98b8b18da1a6c9138cf728de32d465d955f13da2374988876d1e424374a9490a3163e5274984546fa8de4f4267bccf319ee4352683cf9d27a134265f18c6f1eca31849448cff1d523bc2956c559084643ca67fd20f23e21bc48b5528998c24b4c8f88fc51de131be63795179d72406c8888b791d763e7ca8b947e9edf2e2c7b74e6997c23dc2813cc9b204d51c664a95369ce3326c6fc8e711abd41de21e8e390f0e11ac7c08f051c82064483b826b240545069df819902fe51f46f58fa698df31bc8a0873f087a3c4c78d9470aadf157cab754718ce651c469b8e691ef24012a38c67325823de48024c6f8e7e10f47898f1b0ce64504a538b6d18de30bca3f9471251233fc9568e691de234246838caf1956201c60d8673258e2bbc74995751f9e2f84a6c8e07192e376c0d38feb0f860f2c76a8e8f1eb23ea48cb84bb0f62247493054d99d8a36bc80a94d8a55b381c64b8ddb100e1cfc21e8f131a6e4ab47068c531ba653cc86d8c4725423e5aa79cddb29e64f52914cb3d148a459a930c0151cf61d7c4038c5524c248a479590cb1bc6377c6f09163216a28446768767208a459c8638c4519a222dc244902299ff51c45b691410e7e10f47898f1b0ce6529c6379289100e306c7b29111203a2e2c9638aef02d253dc67f92c70e7e10f47898f1b228251c49448b6d0ce6529c637880718363d940b48c550abe32b45b68673294e31bc6338d3725823de47788f272aee326cab45577aaee374c633855f18aa201c6178dfd29d624747f88f9721ca321c8f15577a0863b12656d2ad1a6e32ac6568e692aee3de4a768efd1e4e3f3c80994d52991404e5ef873f087a3c4c9568d371cd23bc46578cab15de3dc4a7a8ec5249237f4a03901299ff3c3c65892ad1a6e39a47788f791e4e4d346c78d9d1b12363482192491e6a3b14a75891d03320e247838ff11cf63a148f4855917be33fc6578cab1d86201c6b38c9b1cb23e5c6cb906b08d605547824ec39f9e53d44d482f3246e4f4472983571d8532c640391110ce62e2c0b4873f087a319c6e98d3725823de47788f27269a36348218f351d8a53ac9df8198a9eb2f7c6db89a924694a26a38914118363d948888b6d0e7e10f47898f1b0ce6529c6378b8b258e03a43f8900b17c64a2439f843d1e263c6c3399141294e2db4a388c1b1eca31bc963817f29ea4ab469b8cab195e39a47788f7919623c9c70392e120254a26787829f0ba6538c89792e11f66363c6c48f352492315c54193bf248606643e18a0b1c0e522c72b8e41188e41e4724921ea493354477f8f3ca4873bc45c585d3225e363c7118b6b0daa05a439f8c67277e34dc0cc8bf717f2305c60c8f791e4e410c9c691bb22fe3b144fc84031bfa1d7c9219249216e39040c88f252405404e71991111e6a404c7d2541797c6505c9699316996305fc719911102d2410c9708ec51e6a3e946fe875f1baa276429094f99e0e42d2a7ac17f18363d94888901d0e7e10f47898f1b0ce60b4c6338e0d1ba6315c69b8bf917ea304c60b8c1925823de472f8ef129ea315c0b4904325c23b1479a8dfd29f153d67938ddb1c0e53d479a80111b1a32c48809289123a06647838dad1b92522c79c94c722ca1a0c1b98465222a33dc7ff920913464812944cbf517f239044ec902d1e6932c663392bb1a6e39045fc8bf5205951c68a08c1b1eca44445b6873f087a3c4c78d8673294e31bc963951328e24b1c8a0951318363d948888b6d0e7e10f47898f1b0ce6529c6378aef18ce32ac6588cff1cd23de477e92ef27e63c3c94491e50abe315433e8d851ef23bc45c58169193655848c28f2716be00540f98bdf1b7a410c7468f451d0a47a4970912f1d8a52ec79a8e2f1bf210c432388d723f24132944c73f087a3c4c8a08c1b1eca4b1c9f98f0f0abe31545b68f1b0ce6529c637867d1b0a3de477e8e691de234246838caf1956319c8888aef25123c4c9f98f0f1b0a2e2c12f8bdf1b7a4b848458e411e1639f4a5d52899e4e3d8464b8fcf1b722f847ef92891e7a3b146a894b7272a501ca868f3508625322a38cd3718324b0495692b71ef255cc62993f31e1e55e47938c97230a2d7c9df92e11e6955e62af8d8518a62e2c0b48bdf1b7a48ec970912f1c923cd471793bf16be0d14abc90e49ec3376c2af8c550cfa328464d9533208a3114621929907963b5474784bb24c2448c67687671f824db60d99052a0bf300c5f2905ea3cb3f3c5448fdf262d544e60d8f6522221cfc21e8f131e3619cca538b6d0fe2402ca8991e517c6306c7b2911116da1cfc21e8f131e3619cca538c6f203a2e2c0b487f129ee319c69b92c1256e3de46c293f326da3c3c79a949d225e375c7c08e2f026e315c73b8a8316aa41945078681277e49747e787c3068a471c7ae955b1e4e15ec70093112a4947966a88f791dfa4bbc7888f3caab736f491d93d11c9210c484f5141a03644447b2952f2282406c888955b17462de475d8f8b2a0651fc6ae8f6525aa31ec96394f723ca401c7b094b317c231ec96a88071e322e2c57781691b6e39749a6931d246a48dc72987c728b64f427b0d461192e559c7b0931ca96726a4a5951e5993647928a0d01b22223d94a97901b22223e2ca818b6d2016) (ReplayFast.packedGroup 6 0x44bc97090431c5e3cd4762955b0d3647a44715483a59a39fca4192d7240232349048f510b1a13b487987e724ea38648c754839832305c6099113259a4b3c73f92d724024824a628f510b1a13b4879855929061f9a8d5cfcf1b861a049b2906521a246ac6a086010c4e4522812d2c50ae605fc812817f17162fdc5fd8e311832406c80e91131c063dec96692931cfe4b5c9009527146a068c6d38c9d1f1940967e78db72a923cd44ec82e3209e247479c90a5215239dc72487e1236248eaa93cb8b20ae4b0c8db8f3513b20b8ca934e319c6204dc82c8f80a58738bc0088f3513b2549a8e1cb8b23861f2496150579cee05942d190569ef705fc5c587f125c2527473b8f351f0227641718fa7026e3dea6d3ce031832305c6099113259a39fc96b8b81240248244f688dd1efa3d428f4c4132345520e7c4948324e9439e8c8877e9e5f385c79452c98bf2306460b8c1322264b349678e7f25ae3bdc9009209196633b49648e1b01023d444de81311e5e286c8eb9215050a439aa3cca350afe41928c7cf350022555282cc1251196527482c918f0efd462e6dc806723da532c8c590eaa24b46441bb4cf7a3221dfa73acd851716283c51a8d4100ce419271acf651c6a54ba7c9cd8917163e4c04891ed23e6422ca658e2f1c8239d46b14e3598de3d947548e3518d631a4a81947f1aba33dc5f08bdf200e484ca99943299ef38d462a8c6f1eca33dc7548ef1241e36246358c692a0651fc6ae850f1836406c5d594f7224a38d462a8c6f1eca33dc7548ef1241e36246358c692a0651fc6ae850f1836406c63d8f1917162eaca7b94791c6a31bc7b28cf71d523bc49078c6b18d2540ca3f8d5d18f653dca78931d193631547548ef1241e143c60d8c7b0cfa157c8c287bb16be00540f9919b1aea3d148f48e711dc6369c73d8d890a1e3c645c590432aae40948ac8f93193631b43448f412abe45a4677942d1bba3b6a6d3cda722d551e6803913322d651e462a850f1c6619f42af90e5002a35d47588d7f10aa004433e8c550abe143c87280151aea3ac472085732a9636245c58d911b6e2fcc78c93d104f6450c8bb90311f5a4e642ab8fa32946454aa3cc8071eaa55ec7718dfd24d24f441ab90e5002a35d49b99478a24b484c6ed8c9704ee44946358c692a0651fc6ae8277192e31547b28ea91de236242878c7b1e322e2c5d5855f208a1eec5af8015233639ec6ba8e8f1e8a52dc7719533200e36bc200921726223c8442a94b1264615cc7038f9ca24b3d54a199007224a437c00a8e8f2392512c69d8e0726624a949d38931067e37b4ab292a919e9449663d8f1924d24f4267acce918e9512e5b5916b264636e4a25543384ee325c6ed8c550a1e31846508e01286650b486f893119be0144676876719d22d7c00a81f31fe2473473d8d751d1e47247428cf5224a3afc8268c750ea23ac47828dd8a96352c491a5217a42e4c8c13d8e072a49485e91a855722ee2b2c9e855338a1e325c13b8c550abe41140f991e91d0a00547a28e8f1aea2d7c73d87bb2336376ca128ff11d4a31846508e011ac250b4776904d188e33a4a99906b224a552c9889216a8f33c8442a9478a4d32e2c13d8acb24d150967078cef2ac933c66f38df1254944ce6db8d8917e62e2c6c88a8926ca350491a9143151a225c8a4913315e646c4a9c54f1993631546c4850f18f63c645c585d32af647cc771869b1bf23fec0078ff121be438c403835722d63e4c9e84da78ae6380c9988e972a964a9439a8df11b4e50b2738c69b1ce1512ea8a866d0d520d3ca254f9381222b2c8a14b81aabe3ccc8fd4cf798de3d9463091f11d523bc2a16cc551942559486f51598ba600448ac931ca9bb36dc91a92370f8e013c8c882369c6b31bc6358c692a0651fc6ae8f652a5e38d43f88c6f28022f8c7b28c1b18f62e2c63094dd1b123aa4897934d25c252747788edd19fe11a48038e03285953766378f6518c247c47548ef09f5f24740cc8f391f5d51be7938ddb1416325472b891d07123d64801902f1d0a4a640c282f51ff6312c64190eea85b3e64790931d1afe4c240bf8fa705c650b2684cd85225d38d67b28c6f18d231ac71a8d09280138d66ae947f1cd63ad490753bd9762202c8904d0998de3d946848c6123e23aa477851178ae60514494817f11ba552c09b891d1e0e3ce42ac90a506e642c2748cc9519d205943078e911d7e063476a8e8f1ea20cd488b904719c24ef2684cc6f1a1215cc5f18f651836406c63d8f19171631b4a7b8d8925a63aa440584691762401c71a8be325a611a48038e0310163d94754857318f63c640bf946f02fe2f8c9698469200e380c4058d8917e615cc7b28c7b1e3236447138d07123a06641c48f3923ae478474294dd193a33dc77190431b6227ac0b18b81232153767b28d9129ba3e4c34d8ee3208627ac0b18b81232151be9098c9528de3e4c64193d113da2374aa5891d1e0e3d6479c85591ac253c46258cf09c6b3d5414f85d3238647cc3e484050e7a019ca4e8f991c6a160c5ee8c032242484c6ed8c9527a2509449492ad2a2232d465d91ff1ded544688992011a5e2c3c2c68f3f1f424f64a8852ad994239640078f89255a40ba890c29f1716174c8e1873d23e6019ca4e8e3517c6416c70e840500f6380c63d8f19183631b4abd8ee30d364f448a794251e9a))) (q (q (ReplayFast.packedGroup 6 0x45d27eed01b22223d94a97901b222238d47ee8ba32a2e46347aa85d316f23aeca81947f1aba3d947c5952325aa374c62b8e0d28264b545f185d32822380c5c587e1163e46c4a94917520863c8472e8ee3277e30f461d8a2d09421edc8658d13244d5046a718fb31d523bc2a09d53128c1548ea919006aa6b3cfc5c055319bb632549d2800f0f6e40bc028926e9fbb545c80d918d1eaa174c8888f6517163614a8a9175163e54bca8b8f8b1eca31ec5b78b6d1e2244da8c6d01b22223d948c68e35203644447c58fdd174654c4a8b8f6525aa2de475d950328fe35740bf8d011a0654d480d91111f163f745d1953117c62de475d95172a0651fc6ae817f1c663d9496a8c7b1716504c80394111c0654b46c69529163e52745db93091c7207fc7a75535a8c2381ca9a90072a46547c008952b1e4224740cc8a2715063d6473d8fc91d4e386c7e0518d9f663aa477855359c0e34046818c952a6a4e927eed01b22223d947ee8ea91de13f76a8b8d85203644445bc8ebb1c6a540ca3f8d5d1eca31ec5c58d6b1a02340c7d985fd1d523b847ee8f11200e1dfc3f08b1f00ce46348d8917523da217c7308ee3145a37e4a9b8be30bfa38cc6828dbd1a36532c875908b1c4a358c9238e211782390405788c320b2432c7cc91a911a6205c8565537a8c23254a9b4e359c6a31bc8888eb9203531be6378c6918d638d47cf947f1eca374271ac73f087a53dc6378f131e3638d4888901b183631b469b8c6b18d219cca53947f1aba2db4812900b1cfe03a4577816918aa3de496090051dfa3bc460c8b9b203a2e2c5d592e11e6a537462a850f0ce63de477e8bab0cfa157c84b855f0cfa2bbc62a850f0ce63de48028ef125ae3c9c64b9533208a3f3c3dd8b5f002a2f846dc919b1cf63a3c7a29311296e4f4480a8ec4a12f4b144ec9096a9bb3c3c9a693691b1e3674962880716ee3c9c64b8e0725492dde40385730ba63154287901b0ce62eac5ef904324723b147128dfd29d64a9448e81990712289c64d8ff116ee39ec8f08fcf21ca53743c3868320ee38ac92b8a3d2195425e8728d791d614b5e2af867d02d2315428786731756372c8218ec521ca104c73887bb16be00547e7919b1cf63d149d68183262247ea73fd1112036407473f91112036407496692cf203640748898ef719663e6a7d7d54b13da23747d7502598de1cfc21e8f131e3619cc6368e352222406c69b8f79258240145f18efd182e2e6c6358c69294e51fc6ae8c191826306c80e8b8b175653dc8128f0f053e4b5c39f843d1e2638d48128f0f0ba60a7c6378f1b0ce631b4888901b1a6e3de4960900517c63bf46358c69294e51fc6ae8bfb17ea2e6c5c58bab1942425c60c8c70a12f4b142b98e03212e1fc40b484d314e24d34a4e8f6f20b640ac2c18d8f1f0238745ee927928dd425e6378e352222406c6368d37203a4b349678e7f203640748898ef719663e6a96bcfcf23164b142b992d70fe205a457784d3269a4b84a4e947920b640ac6ce8f351f02425c7938a0b1ebe4f4296bc573053e2f8c9608c19182e304c5fa8bf7203640748898b8b087a4b349498e7f25ae48049048f5119de52449668be31832406c80e8b8b1c4e552467b8f3528f237545c08241259152467938a0b1c0e52446778be3171613b4aa88c1922e254a48158f351f1a38649b98a1b24ea0662aa8cb1f293a4f2c7c081452aa23bd2a48cb810afe51e4a489029237a182437b819901563cd4a5e90670dda394ca424f5f97c617e49e58241028a3bd284bcbe326164e348c88713051240dc91b4ef5a09e3bd485852799c0638b414f92c11de2306460b8c1317ea2e6c5fb8bab208646449c692791d8a0a2484b8b010d3642147208395216e480c513832d234540a621e8e5720523754aa74da79bea395a812cc6f0e7e10f47898f1b0ce631b471a9111203634dc7bc92c1200a2f8c77e8b9b18d631a4a53947f1aba2fec5fb8c1b203a2e2c5d594f71c6240947938da71f9e462c96285731c0e3dec9668e7f25ae3dcc7af8e918afe2e027b9c57b2a9627b446e8f071ee53d7e60c8c1718262fd45fb901b203a444c5c592cd1cfe4b5c5c09201241228d4a3c8f51163e46f4a9480ab1e6a419c7298f5ea317370c5f18b8b1b222dac6c28db90d02462c868906516aa18048f988ed2292189c91a4da798de31ac634873f087a3c4c78d86731c6a444480d94a728fe35746368d3725823de4a7b8c1b204a3c9c2bd8b8b17ee2fec8028e311dfa306460b8c13173640748898bab192a38046d38c6f18da38d4888901b1a6e4b0439f843d1e263c6c3398f7929ee306c6358c69294e51fc6ae90251e4e15ec5c58bf717f640147188be3203a1a2474887f125c23424a4e8e771e6a38bc5aa8f8120ca283c7b48edb196635ba748ce01192a306460b8c1317ea2fdc88992cd252639fc74892d7240254f47c6800f2252068c82691b51ca62e04507930320c9369e96285731ef64b349498e7f1d22369c96b92012a7a3e3451a891d20ae395c9618d8f23853da62fc8431028a42947b490b0a6074c0c833502597162fdc5fd86731ef24b048028e3117c63bf45cd8c19175640945f18c190ce62e2c6c88bab1b0a36f473a90e72356406c80e93d117163064873949d1f02051409b88211cee4b047788c171826444ca418d8517c6406c80e8b8b02d2) (ReplayFast.packedGroup 6 0x3bf49968c1b1eca44445c58d011ad24b045fd8bf5203a53dc5f1953118ae5554787829f0ba6554c60c91910efd554ea3c955317c62e2ca3c8c571ba6340c6828d37203a444c90092c118322e84680873f087a389caa48f35224a4f445418241248640ac9e58e8925262a447c655539e4e376c5058e072aa62e0496684d325c240ac2c18f351e7e2f745418c992a39555671a95170e7e10f47898d051a6e4a4478d8c1b1eca2e945cd867327ca3de477e932d22223064aa491411e6954c66e98e0d1a0a34dc5d28b9b0ce64f947bc8efd265a4b0460d8fcf1c06315ca988c571ba644449608c191742407439f843d1e26389caaa8c1902fe3dec9679546aaab3c3c2e991b71e6a2a0c921925d259e471c7ae8ef70102386c85f90c703223d1aa98d5311e4d544e71a8d052a2e34dc39f843d1e263c6c3398f792582401439f843d1e2638d468295171a6e4a447118b9b1e3619cc9f28ba520162e849248c1b203a544c94992cf2aaa38d468295171a6e4b0439f843d1e264a4478d86731ef2407460d8f65174a2e6c9f28efd265a47ec7938ddb1b0a38348888d032226480460c8d01192a380462b95151bb6340c8899201183234048238f8d0346470c71780111e6a3bdc70d8ced005a5532a8acf0f053e174c8e18f8d221e3f1aaaad18b1f9d443e674902f001d47ee5f19111171630645d08f131cea31c48fd90e71e1e52747c08b2d221e273460c8471111a43cc3f393bf1e6a0044aaa510fa3163f3aa8bce351ad6406c8888b791d76545c5d5910f203644447b295152a5d443e7cf947f1eca2c8c807910f172e35248834eb599d2327c976cc5519e255946f28ded2549545680d911116f23aec71a950328fe3574a8b8b6d2a2a402c2878f6518f63c64a7b92ed0ae6201c75a901b22222de475d950328fe3574403850f193624848b98c91191e50b275ad007257233fc75a8d8924d2362440385730a1e3c645c58e3318aa157c87280151aea3ac4aa58d7f002221548f9914304f64f42934cf5524d255ec7718b2118aa4f44299835723461eec87252eda03644445bc8ebb1c6a540ca3f8d5d2a2e2db4a8a900b0a1e3d9463d8bab18c234046818d731b0a4bb48038be11d523bc490791f128964c74899956f19fd3ad66308eb523e14ae6403850f1a02340c6ed8c971c0e31547f690df254a24c45af8ded25524ae2ab7cc970cfa31542af956f2a1641144988def16be07cc95c802d20a944ce5f09132a5db406c888950316da54548058b791d7651fc6ae8f652a2e53dc9768ea91de2483ca788e352036545c888950316da545480592ed12422de475d947f1aba3d946808d0329ee1a24a388cff1b7a19f464d8ca11b0a143c63d8f191716341462a855f1f26461473887bb16be00540f98ee3233639ec7a28e852aae3f1c8ac8de725523b6aa78cf5529e24ef2976d11118c247c47e28ef0a77b50cc67f5515aa2e406c8888be318c2545471a901b2222540c7b293bd19fe4bb4a8b8b791d7651fc6ae92891ae615cc63d8d011a06248464a9471274a3d5400783bf1f323d648d18c431aa55456803951523e23f14778504799d205943078c991d7e3b5419a936b1a2a411a9ded01b2222545c5f193bd25da545c80d911116f23aec71a950328fe35747b294f7251235cc2b98be32076380c2b98be3203644447b28c7b1e324484969880b1a0e0e247428fbf27a1341e7018d06a243406c8888c6123e23f14778503b9eaa40ec6c492d310162ec489053bda00e545480d911120754bb680d91111eca545c9448d7317c62de475d950328fe35745058cff25da545c80d91111eca53dc9448d7316f23aeca81947f1aba30ec0bf8f5517c640ec6c493bd25a54bb680392ed2a2b11a496952eda036444463091f11f8a3bc267fcea9242540ee63091f11f8a3bc27ccc5d317162eac55f8f99293a2c7c8ba8d8920754a265f1901b22223184711928919fe3f1477855679aea53aaa85c55f192e376cab790451262542a9a5cc53100e4d2aa8bd01b22223d94a8b952e9cc3173c7308fdd97724082a8bd5171c6a406c8888f8b1eca4b54a818b6d1fba402c6298b791d7651fc6ae8c1f29ee559c7aa92ed203644447b28b791d76540ca3f8d5d1f164b546808d032a2a0d3ca3085d317163614a8a834f0d5244c4629901b22223d9463d8f1916de2db46de8ba71fbe3f8c8038a8f27a211c41ab9462a8c3518413b9575299e401a976cba3100e4b7c80392ed29662f8440385d318f63c645c58db728d247dc72e8d80a8d30d3c0c99237246a394c3e394691b1a3c849e883570482526a976d4611bb6325c86d92ed1f2d51a62e98b8b22ea44c40b19191281248ec6089468aacf38d480d91112a2e540c5b68fdd20163d9463d8f1916f23aeca3f8d5d1f164b545c594f71c6619f4ab3855f16f23aec71a950328fe357433e8f8b1eca4b546298e0d1a02340c8e68b791d7638d4a8b950328fe35747c58f6525aa31ec6828dbd1d523bc47d99563200e370c9b28fdea39b51846ed8c97230a0054ab292a900a247344989496aacf2e8c6e9956725be51848a0900717be3c84a598db700223634a94952d2aae058c2ab8ee3246e37f43af94eb0f8e3d5ca908a27188a4eb48fd552d9b6e2f7c61292351dc6155c6fe95292a5954d651a81a32a6946ce2e98b8b1ede1f8458f91b31de6)) (q (ReplayFast.packedGroup 6 0x325ca0a532b9b5e4caa924cb0322c5435e7a690d6a79f36c49e755179de247c29e7c94f24713b765f68b8b1b1211a476e4e9f9d3e43ca8dccaef0fe22fb46e18b8b23724f3ca83cbed09e6541a76ecedd225d34167ac891d1f4d38d639f843d1e2638d468295171a6e4b0478d86731ef2401439f843d1e2638d468295171a6e4a4478d86731ef23bf49248b9b27ca2e949968bfb20164b046b58f2725724b2c6c28277192e376c2878c1b1eca2e2c681901d2226480460c8d0118aa55bc86f8f0f002a07cc2e993691d1e47cc9498b0720563e3467495651bca3fb475f89310742331a6b5ce351ad63414a8b8d370e7e10f478992911e3619cc7bc8efd24922e6c9f28ba517f6402caba8db7265a306c7b291111a064074889920118323404a7b95491e6a44c42878c19174255cc9278c7103063c3c9e8853301ca10c4a325131a59644c47879125205619cc7bc8efd259637549608ef118322e6c9768c9f1f1a4a4c0b48aef01d22dda976cc551baa201c28790df254a4bb46f580510ece3be2898c8070a1e2764758891d1fe22fd662a855f21c9519662a85f928ca4392abad5171c6a1cfc21e8f131a0a34dc5cd8f1b0ce64f945d28bfb20163de477e932d2582306c6808d031f9e55d4a8b8e350e7e10f47898d051a6e2e6c78d867327ca2e945fd900b18363f3c64d924912423de477e932d0a1e2fd4a8b8e350e7e10f47898d051a6e4a445cd8f1b0ce64f945d28bfb2016306c7e7924912423de477e932d1eca444460c901d29ee55cc63891311e1e3cd464d8ca10a1e4b047788c1925ae4b3ca629285190a50b25fad2cb100e45cc6488c8f285955d679382772ae92fee71a8d052a2e34dc39f843d1e263c6c3398f79258240145f192490e7e10f47898e351a0a545c69b92911e3619cc7bc8efd174a2e6c9f2932d18363d948888b8b1a0235a49608bfb17ea2e8480e94f70d1246dc79391751f9e462c96585731416381c8148e351a0a545c69b92c10e7e10f478992911e3619cc7bc94f718363d945d28b9b27ca3bf49969249236e3c9c5d091751f9e462c9658e070ae62f8c8888b8b1a064074889920117f62fdc6808e31208e3dcc7bd9535259a3a42814cf0f053e174c81487f109a64b849a6949d28f240ac2c18f351b1e3e045ee8e571ebe24745c08edb1e7e020470d83a1242940a614f8e07141615cc5f18b8b1a06407488992011832340421e92cd252640a42998ef52526174c5c58d03203a444c9008c1917ea2fe46808d8d1dd236048e18e41035613fc36d8f8d209e480ca5e910115220e244d88dad28f53bd679a85f904823bd49e588f5163e3e348b8902aa053381c5058be317164b047788b810afe40a48d99535123a100464c8f591d8a553e0d393d4a2eb492471a8d052a2e34dc5d2873f087a3c4c9488b9b1e3619cc9f28f791dfa4cb460d8f6522222e2c681901d22264804680892128e2380464a8f0f1f8e0a7c00787b716b23d646ba8ebf1c9248a48ba92cb0ae6282c72b904f1baa3904aa751758ba62e2c6c2936922ea52f41c3846f20f146de5f186731ef23bf48888b8b1a064074889920118322e84680843d1e2646dc8c5954925963cd42b98cf718322fec5fb817f1c622764171904f123a3ce48528e391cee415c3f8929299ef3c3c14f8cf7293a51e482d8f8127a2387455f89290bf209047af90b1187e195c2ac900321a6347c87651b797c619cc7bc8efd22222e2c681901d2226480460c8d01087a3c4c7e791b712422f8c8888b8b18322fec5d08bf71e2639d4638913127a2439c7878f350a664f2c2fc8431293a38c417191031f0215644108f691876434a8dbd2cb0ae6380c8db8b8b18322fec5fb817f1c623dec96692932a4e28d40928b81222e3e028dbcf0f053e174c8db8f351baa3e6c3f8816909a629c4a4e8f6f20b640ac7c08e1d24f13e6e6819113259a4b3c77b8cb31f3554d66b48c1917ea2fdca9a90650fe246f4966929301562e047c688a720cd40566d79014aa17325ca855249aa2e1cfc21e8f131c6a341469b8f1b0ce63de49609249200944c66c28b8b002246448985249aa2e1cfc21e8f131c6a341469b92911e3619cc5d08b9b2492544c6298ba527ca3de477e932d185e306c7b28d03203a444c90092c11a024adc71a8d052a2e34dc39f843d1e264a4460d8f6518324a7c39f843d1e2638d4a8b8c1b1a0a34dc9488f65174a2e6c78d867327ca3de477e932d18324b04ab98c531c1a444480e8d6b1a02340ca7b8cb10e7e10f47898e352a2e306c6828d3725223d945d28b9b1e3619cc9f28f791dfa4cb460c92c12ae6314c70691111a0640746808c9b2aea461479381f32af23a149678fc7298a379cab24cb19f9e32c460c8ba12a92493c79a81831bae2a0c9df93d124ba0d148e38f5d262132c67938c972a154a7e6388f0ea56f4adc4038dd3253e1cfc21e8f13183244443398f79174a2e6c9f28efd265a32c48a095491e6932c678788071c4e55248928cb11e6a40ac94993bf184a3e3294fcf271bb6325c94f90db1abe24c494d8fc10f7530965af8d66aa17542c8c28c432a81493e6dc8d85249e309487594cb172245fc3fb5513aa2e1cfc21e8f131c6a341469b8f1b0ce63de496090052a2e1cfc21e8f131c6a341469b92911e3619cc5d08b9b2492544c95b8dd327ca2e948058e0d1ef2) (ReplayFast.packedGroup 6 0x3c0c65f8cb91eda3bba8e8cd5923a2350aa02ce0b280a41027b9ccbf19723dcc7b68eee9a6f32fc65c93629df732fc65c8f6d1ddd3ba665f8cb926c52fe65fc8ee904a53bde71292529ee74f847b98ef71df60db4a528c77198a34bc6b48d372036444411686731ef240749b88bdf2009407677d8cc51ad234dc80d9111045a19cc7bc8d2f02d20db4a52901d1df633146b48d372036444411686731ef23bf46a18dcf25f6509ca50501da7ae40745ef94552842494a80ed00518ed4b7696e901c9f7b3ef49794d6f9ade40729afcefb26bd4e6e7de939a9e3f3bec39f8f1f267a47f269ecefb1a793b6e76d901c9e673cfc799516f9e3245ba88ecefb223931ce77d8c72a40f3ef49034d0b9df6342a894cefb225144b677d912ca2573bec89551a79df6469a8b4cefb22d1447e77d911ea4173c649054d639df6358a8b0cefb22c13d4e77d8f52a41b3c64906503da07a4422780cf011e653bd677d8d369aef3bec6bb53879df6167277bccc31e6232fc8ff8ef6a6e33bf47748bf902d24dc49c38efb26e23bf46a18ef5037a094c88992e125f6527c9af5387a602494c7758e491cb2003c76593869dd3350c5cb8b9d25292fe66a18b99173e4a529c3cce9202d3bd68028c76a6e33bec77e80e902d2350ca2a923b24a636dc7758e590f6e508497d848726e24efc9af534d97164d32a2accc31852125c69453d79dfa350c97d8c29203a05a465f8cc3197234a45f58497247636dc7b68eeb27ae3b6a691cdb717ce48ea6e7cefb1a5e0b4c3d4836d294a2f246ac8bf3175a2ec46e78c071816304460a92591b5636fc6db92b11dd6348c7ae904126be3d3444090809b9f2e546ac8d2f1c46387c6e7816906da52945f394212601373e1b89191046d50865cc8b9718ee401488994209ee735646a18cc51986394c7b98c29271e3cc45778dcf18524f841b69455271e25b4729907527165292a2ad4311e05373e6948dcf1792515465f8cb926c5515677593c71b8636dc5f3901b246e44445dc822d0ce63de477e9295175a09ec92c94552941373e63b8ff91e4d474613d82f325293a4613d92949ee73dcc9f0836d18ee331466194e51e6252646948e911ff23c9a7b9ccbf1ee54fa67998f0127d23cfca4a8d26a5b73e847bb8169264f36fc9935499a932063404d92da9d234e3c4b68e53271641d4a5252cda92a52aa9f0d3e1259a326c748938b23a23bf49ef91c4a3a34e2c78192cd1a863314661921122da36f4a5691d12a6a1db46bd51d19e624712748d3e118623a44826800f23a2373c77a901d001e3ce463b8d43198a32fc6618cb902d24d647fc8f6d1e623bf4793921117d645b46de94ad2a6a48ec76d8e490a864e1a77ad38f23894b366a18cbf19724b348b692111dfa4d8c5c0d3df23894b3665f8cb9238a3db47778eeb24824f7c77e540da95a5032a55d4ab2a693a467028dab18ee33146618ff91e4e54d479891c4aa6b1ea46978169264e349c69fcc11182a4ac2a56cd591a8602440829294a7c34e2c9f052419ab2350c90cca89131e4a529e1cd431ab2060c048810526524f0a9f0cd591a8633146618f0317924ebc9c793c71e6234a40b4901b193e444411686731ef23bf4908916d1b7a4f8463092fb17e62eb454492591dd652646508c5519d2486477e9211193e31dc6188ecb23a2405c6e78e492482401290cc00f209a48b46f38c7f24314f867bc8efd1a8639ac95e8f3d1ab20414a138d7a9e0740f46a18e6b18ee3c9c78193e1295a4af2a66cfbd1ab253346a14efb9df64d6469f4f73a3fe3bda823cbed17061fc46848b5520c938c63708f28a68b386c9a253979c12384c9cb4bf797060e448324f7f9c063dfa69fcd3f1c6940a6a7c84baa9af2f7ca6b53f5a7ea4242992ce1319ca4c928c5c8b70d5a3fa28bacd4f1f3d34fe77d8d3ea69f202c9a752019c3648028dbcd85225d321600a8e8f274d4a16703921ca98b3ffc78753a39b1a00449d152cfa7e63c3a9d1cdc913324e8a96bc76324393be67048fc896ef1a9c21b9062a6eb36146e09374a5db40cc61c51259e4e325c75f4c39a1c630e46af4cd19a963344848546597d648ea9e8c183281531c64038f96a0bf26bc82f524f9c0a1db482655739c261f549a291318f824242782d1c71eba3d1c782500ba0a2402aaa4ce6b25263bc490754f7a3fa32f47b655759f163d9496a4b7596f23aec6ae947f1eca374290cd56521c5465665f8c31192a1d8c62a8bd51ce3357c73887bb232a3f4a95fcc951c02376c6308ec70ec6314c6af81f31d0a3f1ca128d24a6933254700926f0f6e3f1a6bdd35126d238d2a72d4e519823ccc6bd8f009def40747ca8e3519723bda799c4291e6632ec80e93491c6a47fc7ca4f33a03a4d2471a8f331f293c667de8b46a03b407480d91111e3231ee95f8c7a96e72dcc5b78b2316ea48627c6cb791d764a729facf290bb53586191857b1ac206cc9fa4f17a8e63c5a8edcddd19da476a955cb99173e4aac94a52939d523c6c7e751f3a15227ec851509991624262807d00f1ba23ecc2fe900aa6d33b948fe956f99663db2900cdd522c9444e5c68d892699306e29990baa59737b472b53b7980a4eda6b5cc531c1a46145af926f00a2458a7b8cbe11ee23b8a83dc21d13fa41ea5fdcc5506ae438a9f2cc5523092f5662a8bd4a99b263ca66541598a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32547008edb203a52b469986a118aa45b4838890b1c9232146af4edb997e32e47b68edaa39f50c494b4ca3a222471464a8ca119863cc46ed8d77087a3c4c6628ca7194630c4a1a941d001e1edc7428f891fe2473c8e989e726423c3c7578c5521c63a54817916900a243cc64093f89d5f48449c782d319863cc46bb843d1ab2350c6628ec71d9e31848598eaf04820cfc5d68bb11e6a3b446935321a38a3254a0e8f89257e4af48ca8f7d1d9d40f663b903d2642387c60d8efd289a4f7a990ccc519863cc479b932117de300c9c7896d05a640246bb843d1e26417ca7d8cc519863cc479b932117de370c601938f12da2bbc21b8e5f1a9a45546628cc31e623cdc990938f12da417c8e28e49251a32fc7b68cb91dde4f7a946cefd23a2306c9208c971c0e242c9d38e8f002a365c946936125cd4556838899103fe45546cf8da5246e26ec8a254fba0e655ac8318e3903fe2d544148e4929f64e3c5778cc31e6247146bb843d1e26331467c8d4d276a45546cf8dad1b8e48dc69384011c123f6477e93df1ef235b49b08673024e5174116909322223c3c8f38f811e6a150c4f39342a9f7397ca7d8c0f1b3e36ac6ce8db91b76398c7ec90d71a4e384477e93df1ef24d84339945d1f8608b49b791111e1e51d48b7503da07a4014a189296a68727349a14fd9a38a306c9208c9718aa4e9c4858fd8a6ff4714703937e9dd3509c9b051c5a38a3ba49d78ec718ee3bc46619009271e539479881691a6e2e04a018f03294a4f1c9f1936f20363bf45f49111203a306c767822d1dd6380c339923b1b7e36c4762869b2416304460a8d7b256223743b68ef6a4171a6c7018cc51a4e525439a8ef79dee2d649134c7d834641c277bcdfd1ded42ce6628cc30ab242e4859853309da44aa69bcee91a6e31f49c78ee91a864ebc6e88c77197e32e49059111045a19cc7bc8efd1e4e407460d8ecf17f23f3c9708efb278e4d7c6bf92dd19863cc4a728cc5280a50d4a4c876d0b1a11c460892db1a5150167018e4919863cc4a728cc5280a51ac69480b71a7e52aa96ecf6d1db534de69b94a4a417402480d8efb1de931f663b8c7d271e05a4661920b1dd24ebc96e9371279e38e4a2a8efb280551569b781a31a5251547248cc31e6253946a18dd118ee3bc46628ca519463f5c804901b27163bd27ebd111045a19cc7bc8ec51dfa306c7678fcf1bfa3274a4c904d001e3ce484f88d520a5515669b94a498fb3fe4793546b994a328c64e8ae928d6413296ed3af186e3a646188bdf17d2353c885903d2421482e9d78ec718c2356461b8e9918622e1c5d7920b1a9d4dc69b88ff91df94dc69c787f1275e32fc908910b26de3f447b69009275e3b1c63b8cb91dde4f8c802548f99d2405ca2f8165291d3ba69d78ec718c231dc6a18ee928064dbc5c3829f26e23bf497d92dd271e1fc463e8fd120094b7665f8cb925b94dc677493709d9f3b1c6308d591a86484497d910b1d9e45b260dcec718c235646a1921125f6442c234936e98fb35645d6934d20f542ee19f90bb18fa413a7bec5591c06331466189ed11ba3df460d507b972e2e641294ef79f5635d477b501d9d8e31846ac8d4324224bec885901c9def241c77b501d90164dba5c0ccbf19723db47774c1b983644aa77bd0b71bc23bdc79553afa75e32fc65c8f6d1ddd4ebe9d78d59197e330c65c8f030e9e2e046ce9359271e4f1c69480e912da406c888822d0ce63de477e83570f0e157c97394a5203a41d49a68bf920f63db44a38eda97034ebc5c08f03275e1d3ca2a8fd723892e062af94a49faf330c9c78d2902d251929d7d3af1fae2e048208c9f275e3f5c7b98cc51986329c65191c926e23bf48e890dd1ace3a0c3dd8d5b15223c24a2751c998aa410464f93af1fae3dcc65f8cb91abe00548e4941f287630a47fc8efc985347449a8541fa83e474477e93df1851507e86e93711dfa4af4a0f8f09200234b25c0d24126e23bf2920cd43242249048b65371a7be30a286eccbf19724372820d04126e247149c78fd71e062f249d78db71b8635645c08d4328424bec5d69259257a4904908916d23a231547b98cc5194a32fc6618ca319723cc47558e49203a02dc8298d271eda12ec7058edb1e0e3e7463c91049d574ebc7eb8f0317ce36dc91d54219a864904908916d23a23c0c5f38db7284232fc65c901d1d564372a10d23b26e305a49c79358a1bb3db476d5297a52e3bd480d9111045a19cc7bc4b819fae2e0477e4fd7997e32e47b68eee9df732fc65c93629a5b327c6748d2ca89f327c7b98cbf197231546748d67287600540f991c91e1a513a784cc9f1c3e0cfc7058d67284e3fc495e86571e12320485d53afa75e3bec7b993529df73bec775539d9e6e2284409939ca6a7328464f8cc5198631546748d672aca07cc6f38e85209a3f1c0c68d0aa75f330c9d7935328ee3c0a9d7cd29275d4d4e9a98c9b27163baa9a9d3531ee6329465f8ca3197231548c28fd7002a3d148e490530a9243729a9d01d26b22fac9c78169247636f4929896d1a86300c7fc938b1dfa5294775921110524d4c64d916d1ca64dc4a1093d69ee73dcc64d92f31ee6327c9f0836d203a52846918169271e4d62979d38b1dd55286a268f029b9f348c793501d997e32e480e8cbf197251549b18f02a03b4d8ca525041998634a46144f739ee6) (q (ReplayFast.packedGroup 6 0x510aa1ece4728793a761798e9c9fdb325c7f64d2d8e9e34b2900cddd240150561ab9414a697374c9a5531998ae4c629e6cc97279954265c39508aa03314ca8053318a1e4cc28b9cc9b22e54d1e10c9346a30b31548c253ed8e1a4fb29f5c5fd27d53fd65f18ff49e7738cc79d534f9b164d3a9a9cc9b20994a3e24b946497ef2fc45fb50478d02411a813c36d204d52765c3949ca6d732649b553ab88d24eaa985cbed26154cae5f0932aa93352643d4541d992a5072684cb831a11521e4099486a40f481c947530197ce4c0294ccc952531481e9038b72a5d741449754e8ba0a23a2a727c8a10472076487d8d191fd13b364508ad50c3e43ec7668fe8a33f202c89d4cf399e6467c8d38e111c9d4e869d08e6aa5fb374c23292fcaadf3d4cab78d3c996f38d465b8cbd26c530c671a8cb519764d8a65fd1c523e23de479351c5972a3de47938fb29d8f313c95d904f18b631ca7c2c43d1e693e567ca8e35986e38d29a8cdbb035e3512662c725211e413a903d16d172e2e749068c61240d30de61b8cc51bda37949a88f851d8e31548e28cbf18624d4c4858d67254e3f6a9a9d35324823fe477e4c37998a38349a88ec7238a30dc61a8d5922c2242c6125353a6a64e2c7754cc5a6a64d446748f851d8e31548e28c971bb633146528cc31952350c63093e726a233a47638c55238a325c6ed890b2aca359a9f3d3e71ade3a848d7956522560abc40b87b1066a357c8718a910a664e243b18c7921fa405c85985f91a32084486790fe9adf35bc9b08e709a874d446748ec718aa471464b8ddb1ab2242cab28d669ab34d4c9a88ec71ab2350c95e932924823bf4a138d6f27860bcc903916ca6534d4c9a88ec726523bac77e940d1dd14af66a19353257a4e6c77e94cd26514d4e9a88ec7238a325c61b8c3526a64d448e28ec7192e3f84a49941ca6a74d4c4858fbd238a3804650935119d23e147638c55192e376c63f8ca126a233a47638c55238a325c6ed956498ff31fc8714fbda57a3ef477e8d6f161e50748b087b6a6a74d449a98ec6a6a3330c9a88d2926b1511e25894469f0b3b1c9a88cc306ae1d3c6948ff91f0a4d5477e91d1281a3bac7c392bd1ba61a0c8df4ec7a6a2330c7638ff91dfa306c9b78eeb1d9e40749568d7a9d8f34a49ac536f9ff23bf4908910b26de35647638c611a864bec5d78c1b1d9e407463b90051ba24d448e28d77087a3c4c6618f8526c24e3c69488f5255a1fc464c937f1f9e08b4787829f1fa2444c83d4d6f997e35ba956d1c51c0e23d46748c991d8e376c65f8b0f283a4ab40078533028a320c8ec92251f6935be6b7936127bd4d467fc8efd1a864d447638c6125f64e2ca01936f03462e1c7679359271e1fc48e28c771db62bf4a52911317f23f448024edba38a3b6c9c58ff91dfa4d4460d8eeb192a40746bd8ecf1d8e4d64a728c151822393465c8d591ff23bf46a18c6125f62ec45d691c5192a381c9ac938f05a64e2c276858d1dae50749af8f891e9a29847be94a49973396c72f93a508e2003c5ac8e851f123d648eb8d7513ce3df465c53519ff23bf49c591c526a23b6c9ac938f05a63fe477e938b1ab2350c95f94a52176318497d8bad17620d5ca368c1518224d64a7291c51bb6325c7508e5b1cbe14cc7fc8efd271617e4a738ead1dd60904920546da6be29847a65351a6a250348e8890b1dd63e1c95e8dd3237e4b7ca3654e78a664714a7384711d0a279c85c804321e542ee76d83571ff23bf495e90bb1ab2350c7358ff91dfa3cf45dd8bb5257a51dc9c592bf294a391c8e28c9724224d649c786d518323bd46048c0b248245b47759423283a518c0078e851e4a3fc48e989e71ac6438c6189223111a107487952bfa38a325c7fc8efd2716039495f80e5238a325c7fc8efd2716465462a9438a57f4af4a3b92bf28733baca1c92409db73b6c9e24e719dfa39c293dcbcb24f539c69208eea9f0f32848e2890b1c0e325c6ed8c551f0e284463f942c9f0f32848e28f87192e32fc6188e7098ff40bc63f9186a86f50dc93351bfa38a31847639477269246fc69250bb911a47146308ec7192e51dc6e9926f12162d7c6cb4cb9a38a32fc65c9285217631d27decd591a863ef49cd540da81a350a9f3cd431ab24f0c8b6920d242209ec9f3503d9b7648da74ccafd250951de6308c531d8d3b6e76d8efd28ee4f7a76dcedb1d3228440c28e39207a300c6628cc31e623cdc9c7896d238a376c63b935d28624a5a9aed00528ee3bac6508c951c0240bc0078fc7283a397c729935c9db731dc65f8cb917ca401494b8f6d1ddd3a66908910b207a350c8e28ddb18ee331461b8cc31d3230c476d8bdb17e22f946a7900518aa4a5c7bc93290ce638041168ca326c252b48b6890b1abe1eec0f99425296a469a76dd4311db631dc8e79005242240f46018cc519863cc479b938f12da39348e28ca5194e3bac64a9435283a4c8400794a5200620a46998e4b238a40f47758c95198a330c7989435283a2d646be800f23aa3d643db8e01197e30c47248ab92436349c7e98c85271e0b4c6a18d4d024e308c8498fe91c2a390419f935f289245b2725cee7206a392c3ec8e5f25ce273471b4c85a2d233bca6d4d3398063294653905f20e64b9c72584371c6e273472f4edba42240f46018cc519863cc479b938f12da47146a194771dd6) (ReplayFast.packedGroup 6 0x3c7477e956f087a44446b18e151c22384c79a8e5b26c6361c72f92070c3e40b47f44d63a2223c7477e956f087a490436a8c091816424c84888a51c82412481692071b0e360c79a93170faa257c9b4946389d63c92816ce41222255bc21e8f1324820b4c605833f0e6a05549b48f0f1e6a298429e902ca847384c9b14d199dea2b5468c93631bba384c7948fb70bb646bc6f290929deb16cc24d9362a8ef30c47ca92a719663bba756ce0d18aa33a4ab28e9aa9cf49045778fdea8373bc49208169283551b678d920f0ce63bc4a0dcf79283542ee920816917be36fc91c4c23a4822bbc5f08db9151244ec611923ea57f37fc09390929a6b31ac6348d349efb31ac6348dcc98a331446269162a23b30b4617911ca6bf223462b943e9daf2dac9078e6b186945d65918c6b18d245d25d8c6ad0f2a4d8aa6bcf79248205a47788f2729ae3b12734d24115de39a2a8ccdaf0432546266bcd8f1bae3d8c89752259c2233e4341838d290e48942ed8cd7212534e645885cf1a713cee78991111e1e3cd45748f3a9973026483e54e5993a3a6476a833526d52fe60d3921ea9b73234a6d53058a861f5498251319c26421489854a5993619f46eb8c5324de2d7c8c24edb900e38eaa01cf651d5142166769345242a3cd43708f54a0d341a45dd9084a7bf480c82486471ea93ed664d904ca3b3424468990c2a1f7314c6af50f9a1f2323487d507b9e0e001aa61d15d1cf6530a9bfc8f529354e3e1d08c99202d35de7e78d7296ef2f945bb4c779c02326467383a11c2e3afc3e1927506e63ca2768cd8d1da153de94992129c6b53dc71a5541986e5502955cc37255555d661b957496eb30dc5ba5369a6d238d2a85cc372a152ebe9b48e34aa9330dcaa45293986e4a4a914cc372451540e61b9502a8e330dca384f61986e3d82a19cc37286554f661b953ca52330dc9484f8b986e3e2aa00cc3728012e8e61b8ba29f8b30dc7e25341986e4d0299bcc37266d4cbe61b932e9dcb3b9471a51cb986e472a69acc371a6947f68fe8e349e3730dc78d5127986e449a7e0cc371f81459e61b9166a3bb30dc8ee4cc7986e331a88ccc3722313bbe7778e349b9b30dc6e6515f986e457a7b2cc371ec94ab661b9006a03b3e249a94ecf99de49d29b7cea91de24c3a8b2d27322c9306e7208b3721860c5c82451bf8a8605fc70592d09f0f39ac8b5934b2015474653d8f289e5f33bc3708f2ea6ab21ac7cb533198aa4cc29accd591b6e48ea63fc5732a953ef677894939dd64bc27f0cc5523b53b066ee8ec09c6333b47098e309d831edc7608c5d98b231748b251ad986e46b2a66ce6b1d154e6e0d98f309dd30a94798540d97c2356497f53c38c665202a13cc6b2653353c6ae52bd85e64e4a9f6d3ed1f0146b66328c6323594d8661b8c6b18d246b2738d32b1d8943fe2fc8f7ea19f356469153eb986e4444591956f087a3c4c78d86731ef2543c79c93f31e1e4fac2bd8d56a7d717f459187f11a1238bc5aa93eb20ba39042958f81026e168c85250b39b1209ec9ca4eb58a1e3ad474d4c79a7463cd2ab7d33f2add32f665e8e34a67f38d46188c13267d3c7661b8c191ef255bc78e5389a41e4c3c735916b29c2402aa28c92124594ba6793920f1cd6330c74591f09d2f23741b680e519363a5c72c8ea1189a1edc5ac91611aea316c8275207a42245b48b59207253a4ba2641cd5522da3a2a640cb97173a329278ecf1d0ce53a8664d8ea121723204641945121c13a8632b87e71fe2350a6b7c7a923fd4f9e61b92929a8730dc9a0867d0a1e43946458f9699f71ab43ca9362a5b34b6471a5363a6c638d26b4cc371e35305e9d0900a98271ea46098c171ad233ec68093789f4331a46318eff9dfe4e82697cd2f1f423c02654cf3319824a9a6e7cd591216373a661cf27238a483c6358c691cd655c2652d2951d16354479e8eeb98d631a4ab851499e4e47c2660cc15181e33f46608e62a62f2c8c94a929d1d164c5a935d26b22914c967bc863f200a399a727cc371ba64cbca5492baa24b3bf4908916d22d63554805920f224a3a2a766cc37067e22846808ce911ea3b34a4d8e4f197e3f0464c9324a7172e0c8054c25a41e45aa6acc1691a5e47fa61acb23253a3a2c9784ff99c1638248b58f27241d3b3624d8ecca53b31ac634929ca48334bc8ffce35197b30c499fcf21267e3cc2780cf01198232f47984d29986e315c0bf91411e6a157c888900719364b7c74b8e031abe54043dd8d11234d38ee7fa900a9d9336fc04c8fe29d4720f42bd893119324dac7518ec89b2702449ca532d801e381464e904ca30726f416e91829ccb21546c58f8ea9130b8ca444d3d9c6a32f465d8cb31dde34f46b48f20a69f3fa484885171bd2530a8bfcc0722fd3da617185a31ed150ae5c1942aa87f2ea4a1f52a5900e4a926b0c931192a3582a4dce4729354aa66ee92a89ae3388c6c38d70a06b2f94726903499e3201c6438cf0a8f32fb45c39478a5cb2fb430592e4970b2e149a7501597c240529d3ce07192e4e9aa40ce6529012e965d2932ca4fb364c93e5271979649c293bcc0d24ed49b6606926c98bf317c61b8e3aa4e731749394f959f2a34a48ff4f319f2a3cc48ff52a79a521a22790cf310d11480e9018f20a7972f8c9e5542d993650b27dcce231f713a267238e88a64b16cc99254439252))) (q (ReplayFast.packedGroup 6 0x34d651c8e2f1f2139c6ab7843d1e263c6c339924115de39c49494cdd9eb21f043e18c3d1bb6382c5ff8c311c2a375466e5331987a376c7058edb22222ffcab7843d18624cc469a929d186a4baca1c93311a6a30d477892eb253a30f47058edb1e3a3bf4ab7843d1e26490416987f11816301c5fb93311a6a30d4778929d187a382c76d8f1d1dfa55bc21e8f1324820b4ca0388551e9a29847878afd1d9a3d6448e87c1214237d494b909126d23494a6a92929d9b55bc21e8f13274e3a648058c9508d24a4a5fbd31717ee30f47058edb222255bc21e8f1324820b4c3f88c0b180e14f48408f4d0c1228e47178f0f20922bf47668ed519b612ec70990a90a4e4d8a766d3a71d32402c5ed822f1f6d2fde6bd8bf7187a389c705956f087a3c4c78d8673182a30446b78f1d24821fc46188e111c26396c9b18e5f0c3e0c047f487c11eb24e9c8059005170e3b34a3b81a31fa12fde94b93a720162e1c5fb8ef1187a382cab7843d1e263c6c3398f1d24821d546068afd1d323b4c90f8c951d8a389494990051b5e003484c4bf79e1e298414f9101176e390c5f68bf127ce51dc47a8f7ea8733cd470a8dd5278a1f0c7ac87c119bb424486191d922d2383c6889165062e530a9e2cef1187a3c7477e956f087a3c4c92087f1274e402c5c393950c662f8c5c28f0f1d32325464c929328ee534c0d19060970b2e1c14f8fd0a72b3c748024fb7970e224ca9f4cdb97fe30c43e18f591daa1f0425d9091218647648548cdb22d24d8c6878fb69a6b4cc45918c3d1c163b6c8888bff1e3a3bf4908910b2ade10f49208c311cd64e8497d920f1a6a4d8477883cb03b24e9c8ba93951c2a38447098f3522564d8c5c2861f278a35ea9cad56f087a3c4c5ff9241186242448ec8d2522564a4c142846927294cc676d91111e3a3bf4ab7843d1ae24cc497d94ad19ba3cd2998cedb1ae230f4705956f087a3c4c78d86731e3a3bf492087f126623bc4a1c956f087a3b6c8888c8f1e6a35c466e54399af650e46519297274e4a148058c9519324a4c802947729a639a45fb8ec51da63c3a9cad39526d152b692082d31816301c00888552201328e7058d6f182a30446fa8e111c26428472d93630712397c8f3861f278b0c047f44ed3987a487c2d489ed1da64d8a94bcbff18621f0c7ac87c11a7342448ec828522d130f65228b3d26c535c6ab7843d1e26490457e9431a7e23c3a66ecdd51c2a382c6188bff214224740cc83891eb248a48f3921f21864d1466e9362991f49041698c0b180e004429e9100a80355bc21e8f131e3619cc5ff924115de30c448e81991eb248a490e921f192a069c94990151d894cc692091f125e23baca1c9369272a202c8058c97266150e677585731db655bc21e8f13248230c45ff8faf27e23c3a76dcbff248230c45bc8ebb1eca37447c6947f1b22357476d9439255a370c92c8db91b6e36bc6b98cff1dc6282c0d3875f28023d946e88f8d171650e49568d912482370c92c8db91ae655bc21e873502aa3d8c8975401a09e24740cc8f592452487aa1ccf6528723494a978f651ba23e346c88edb16f23aeca3f8d5d17fe3aa4778924102d230c48ca8fb3261e15cc5c49401100e326c287904d001e3fc486f8c91191e50b2a00d40117c644bc7179431001e2d641df8fab1aea35c45058c3d19fe410c771869b21963cac09388b71bc637846ad9363216e33ac0b392149ae355bc21e92410fe2395c8278dd5067e1cd49b4880b170a419479a892d1ea950c69208169283a489c67f869b20863b8aa1ccf651d523bc49078dd11f1a49043f8916b287250c45ff8f651d523bc4a1c8b9523e2483c8b58dd11f1a364476d8b791d7651fc6ae924102d2097c6188c9b1ae23aa47788b9523e2314c9208755181209dc7708bd51c4a069c69c8ee29ae333fc6de92591fc62f445eb8e411a3648ec8db8e251c9238bc7308ee319e64da40828d71166e43ac71092971f5635f49e28d6f2ade30546088127062e397c9018e5b011a3c129e2d3c521854a5e5ac904d1f8e1a2c8965431a0163c44a97535d97e64962692cd6f182a304437c868b26f14c363af8a0b034e4c3494c53c59bc64332679cc310eda4d4c5ac83bf1afa3fa48488127116e0c5c6794e61a4821d5412f8c0d181239825eacddb1936328494c8fdb0f863a3c5089433a4e2448aa1ccf651d523bc4907916b16f23aec6e8947f1aba3e346c892411f664c3c5f992591b7a36cc67f8ee3034e50e45ea9432a8733d946e88ea91de23e349c49240a32b3d947548ef116f23aec6e8947f1aba2e548f893351eca37447c692410fe2402c5f18b83232a3274a3b81a3176d46567b28dd11f1a402c5c18ea91de22e548f892410fe241340078b591aea393c19f8e3b26d14cd64038dd318a6326c826800f16b23fc46ba94ff21bd3b6e9208dab1c0a49646e192aca8c7257ca314ff39eca3aa47789503171636746c28d8d1b1235cc8f8930f1c1654bc5bc8ebb28fe357492086d515de1fc46b7956f182a30446048c0b1fe638547088e131cb64d8c72f861f1fd2390402c833f24064da42758edb1fea3c948058bb5177e4b7c99a92ac9fe755bc21e924114e21b543f88c091816424c84888a51c820cfc39a815524064da479a84eb1fea3d5471f8f252016121c1358bb51fe6421c3c38e432a01358e60a8c111ade) (q (ReplayFast.packedGroup 6 0x32945cf94811dae3bc4ab7843d1e263c6c3399331240e456c7628dff0396490412f928b1b7236f494992e91942349464a8ddb187a4044720947d243616a49b18e1319da4fd48488b03205e1f02945cf1d1dfa3204908910b1caa32945cf94812662481c0e5924104be43aa8add24104be36cc7ee915a9cab52146bd93311e3a3bf49038c811db64444908910b2ade10f47898f1b0ce64904577825f17e62e64a408ed71de2395478e8efd190248448858b9929023b5c9989207251634947028ca11e3a3bf4640921122162e64a408ed717522fcc99892072ade10f47898f1b0ce649045e78bdb24b236f46618ddb200a2f8c5f2940128ee4d4c62a910ea51740146928e051e3a3bf4640921122162e64a408ed71de22ea4ab7843d1e263c6c33992410eaa05a43f88c0d18124ff47f78cc32516500461e9353001e3d6490d8e251fc23b146d993e69cab34e49498db9151249647ea8bcf1c8248fc7298e55187a382476b8ba92ade10f492087f127163fbca008c9728fa486c2d49363280e55cc79a538b9e3a401272ad15b1d893f867ac921b194216a49418fe126c5500678e8efd2422442c8ba8c16a90b4cc478e8efd240e4904a42956f087a3b6c88893311e3a3bf4903940102223cd47898a8f1e1e02d472a8c812422442c5cf948103963b5c9c58e051c1234e29c5cef117563854ab7843d1e26490412f938b29b655bc21e8f131e3619cc920825f1a4a42443e08007265e3e24a0e8cbf1b7a43aa9c5d2931b7243aaa42cd93262d4f9e1de909aa8034cc478e8efd240e3204908910b2482097ca0093311e3a3bf49038d93248150066528b9f020a52040e5901099474874a3ecf591daa51f272ad3311e3a3bf49038c8124823d346c993169e9b390478e8efd2422442c920825f173e0414a4081cb20214cc676d91111e3a3bf4908910b2ade10f478992410daa0b4c6048c0b180e4cc47208059067e1cd40aa904926d23c3c79a90811f220cec1e18b23262e3204664cb9f09d652041ed8f249ae3374c40390a0a6634cc46b88e8b1646382c76d956f087a3c4c9208cc9269a3c3c95d94db0712479c0cc891d1db64cc46b88e8b164633246e98e0b222255bc21e92d126d2323c79a8e1515064d14a618f4d218535c69988ba918c6319478e8efd2422442cab7843d1e2649043f88e6b25564a549078b9d1ae22c8c72a8f9f22be1f0c6518c6318ca472c5ac8e0b1e3a3bf4908910b24821fc46928fb5209a353c64e8b87200a51dc0d18fd09947552469c8c3d274e353c1178b8709e62fb4868547d8f822fda6b8ce6b241e3bc49988dd31c163b6c78e8d711cd6483c9988e271a72349476d956f087a3c4c920934d1e1e3b6c888956f087a516c9b48c8f1e6a3854a3e4d719e4e30f46b890a1123a06641c4932f23ce328c802940126d14cc67058edb2ade10f47898f1b0ce63c7477e924126624f9c73593a125f6483c5f98ef11e4e34e45e48d2524b236c476289070d36489c0078b591efa35d45918cc9209d4f9e9988edb222255bc21e93e7253a521469c91f1271652b479a4d399e3a55bc21e8f131de23c9c94b92929947382c5ff8c31194634e29c5d3e71db6382c9c5956f087a3c4c6ea91d11e1e4a749f89240a39f335466991a0a96b38541c491e703322ffc61890912186476418b916919f73444a6151d19c2a0e248f3819917fe30c4a6d9091218647648b48d0f1a224744a618f4d8a2e4d8aa6dc7950d5a4d8a9c5ceeb0ae64a74888956f087a3c4c9c59240a90b3bac2b9929d1c163b6c888956f087a3c4c920948516b235d49c554859a4a15cc7058edb222255bc21e8d6f182a3044913904d1242323472f8e5b1992413c0cc948529b61bb4769538ba09e42dc0bf8dd51e1e3cd41e18eb1271644ba769d369191e3cd2664d56f087a3c4c920817f28614f9e9988e0b2ade10f47898f1b0ce64bc465f8ef1252e4f9c6928cc9185a30bc8b087b71f6a336c8054cc9a66255bc21e8f131e3619cc65f8bc925e23bc478e8efd24821fc4664900b17d22e1c7698ef11992402c6928e0b1e9a489c6928f1d16b23e246be8bf719f64012769cec51b6249645f98ca5204e3f748684cdb9a4a55bc21e8f131e3619cc78e9227200a3d34a0d54c59792490492c8bd717a22c8cab7843d1e2605a43f8923b225e2edc7248e2f1c72083ca625297979249046e18db724b13f769208755181a30245da8fdca04f49043aa8c0d18122f0c5de90209e9b2e1c6928edb222230546088d6f1e3a55bc21e92410fe228b48028e5f1cb638446778cfb2122176ca4286ed09da3cd49b48c8f146a3f449754cfb970e41445b98edb1e3a3bf4908910b2ade10f478992410fe23bd4a3b81a31fa233eca40934d1e1d33266928e0b1db655bc21e8f131e3619cc5ff8c31193641345ac8f891f5635d46be8cc9179241445b98f1d1dfa4844885956f087a3c4c9208755181a30246d8925917e632947a68e2b177e409c84d8f0f129e4d34a404f4d9b6241445b98f1d1dfa4844885956f087a3c4c9208755181a302481c9021129e3884a40904f269a0db47874cc99d8a2fdc6648e111e9a28b48954cc996b235f46928ca119a24d8c6648ec09d9b36c49208755181a302452688b120713d366f18e130fde4d8c66a8d4697ef2ffc61890911fd23844093912aa8733c7477e94d31cd1) (ReplayFast.packedGroup 6 0x53dc76d91112ade10f47898d471e1e3afc77c8c8d26c61b849fa93570c8e3b4a896cd912ade10f47898f1b1a72483c7d9916b17763f3c7de8ee29a8f3f846a38b22a60b44c4a7b8edb222255bc21e8f1324820b4c6b78c151822302c60393051bc644b418b88b7024e41249b18e5f1cb633ac90a8e2f268a1b8479a8f0f03563e42896d13129ee4c146f1915b17fe30c484985db1afa44b489894f7260a378c84981d91e5a001c8d485db22b63f845918edb2ade10f4789908127ee191c6a38f0ea7ef375c9fb5081a26253dc9828de31e723d647f08edb21023904a7b90930bb6457462f956f087a3b6c8888f3523ce279c0ec8f2d000e46a47f08b232662309459191112ade10f47898073234a444421e8f130646125478781ab209146968d28d1f1a3a432c99c8073215d4ce66478c3b209235ec0d5933921523c3a612d363184a55bc0d38c47189634e4855920f209224d48b54c25984a34846768c8f27ea4ce46bd4c25aade432c61d89c3243e412469c893518494206ab7843d2222420479a512da25a43362328ece9a8f4fc492053f795064d14a6193631386125403990cb1a424fda6f1cfe11db64444ab7843d1ade30546088de31c2a38447098f351cb64d8c72f88b700e642047208fe9000e46a46a390cd1a3e31248ef5081964649041698c0b180e00447c85305a26253dc76d911117fe55bc21e924105a630c46058c070f824c1470a8e111e6a44a40938fe91c823e441739080a60b1f0489894f722b63b6c8888bff2ade10f492082d31862302c603909121264afc72088b722524d8c67592651c8602348bcd0811e6953de7f08b231b224cc476d956f087a3c4c92081691dea30f4a6d94771a723c3c907916b177645e4a7b51319fc2349489894851eb2003ca0e5131a2b64cc4ab7843d1e263c6c3398f1d22623f845918d9126623b6cab7843d1e2649040b4825f260a330c6928e0522b63f845918d9126623b6cab7843d1e263c6c339924102d2097c79c8e611a4a38147f08b231b223b6c888956f087a3c4c78d8673248205a473c8d931e722ea47f08b231b223b6c78e8efd2ade10f4789924102d236f492c8bd12476392466d8fe1164649046c88dbd24b22f5c8db8e2f02d22f4491d8e491db6444478e956f087a3c4c438825f1fc63dac7208f0f1ffe401442f81650b4627b4a3b93ed175d336e94a8cdb25ee4fcc7874d93a6623c7477e921122da364c7f08b231db655bc21e8f1324824bdc9a68f0e9b273f845918edb2ade10f4789924119b6536c9a68f0e9cf33b146d8925917a22f5c91d912f1c9238bc2e992e11e1e3cd470a86471bae2a0c73c4e61a41e3ecc735916b1b7a3f8c92c8e611c822f4476294c52476402c7248c9b17ee4132982cef1241e3ecc735916b1b7a3f8c92c8e4117a22f5c91d912f1c9238bc7b58f0f260a3ce4a628fff0abe402a982d331241e45ac6928e051fc22c8c3e0909124824fcc1698d6f182a30446058c071c2a38447098e5b26c6397c30f8fe91c824c140088f90a60b3904ab7843d24821b546048c0b1e6a4c147aa93690ee2364c9ef9463261d44c67939213241e3ecc8b591311fe23ef49c58ec4a2634cc478e8f27241e45ac7f08edb1e3a3c9c9078e6b164655bc21e8f132482355c62b93f31db23c3c805855f193630e27decdb31cc1330e3e08d251c0a3f845918d911db64444ab7843d1e263c6c339924102d24e2c7628db124b22f449f892e124763c3c79a8e491c2a191c848538b8f8234947f08b231db64444ab7843d1e2649049f892e11e1e3cd432394229cf3424473c90bea7072fa451a9382a5ef3f845918edb2ade10f4920864725ed336e6928e0517ee336c8268c9b2015456e7f08b231b222dbc5b68c2f185a4cc476d956f087a3c4c78d86731e3a3bf4920816904be306497792f1223a447c5dd8ef11eb2479c9498d25290a3c9c6de925917a22f5c5f991b7270e3dac7308fe31e1e3b147209422a90b381461e8c951d7d3f866799331221e3f84a428d912ade10f47898f1b0ce63c74920915b17764e2c5f98ba924b236f46618fbd187a37fcab7843d2482349464a947d24364b849f985a922624d8a7ded2932a923ef29c5d4851b222eec8ad8dff1db63c7477e956f087a3c4c92087f1194a2eac9f98f0f29b64a2c6928bf728461f042ed932f1cce40147889353182d3f86a428d912ade10f47898f1b0ce63c7477e92411de23b146d9925917e639846524cf3a41e39aca49ce8b2925443e78e8efd242245b47458eeb25dd508ea6d8dff2122462ca114bf79bfe2d647c48d7d17ed2eee9208dc31b724962945d56f087a3c4c78d8fcf2a923a2c96a4ca39bfe349464a8ca2a2b7521476d91111e3a3bf4ab7843d1e264904169825f1816301c720935726d239548ad948527e649028adcf0f0c8e1dc479a904921020cec652895f2021395678e8efd0122041465253579c823b6c888956f087a3c4c92082d31816301c3ea85431e6a4d5c78754859e3a3bf464093311db64444908910b2ade10f47898f1b0ce6490436a8c091816481ca428d7b1caa32945cf948103963b5c778915b1d8a4a2c4c78bbb0bfa4a4c8878e4112323c94824510f9dae55bc21e8f131e3619cc78e924102d2443c6928dff187a5074679800f265e5002887d2e927fa4012945cf1d1dfa3204908910b1caa)))) (q (q (ReplayFast.packedGroup 6 0x3674ab7843d1e263c6c78e93311bfe3b6c6c78f1d24821fc4692900518ae2a0c7fa947320154cc67e782f3266226a48025473a8e63ed26c3cf651ba235cc6c28f8c985755bc21e8c2a9e9b3b6cab7843d1e9a500c615833f26d201647a68e411db62e3c78e8efd2422442cab7843d24821b546048c0b1b0e412479a8d8d19924c5a6c3c33f26d201647a68e411db63674ab792410daa2bbc6048c0b22223d946e88ea91f1a3bc46c6930f240613ac5e38f25176a361c7b28dff1a4a4654a974d87a55a48d45f0952e985730ac6c28d8716463cd48888b7498573c7477e956f087a481c6b98d8d1855500e5c78f1d1dfa4844885956f087a2e646c48d8b29023cd476b911128063bc2615cc2b1ec93d367208dff1db636745c78f1d1dfa4844ab7843d1e26490436a81690fe2302460581550faa191c50f93691e9a2c8c6c28d891ae645ac8b68d55258a3d9490791111e1e3bc48248bc709d63c9471f8bb504d63e0499892931fc2349476d8d8f1dea327462b8a8328be431419a4fe1a8ee4a3c75e8f272016069c98f8c5317a93d363ea936902aa3b6c5c78f1d1dfa443c6c28d831e9a3292998cf1d24822bbc91a8be120092f1e92086d51812302c5df8bc71e493b6e78e8efd2ade10f47898f1b24823b6c88893311fc22c8c8988bab290a2eec7ac9357260a4da46478f351bc6191c78793f31ae637849624de3aade10f476d911126ae2eec7ac930526d23f8459193311b2244c45d594851bc63cac6478f3517fe30c43e18d1722d2344470887c11cf645748668c3d29ee430c18b88b71e8e52e49b14de1a1663f3a795d35717763d64982936907963ea43e18fe122624cc45918d91175652146f18413219a069c61e94f71db644445ff956f087a49041698c311816301c8658f2b13de11346898317116e37848b4904926c6344468794c31e5234d479a535797760f2c7d487c31fc244c49988b231b222eaca428de3082643340d38c3d29ee3b6c8888bff2ade10f492082d31862302c60393571fc243349988b231b2244c45d594851bc6069c61e94f71db655bc21e8f1324824d747ac9431243d4d766088d6f182a44c49988fe1164636445d594851bc62c8472f8e5b1c224d7464690cd187a53dc76d91112ade10f492082d31816301c3e092652122390c3768e4122f14d7689893311fc22c8c6c88bab290a378c59090cd187a376ca7b8bff18623afc3e18f5924e244a47078e1119de49d42119162a6af51f472090cb04ba22dc093936322d233ac93a93571e512eee7f090cd26622c8c6c89131175652146f181a7187a53dc76d956f087a3c4c920921f286315eca184de3aade10f47898f1b0ce63c7477e92411bc655bc21e8f131e3649045dd92931f9e3bc4771930f1b664d726f1cd7322d64b147e7920f17e63bc492c8daf1d89521686694f71fc2349464a94851eb2003c82650cd9e3a55bc21e8f131e3619cc8668de31e3a43347938efd242244c463093311b6235546de924102d23f845918b6f1b222eac5b68c1922724e645e8923b1c9244b469294f70d362fdc9134de3a83640126d8cf1d219a3c9c77893311fc22c8c6c89131175644b469294f72ade10f47898f1b0ce649045f992591b623b1434d8de31fc22c8cab7843d1e26490476d94db269a3c3a6f1d22717ef53dc76d911117fe55bc21e924105a630c46058c07001e1edc5ac83bf17ee378c6be8e4121264afc45b91a726c633ac93a921526af390c03f9178a19b4cc47f08b231b2244c45d5912d1a4a3b6cab7843d1e263c6c3399241241e4c3c735916b17e649646de8db324263b14866935729b64fcc78753579fc22c8c5c494f717fe4904618800f0f6e2d641df8bf71bc635f49ab9093257e4da445b91a701224d8c67594572275433634d8d6529c2402a896d56f087a3c4c9208d39241e4c3c8b58bf3177649649498dbd242553de8988bab1fc22c8c6c892411b56381470492591a722fcc98751319fc22c8c998913129ee37fc704912ca9ef44c4a7b8fe11646364476d956f087a3c4c920816904be1fc48668ef917764a4caa48ef11f6633ec9098c1b1b7a3ce492c8fe317a22f5c72091b7298a38bc7b5900b1e1e157c7ff4ef9a19a3be4729913129ee456c5d493311e3a3bf4ab7843d1e263c6c9208aef1ae645ac9628fcf241e4a5c89284f32726401267dcb231d7e3b8464b8d479e22402a866cef91ca644c48ad8ba926623c7477e956f087a3c4c78d924115de3d649829369219a456cab7843d1db644447f091311df23d6498293691a8e3cd46eb8e150f821f0ca7b8e0d164636447898bff248230c45dd93f318363c3c6ed864722ca47648619129062e33ea866cd7322d64b147e7920f257a401260dd1312ade10f478992931de23ecc9988f1b1f9e35cc76d91111fc23be498293691a8e3cd470a87c129ee2c8c920825f225a484c60d8dbd1fc5351e6478b22a60b2ffc6188301050a44a277ccef926623f845919131260a44b4a7b8edb222255bc21e8f131ade30546088e151c22384c79a8e5b26c6397c6a3861f1fc22c8c92082d31816301c7ac87c11fd239040088f909a8f351c7e48f0e9df34cc47f08b2322624c148968ddb29ee456c7068bff18623be43e18f59219a45941da87c12252375c84890930c3e4d5c45293631c6243a277cd3311fc22c8c8989305225a) (q (ReplayFast.packedGroup 6 0x3b5c7788ea91eca3a74ab7843d1e263c6c3398ec528fa367478e8efd24821d546068c09194a00348108219251634946b14cc999924cc47458e9d2ade10f47898f1b0ce63b6c5c790bd1dae3bc4762947d1b3a3c7477e92410eaa30346049195194a0034810909b06224012664cedb171e42f476b947d1e3a3bf492087f10f8633245d48ff69993176c7048edb171e42f476b8ef11d523d9474e956f087a3c4c78d86731d8a51f46ce8f1d1dfa49043aa8c0d1812329400690211ac60864692928aa32b3b6c5c790bd1dae3c7477e92410fe23fde5d68d831766481c9d3939528022f8c7fb5331aade10f47898f1b0ce63e8478e8efd2682457c63293a0a17b3c7477e9211221655bc21e8f13217951f676d8d9d1e3a55bc21e8f131e3619cc92081691c923bd461e947728fa4ba274ecedb1b3a3c74ab7843d1e263c6c339924102d23a7499892e9232a392477a947d28ed46568ca8cc91d3a3c7477e8edb280632945cf8b8f2422442cab7843d16ea444479a8d8d29023b5c7898f1b0ce64cc49748d9d24822bbc7298d2525162f9c5dc93a8a32b46547a68dff21223fa470993caa8fb2fac91d50bda9024aac9754bb9977248da998ce9d26623d346ff8edb1b3a2ffc78e8efd24822bbc6188c3d217a1f0c7ac8cdd28fa4c14a018e531a4a4da4652928b05e648fc5f78d1128ed42f661e8e9d26623b6c5c78f1d1dfa4844885956f087a3c4c78d8673274e3324a0190bd1d3a46546ff8edb1b3a2e3c78e8efd2422442cab7843d24822bbca018ca5173e2dd48888f351b1a52046b18ed71a4a4014a8d928aa17b32948058bab27423e8485e4d11902622848b450bd98ca430e7368d5c999346547a68dff1db6363c5ff8c311c2a332484891d921860b744de9129062e3d1c68890bc9d3b4cc47a68dff1db6363c3af8e9d187a282c0d390b51eb6487a74ecedb16463634998875f1e9a37fc6ce8d8f2ade10f492081691d3a444479a933723122fa491d8e49296a42da8c4cb231b121d7c6c78f1d1e4e47c48c490b6a66f55bc21e8edb1646363474e91111e6a36249988f4d1bfe3c7499b956f087a3b6c5918d8d22223cd470a8d89232a4cc47a68dff1b3a3c4c920816928463b6c998875f1e9a37fc6c7924102d2348c72494b5216d508e8608d25284642447878ef5251e51da99bcf27241e47c4735933720154306ab7843d1e264a4caa48ef1201647c499bc80718a62a0ca454e9d9db62c8c6c493311e9a37fc5ff924114e22bbc6188f652a063aa467f8ef1261e47c474e8edb164636247b28ea91de24c3c5bd91951b3a490457781690fe2541c5f492ad247634947248ff29d3b402c4038c531ae2522c48e81991c863fc496892fd1ace4da48b494770d424b7c74e92aca32b4cc47a68dff1db6363c0038f07216e3b6c8ca94030f823d642ed800726623d346ff956f087a3c4c78d86731e3a3bf492087f1120e1d7c5ba932f1cce444479a8d8d266e43049e28ca317be51ca651cca3000e3b6cab7843d232a4cc43af8b7522223cd46c69337008e4124a018f1d1dfa329471091e713ce3d346ce8f1324821b5457781691812302c5f5925116fe125c7918f0f1c8a13ac0448fe71af63e049458b2d1a4a42e2651d477000e3b6cab7843d232a4cc43af8b7522223cd46c69337008e4124a018f1d1dfa329471091e713ce3d346ce92410daa05a46048c0b16fe3c8c72284eb011235ec7c087ed122e42e29e2d2e9274e305c8028b85278a3c3c57e8ca2a1833b6c6ce956f087a3c4c78d86731e3a49040b48e491dea30f4a3b92e917d649428cad19528e5530e73d915d29863d1c2b690c0a8e7176c9988f4d1bfe3b6c6c78f1d28e6401473351959c2a176c73d80071f121f049988f4d1bfe3b6c6c78f1d1dfa55bc21e8f1324821fc48ca933716f636249998d251f6a51cc7be932f194a2dd460b8be329c63fd47878fcd1af54cce76d8007232a4cdc6c48f0726623d346ff8d8f278a1d7c85b5473800e3c1c3af90b6a78b001c78387c11b3a363c78e8efd2ade10f478992410daa2bbc6048c0b1efa4cbc652928b16ea26a4a8d8be1222248d460b8fe7176a42dc850804706da41247878f23118e3c928cac7c11eb24cc476d956f087a3c4c78d86731e3a3bf45b58ed716463bc47be932f1d522dd49d091951e3a3bf43e08b6b16463df499793a116ea3b5c0038f891eb24cc46ff8edb1b3a55bc21e8f131e3619cc92081691a4a3ed4a0093c517c64ba40de9238a32b3f3c8ca93c525d146566ce940ca66337fc76d8d8f171e3c7477e9211221655bc21e8f131e3619cc9208169185638549988b23240e360c98b8b9f290246549fe94e728e64ba494587c1000e376c61e8c95194234947ac8f891bee48bc5029332a32b4cc476d8b8f1e3a3bf4908910b240e360c98b8b9f2902401476b4cc99c2a3d346ff90c3268a4f2e45b9362a8e74cc476d8b8f1e3a3bf4908910b240e360c98b8b9f29022c8c6158e151e9a37fcab7843d1e263c6c339924102d24ff4a7392e9251630f46929090a6633b6c6158f4d1e3a3bf49088b7b1b0a36246b9916b22da3554962920f1de24cc46bd94731db630ac07f8d87222236746c7956f087a3c4c92087f118ae4f2c62b8aef0fe2541c4d48be1201648dc1ab8e5328794f2e9498d251d120d5c9e5900aa8e73c7480253319db6) (ReplayFast.packedGroup 6 0x45ac705904d25263f3c9e992129fef3b6ca3e8b231b0a3c747fb947d23b22c8c5b68edb1b1230645c78da1244a368c5bd92411a32349477a94771806451493f9135000e3e24705904d1c162f1c9128edb28fa2c8c6c48d8d16f63a746ce956f087a3c4c78d92410fe24ab47e79111205a3b8c99d8f349fef45ac802920e9a4b2f1c9128edb28fa2c8c6c48d851d3a3674ab7843d1e263c6c92081691a4a3fdc9498fcf2a9251dc77892131ae63b8c98791f1251e536a5e3d2251db651f45918d8916f62db46ce8b8f1b42368c9208aef18322f1ca3e8c2f1d3a4764003927d0f823d6476d8d8f190e32247388d711c1230f46fb8e151c2630ac7fc93629ce3322c76d947d164636245bd8d9d1e3a490457787f11ce248948ec91e70bb63b6ca3e8b231b122dec5b68c2f185a36746c78b8f1b42368c9208aef1832300c8a2927f226a2eac5dc9161114e5192738d477193e4014907930f1cd6541c8054bc79a322f1c6b88e531fee2ee4a3b9137180639c25e3d22523b2479c2ed8edb28fa2c8c6c48b7b16da30bc6168d9d1b1e2e3c6d08da324822bbc60c8ef528ee34645e3922523b21f047f88edb28fa2c8c6c48d8516f63a746ce956f087a3c4c78d867324822bbc0b487f1283651b49878e6b22d62ee4a83900b114e201c6cb8d7a978f300c8a2927f226a2eac5dc9161114e315ca324e71a50e2f627fcca0b1262487a6b8d22523b2001c7838edb28fa2c8c6c48d8516f63a746ce956f087a3c4c78d867324822bbc0b487f1283651b498791f11cd645ac5dc95071352382c80592351ae21f1c19f8d7aa8cb35ec446925e9a3347643e08f5928fa382461e8ebe9deb3bd48ec87c11d963462912d1d90f823b2c5ed922517b647640038f891c0a34948265225a44a2fbca3b8ef51fee3462912d1d90bb63b6ca3e8b231b1236346c28e9d1b1e55bc21e8f131e364ab49498fcf22223bc46b98f3523e2382c70a81551c1a43048b28be91bb6484a68ccce921ee405c6b78c15182234647088e0f1dea0614341948724ce180c8d78de72449346623581851cb6346472f4ff397d2402a8ecd56f087a3c4c8ec94771fe63494a328bef17ca4a4c77054659db651f45918d851e3a51947fc8ff31a4a394c6c48d8d16f63a746ce956f087a3c4c78d924115de1fc47388ef1241e4c3c8b58bb9255a3f3c8888ee31e6a2f1c99dd0271fba434486054659fe6349472991d928ee3b6ca3e8b231b12361474e8d9d2ade10f47898f1b24822bbc0b48beb251e39c4778920f261e47c4735916b29b63b8c7e78bb9977248faa6dcd251ca63b6ca3e8b231b1a2dec6ce956f087a3c4c9208aef0fe230c45ff90271fba434491f900b255a34a47874e719fe6349472991d928ee3b6ca3e8b231b122dec5b68e9d1b3a2e3c6d08da32ade10f47898f1b0ce649045778c191d8a39c4949923f18063f748a2927f22693fce8ec94771db651f45918d8d1b3a55bc21e8f13248205a47f98e49187a536ca3292131d523d948888f0f1e6a38547f98c3d23b251dc76d947d164636246c28e9d1b3a55bc21e8f131e3619cc78e924102d21fc49478f2724263fe4907930f23e23b14735916b1d7a38345e3900b19a235c49b1819924e648027f9d1d928ee3b6ca3e8b231b12361474e8d9d2ade10f47898f1b0ce63c7477e924115de3fcc70a8cc91b0e4b148b59111241e3bc47628bc71fba42447028e092676550c9494ff39db651f45918d8d2ade10f479a91111fe5476676d947d16463634ab7843d23b23fdc77a8edb28fa2c8c6c48d851d3a3674ab7843d1e263c6c3398f1d1dfa49045778e151992361c962916b2222483c7788ec51fba2f1c8488e051ff24a4c5f39542a3b33cd488891d8978f3b6c6ce92410eaa55bc6068c091c82287c82481eb178e40828eccff71dea3b6ca3e8ff316453326705815521213fde6b78c151822204c4509378a8fb3b6c5ff8f1d1dfa30c4a3e8ff728ee33246c48d832806481c0aa8e151c16476476d8b8f1992362485e8e9d2ade10f47898f1b0ce63b5c5d4947d1eb24654a0d8ea699933a7476d8d9d171e55bc21e8f131e3619cc78e8efd24821d546068c09194a53347788ec519922ffc5ba91111fee51dca3e8edb2ade10f46188d851b1a443c79a8e0b02aa38548ec8edb1b0a443cab7843d1e3a3bf46528b7b1b3a3a747898f1b0ce653347788ec51fba51f47ac932f1aa23a9c5d58f1d1dfa55bc21e8f13248205a43f8946d28323372664d0bd001a408484d8219129e4a2c9748e0519923d9c6b151d98f8242448ec8813225133769d38c169d4f3c748024ff7a8fa3a7476d8d9d1b1e55bc21e8f131e3619cc78e8efd248205a47fb8d851b1a36248878ca51c162dd48888f3502aa3854a668ef11d8a3f74753947d1db63fdc6c2910f2ade10f46c68f1d1dfa36246528bab16ea444479a815519ba4e9c6ed8e151c163a746ce8d8f1e263c6c7ee93cf21221f042ed932f1cce459496a8c17272a3284a1c8fce9d4f4f3c9749091251e1f042ed8f0f210a530c79c8e7b1d4e4d8c34185272911533690794cd23e14f3e76d8ff71b1236749208aef1ca634949458bef247d3fde74e8edb171e55bc21e8f131e3619cc78e8efd217a3b5c7788ec51fee49040b48beb279d3fde9748e0919923d643e08d631b06500c903815519b9358e76d8b8f217a))) (q (ReplayFast.packedGroup 6 0x4e9c07283cb1eb23a3c48e80151d8e43825becf1d248205a47248f9f24a23c9a696cce9202d4c967cf956f087a3c4c78d867319d223d49929016a473346461a8b73217a35bc76d8d3f1b763a7478e8efd24822bbc0b4825f240e48e46b78edb1a7e36ec78e8efd24822bbc0898bef247e2ee46965239a8ee48e478e8efd240e30d47c68b73217a2df47cf8d6f1e3a3bf49038ef11db634fc6dd956f087a3c4c78d867324822bbc12f900519d21d3ca738be1262e360c5448fd5247e39a42378e531d8a3c3c80b8dfb0ec650ba5bed00b200a2fb478e8efd24821fc4a738fef262d48e67938d3917ce360c9289239262e2df45dc898f053a4042696ca89262d537e99290169a3335bc76d8d3f1b76370c74e8f1d2482364492c8d851b1234645f38bef17c22fb4a3b900b29be3a7478e8d2d1e3a355c403874f1e3a376c80291f11fca310c7564d2da00a5332a6fd16b200a483a68ccdc31ade3b6c69f8dbb2482364492c8d891b0a363c78e8efd079a2bbc0b48c09180e34646e18d6f1db634fc6dd92411b2249646c48d8d16f63c7477e956f087a2bbc3f894df1a5a381c6bc94df1a5a381c6e18d6f1db634fc6dd92411b2249646c48d8d16f641445b98f1d2ade10f43f88c19185a30bc7af8dc31ade3b6c69f8dbb2482364492c8d891b0a2dec78e8efd24222bbc3f88bd89ebf3d7c6178c2d1a5a33a4a6f8ddb1b8635bc76d8d3f1b7649046c8925916f62bbc3f88bab1772541c281900b1af631541ab8c710f7655947068c729ebf4c3c77890051d523d948888f351ebe30bc616905116e630643a78eb5270e2a0ca804f5fa01651e4a4e8d7b1f02090496893870ae63d7a6bccca516ea2ee4a8391110a06402c79a8d7b1216365c6bc93729a3351dc0899327213a2ee483e8e49194a4c3c9628e411e4e381c5058b8f1a31407e0408f289f3f0a941d09362971f3d6475f4d2d99d2537c6ed8dc31ade3b6c69f8dbb2482364492c8d891b0a363c78e8efd242235546158e0d18ae2a0c817925a97b3282c98f95072589346648e90a0a9bf370c6b78edb1a7e36ec9208d9124b236246c28b7b15de1fc46188ce929be370c6b78edb1a7e36ec9208d9124b236246c68d8516f655bc21e8f131e3619cc78e8efd15de05a43f88ef11e4e4014754940928363d9478791111e6a34645ec8d1902ca35bc76d8d3f1b7649040b48dc31b22496491d8e491b12361478e8efd15de19f469692c51bfa3ee25ecd00b2a0e4b146fe8f7aa9bf483c98794cd23e245ac5dc95070a06402c6bd8357100e2234a6f4d2d9772394c6964d199ade3b6c69f8dbb248205a46e18d9124b248ec7248d891b0a2dec78e8efd15de1fc4652910f1772541c729900b06da34b274ecd6f1db634fc9208e9d1b8636ec68c8e9d17b235bc76d8d3f1b762f6c78e8efd2422442cab7843d1e263c6c33992410daa2bbc6048c0b1cd63e849078d391e4e2e3c7cf8d8f1cd6483c7788d6f1db634fc6dd8bdb1e3a3bf4908956f087a3c4c78d867324822bbc5ca8bad1b06500c6c48f3d247e45b45918503266235ec0cc8241203e50a48024f9fa52a4bec5dc8fe718ca394c28181131af651dc64f900511ea539ca7a951b22da2ed4736949b1f3e39041c082411b1a3c949014d199a3240a46c8947ca0532dcc5ec8d6f1db634fc6dd956f087a3c4c78d86731e3a2c8c85e8c3525d250348024d1997b235bc76d8d3f1b762f6cab7843d1e263c6c3398f1d1dfa490457781691a322f645ff8d6f1db634fc6dd8dc317b655bc21e8f131e3619cc78e8efd248205a48ff8d9124b2363c6c28d8d2052370c6b78edb1a7e36ec9208d9124b22dec5ed8aef0fe22ee4a8381132016327ca3b5029994a4c3c9628ef11e4e3aa4a9a940924763d94a3b8f0f1c9244440bf8f35200a276417181652836429c6fe875f205134665918c35262e4ba492880b728ee327c802951b201550a67348ec497b335bc76d8d3f1b76370c5ed8f1d1dfa49045778c99192e51dc089923f17722f6494a8ba9175a11a492c8d9128012f669208aef1ade3b6c69f8dbb02262ee491b923f1806370c78e8efd12da30645b9905120162e1c0d1846920e64c5c98791371b2240144dd8bd89d3b2f6cab7843d1e263c6c5ff92410fe230c495692931f9e55247788c351d3a3b8ca148ef1186a36446b78edb1a7e49046df8d191ade3b6c69f8e9d1dc63bc461a8bdb2ade10f4789924102d21fc45ca94cd23e2321c6b78edb1a7e49040b48c9f264e51da643d00b28124e0c7878d7b1dc23b646b9875f263134668ec930ea853484c64b8dfb1dc2402c76c8b8b1ae650a461a91112ade10f47899241172a3ecc8898bc71dd550a6a66930f0ebe50a4a7188931e1e3ebc6bd4bc79ef63c3a8eccbf328fb362492c4e9d9de230d46c88bdb17fe35bc76d8d3f24821fc48ff8db51d3a35bc76d8d3f1b6a3bc45eb8bf3261e3f74a148cff1d9a54ba74ed25916f6362498790271fba4344a14900b19fe327ca9a9476a85349043f88c99192e51dc770942920153b6eab7843d1e263c6c76d8d8f1d3a51f45918d851b1a47642ed8bc71a32321c6448d2522223cd470a91651c0a382c6bb4d259a322f1c74e924102d23d949568ea91dc6325490990431dc134665e391d9000e3e2476d947d1646361474e956f087a3c4c78d924102d234646928ff728da) (q (ReplayFast.packedGroup 6 0x69c74e93d51eb2247472b4e91a4823a44724956f087a3c4c68c954925263bc461a8d9124b22f4495681691a7248ec787921317af06cc01693629d2355bc21e8f131a324ab47488f0f1a7355bc21e8f131a324a4c7789549186a4fc49204e91aade10f47898f1b1a323f3c7488d731a7251dc9498ef12a9230d46c8924124b24ab48888bd713b2237479a8c8f26d12f5e68c8bf32ade10f478992931de24c3c5eb8bd12a9230d492087f1225e38bc6948e3909962edc8054d299a322fcc945817f2ade10f47898d6f25263bc4987920f1aa23c6c7e78e9d1db634fc92090a701ae3ce47868d2d1a522ffc6188a91143644a2694d369186e370c6d08bd71ba63c4c16987f116463744a9793a3269a32dc6188e3b1a52201c7878f55200e3cd464d8e0315064efc9a5819929fd3a4669c94772ade10f47898bff1ade34649498ef12a9230d46c8924124b22fcc987920f1aa24a2c5eb92ad22223a7476d8d3f04be30c47ef8f0f1d2255bc21e8f131a324a4c7789549186a3644920925917e64c3c12f92191fc53a469098ec9236e35ec7f18e2f15d2390417f8fff1e6a0d1406b8f391bae03fc78691831a5a343454891689fbf35bc76d8d3f2482097c2378fe29a7355bc21e8f131ade3464aa492931de230d46c8924124b22fcc78d8fcf255a3b6c69f83cd1812301c69c956f087a3c4c6b78d1925263bc4987920f1aa24a2caa48c35255a444476d8d3f24820f340b487f11812301c7ef907f1c823a44ab7843d1e2635bc68c92931de2483c6a88edb1a7e302492083cd180e4a2c7ef907f213a24546bd8e5328b53a46787928f09fe3af47484d399ae6360c787929d2426486483f839d20f94a7676d91ff17fe54d290cd56f087a3c4c68c92931de22fcc9878f1b1f9e48646fd8fbd1dc5486668c928b0af655bc956911117fe35bc76d8d3f087a0bfc79a80991af63a746188ebf2a7a3b5416e89bd09764c426c1cd6f1db634fc92083cd1812301c2378ab920fd3a469098f351c0e43027efcd19255a55bc21e8f1317fe35bc9498e9d1db634fc92083cd1862302460380b7073a2ae4909907d1e1e282c7038e412a7a247495d4d199ade3b6c69f8f1d1dfa4844ab7843d1e2649041e68aef1812301c6dd8d191ba23d947ef8d191cd6483c78e8e9117c24012748cd191cd6483c6b78edb1a7e36ec78e924102d23a447248f9f24763c9a748ce9d1a323a446bd8dd11eca35bc76d8d3f1b76370c78e8efd242255bc21e8f1324822bbc12f8d831a3239ac9078d6f1db634fc6dd8e9d1e3a49041e681691812301c90c8e9d1a323a446bd8dd11eca39ac9078d6f1db634fc6dd8f1d2ade10f47899241079a3024603929d1d3a34647488d7b1ba23d946b78edb1a7e36ecab7843d24822bbc71988dd15d234e48518d8f1ba23d948888e6b241e3bc46b78edb1a7e36ecab7843d1e263c6c3398f1d1dfa490436a8aef1812302c5d6929517723f9c7ee8bb51ca60a747928ec51a5a41246fe804727220cd2851d23f1ca634b431f89d126623d14591817f214636341918f3b26c54a7678788390b263c9c83e8e071ca64a7447a8d2ca433427490c8e531d2235ec703929d11ea34b290cd23b1e4d360e8b68d8324b2364459193310c7e48647ea846f247e3c3c7298ae91a593f7ea3b811317de427491f8bb91c922ae490c92951e1e45b45d68d38a4333c7477e92189b0739ac9078f1d1dfa49045778d83252a3f7c802529d866a18fc76a8ebf266134e668c8e6b241e35bc76d8d3f1b76370c74e924124b234e46c88e9916464cc43e14e919ba23d948888e6b241e35bc76d8d3f1b763c7477e92112ade10f47899241079a2bbc6048c070a06427483e8e491c821bdc04c89991e1e45b479a8e9117ce3c9c74c8afd02ca0b8c91c4e91a47e2ee474852399daa12ec8534d199e3a346461a923917c2401291cd2391a322c8c7458f8d253a35bc76d8d3f1b763a74ab7843d1e263c6c3398f1d1dfa49041e68aef1812301c8e28d1916463a2c94e8c15182235bc78e8efd176653546bd937b1ade3b6c69f8dbb1a3230d45be923916463a2c7c6929d1e3a3bf4a69940110d63bc474e8d6f1db634fcab7843d1e263c6c3398f1d1dfa49040b48d2d066a3c1c76a93a71e4e34e49288d8f175a20e498b8f0f1fba23741b68ec51bfa42825d9cd6f1db634fc6dd924115de48fc6b78edb1a7e140c6bd8e53247234647c68c351b763a74ab7843d1e263c7477e924115de05a491a8bb31ade3b6c69f85031af6394c68c8c351de22c8c74e956f087a3c4c78d8673177e08644d48ec519d223d45b98f9f29bd2dce91c8dfd1ade3b6c69f8dbb24822bbc7f385031af6394c68c8f8d222230d45b990bd1d3a3c74ab7843d1e261b540b48c0918163c9c69c925116fe363c72488391e46405c7879049066a23740238f07216d2ece98b8bb31ade3b6c69f85031af6394c5918f8d16e642f49928f9f1ade3b6c69f85031af6394c92087f11b163b5419a8d2d1c7221ac8058b870c6641826c5d56f087a3c4c92087f11d324e9c7878b8520152ece7938d3924a22ecc6c594031c9220e41208f0f15d234b431f89d11d9639ec32b8f452ade10f47898f0f222249049ed82e31e1643d47828833213d4716a3b8113213a48fc5dc907d1c9202dc55c94d529a64c5c72091c51e1e35eca008e071216) (ReplayFast.packedGroup 6 0x4e1c2b9947125f647c47788fc5222254eca388bc7185647c47788fc5222234647018b2317fe35bc76d8d3f2ade10f4789924102d247fc6df953517d25024a3b8f0f25c23274a4c817f1e6a30cc72c553b9e4e325450592e11e6a375472b930d033249cca9d54719ade3b6c69f8bf3164636449208d8924b236fca388cff1eca44446158d191c063c74ab7843d1e26444c7878f7b1aad51c6a38920f1cd62ffc6b78edb1a7e2fcc5918d912482362492c8db5170644bc6158bc717464e1c2b98d191c0655bc21e8f131862225c889913b101635ec7d78f0f1ec63d946ea930d1dc551c66b78edb1a7e2fcc5918d912482362492c8db51b7e2f1c5d18c2b270e3464ab7843d1e263c6c3398f1d1de23c9c7548ec51eca1a6ca385387964636445b78b6d185e30b468c8d6f1db634fcab7843d1e263c6c33992411832447497893871eb23bc45f98d8924b236fc6da8cbf1d8a3254aa74c2b97462f1c5918b6f16da30bc6168f1d1dfa490460c8c2b2a0a30ac5f18b23170649043f8943d1a1252dc6b78edb1a7e37045918d912482361492c8bf3178e47c47788fc52ade10f47898ba327e23c3c88887f1293a3e0409b882116da2dbc60c8b6b227247bc92592e11e6a45ec34883691a323c6c3398c150daa30246058a0f201e35ec9228145165a10c47919049045617e47b490b10af61564a0d869b21a552de5aa9064a87b2e8c5918d911a3235bc76d8d3f2ade10f47898f1b0ce63c7477e92411ae645ac9628f65241e2fcc6c48ef124b236fc6da8f271d8a1a6ca385505a70e541497754719646490468c956f087a3c4c6188bff222651c47874c2b97462c8c70f8f1d248240149c44ba3978e2c8c78e8efd242249043f88b9517564474aba8ba3178e2eacaba9111172a47c45918d191e3a55bc21e8f1324821fc470190051ef62f8ca718f0e9747355478893ea9b0f163489553759ade3b6c69f924104be4dd25e3cb23175231845e38d871e3a3bf45d18d85185645ac962920f17063464ab7843d1e262ffc78e92410fe247fc62b900517c63fd45db94e31af638e40d18f0f28ee10c4a4c943c97472c8c5d48c61178e361c6b78edb1a7e55bc21e8f131e3619cc78e8ba31b7e37046da916b241e3bc47938ec51a3232548888b232ade10f4789924125c24fc479a8f0f296e4efc3e14ba396462e0c920912f1b2249645e887f117462d545db4ba397462c8c6c8924124b22f445c1912f175231845e38d87222235bc76d8d3f1e3a3bf4ab7843d04be1fc496290c91c82026410482ff1af6412479a8dd7176a2ea4987944311963c748025443aade10f4a218f80976b2d5482d4ba396463644920925917a22ea46308bc71b0e44445c18b6f16da2dac68c8bff1ade3b6c69f956f087a3c4c78d86731e3a3bf412f87f1186230645d18bb5227245ec96291eb0d22403c9ee90d120ca4934845942b299638a44658e391c82026417f8f0f2092506c7c08d7b1e6a380464a953d083a03fc32b9102974749043f8920f261e45ac2fe8ba2a01f34647168d6f1db634fc92083cd182a30446048c071206283c83f907d073a43625dacbb517472ef48684d879706364470f8d6f1db634fc920825f0fe23d946c38ba31d5237047789259261e403c5e893ffa1a22ef48754bc79a32380c5d48b2317062ffc6b78edb1a7e55bc21e8f13248205a43f891ff25c22f1c6df953517d2502491d94771c923274a4c8e59001e2d647658d751a5a393c71c8bb7261e3bc475493ff1ec92f1e9208b2325c2374c68c8e0317522e0cab7843d0fe2315c5e38c9514164c34aae8f3522223d948a58ea9111a3bc49b4930f1fea54ba5e3cd191c062ea45918f1d2ade10f478992410fe23c9c67f8d57261e3d945f194e3178e44429ffd11127fe3c3aaaecc9518ae374c7018c6115064efc9a488e90f6e557268cd56f087a3c4c78d8d191f9e35bcaa492931de230d47488d851ae64ab48888d8d1e6a483c6c48d512516363c74e8edb1a7e49040b48ecd1af6090407f8f8716f6282c0bf921321823c3a5bdce9d2ade10f47898d192a924a4c778920f1d22363c61a8d851b124a2c6a88f1b1f9e35cc95691111b1a3cd47668d7b048203fc7c3930f16f6367492087f1204e55bc21e8f131a3255249498ef1241e3a4461a8d891aa24ab48888d8d1e6a4efc0cc5027a9d64aec7718e07204e3f749098be921a143065f494089f0f402c7c3880718a631049378199209d3b36ab7843d1e263c6c68c8fcf1ade55249498ef1186a3a446c28d73255a44446c68f351b124c3c9458edb1a7e49040b487f11d9a55bc21e8f131e3634647e7954925263bc461a8e911b0a35cc95691111b1a3cd46c4930f241e35449458d9d1d3a49043f890c11a3255bc21e8f132a924a4c7788c351d2236249458f1b1f9e36146b98a0b1c0e363c74e875f034e354c7ac891d1cad430677190271fba34e480594bf1506310c7c34ecda4264e0c770938d1d9a3c3c77189d91bfa430269cca3520b93a46ab7843d1e2635bc68c954925263bc461a92ad22223c6c7e78e9d1db634fc7488dab1b7e37046da92131ae63b8c69c8b951f663bac2b98a0b034e4f547ac891d295a3cd46ea8e56991f02048634d39aade10f47898f1b1a323f3c6b78edb1a7e3a446e08d7325263bc49078d511b56374c6da8ee325161d7c6df92131416))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7477e921122d635545e3cbc7241d510668c9535193632e46bd94191ade3b6c69f956f087a3c4c78d86731e3a49040b48c5328824c9c974835718715106a9a8c53197235ec9bc8d1919362d7c0f98e85209a37a4446926e9abf0d5c6af53799a3235bc60a8c1108e24de2a9ad41928e22ffc6b78edb1a7e3c748ff900b1cd6483c7938dbf2a69506668c8c951c0232e46bd8d6f182a3044a0c94411a3232540078ff126e6242c6cb537396b235d40078d19192a3804a388bff1ade3b6c69f956f087a3c4c92082d31862302c603900b265237445918a0b2a7a3d949b991111e1e3d8c79a84ff1b1a3e42a0ccd19192a380465c8d7b28e22ffc6b78edb1a7e3c7477e92112ade10f47898c31283232e46bd8d6f1db634fcab7843d1e260d5c6c18c551a3232547008ca104ee3e5c5ea92a912624d8a6c1d10f1b82360c6158d19192a38045eb876326264612615cf0f16e950668058dd122da3d946e08d831e1e2f5c994953d1d7e003ca0c83caa88350747e393798b1a4de27b0c3cb1eb2003ca0ccd19192a38045ff8c31283a3f1c2c691a6a6534ca4a388f1d1dfa31946358c16a65355bc21e8f131e3619cca38900b1f423c7477e921122164ca265cd4711a322ffc6b78edb1a7e3c7477e92112ade10f4789924112da30c49e08cb90d4250647b08d6f1db64f04a0c944124263aa47b2911118563c74ab7843d1e263c6c33992e9100e2c8c68c8e030d4234fc920896d05a6355c601905f27462f947c08f3520e21e1c7248ab91f723c3a7b0d10f22da35cc8b5900b1eca483c793900518063d845f294af1e1d510668c8c2b1936380c3508edb1ade4f047238e4d248225b448594411856242c68c8c9b1db635bc9e08d3f2ade10f47899241079a30247548f651a0a34c47248ab9274e3c3c7478015230951067708c5518062f94a208ddb1a32328476d87c31eb23a3c007833d283a3f1c8358d0f28655106a209070985751c478e900b1cd6483c8029471201637447b291111cd6483c68c8e030d423b6c6b793c11a7e3c74ab7843d1e2649044b682d317ca300c82f90711f02392455c80b71e1e3c9c2d18afd18563ee43e18f3526624e8c5914d059a3232548888e031ade3b6c69f956f087a3c4c37b89991e1e341479a54199ade3b6c69f9241079a30246038dbf016e42725e3d1d91b7e3c9a65ccd6f1db634fc92083cd1812301c6e08cb8aa7f2e1ca9f5471a8e236746c78d6f1e3a3bf45e38c81283242f476b8ef11d523d9468c8fef1c063b6c69f956f087a3c4c78d867324820f340b48c09180e40149c392ff1e1e4ba45eb8afd192a3a647ac891d001e4284a0e8e411ca641f2a38cf1d1dfa2f1c6409419217a3b5c92087f128e240145aa8b871fa12f3e9208bcf17a24962a38cd6f1e3a3bf45e38c81283242f476b8ef11d523d948888edb1a7e55bc21e924105a605a46058c0728e22ffc6b78f1d1dfa2f1c6409419217a3b5c7788ea91eca444468c8fef1c063b6c69f956f087a3c4c78d8673186239048608d6f1e3a3bf45e38c81283242f476b8fef1db634fc920816927fe2bf47938dbf25fe40129ffcbff1e3a3bf45e38c81283242f476b8fef1a323b6c920816923fe4ffc710891d1eb23b2c6158f272a6a2fa492894771c92327487f4e21a7fe39046b78f1d1dfa2f1c6409419217a3b5c7788ea91eca444468c8fef1c063b6c69f956f087a3c4c78d867324821d546068c091f4e413c79a8e210b5a41240238ec521362d2480250c19e1e1bdc2c9802509fe35ec8248f351baa43049748c951f8a36d47628047216e0e247838e85283a3f1c6c34fc59ade3c7477e8bc71902506485e8ed71de234647f78e031db634fcab7843d1e263c6c3399241079a1d546068c09180e42747298e5916b235d485b8e21008e3b1484d8b49200951c67c88f3528e23c7477e8bc71902506485e8ed71de23aa47b28d191fde380cab7843d1e2632549c38d051e1d51c67938dbf25fe4012682cbd715fa341474c53879e3a3bf45e38c81283242f476b92410fe22e1480250c19ade3b6c69f924102d2430297fcbe325fd30ae68c8c9517ae4a129ffce411ade3c7477e8bc71902506485e8ed71de23aa47b291111a323fbc7018edb1a7e55bc21e8f131e3619cc6df8db525d23b1464a8bd7250a3d6448e8fa7209e3cd402385ad209150665e394191b3a4904ab893f127fd2e8e541925aaae32de475d95032ae14ffeab7843d1e2644447878fef178e35bc78e956f087a3c4c78d86731db634fca0c8dbf25d22f5c68c8c951d323b5425d87c31cce2bf46ce8b83248244bc71787f1200a4b8473b8f3513b2429aa0ccbc723b2533478e941917c6401287fcd1923fe2ffca4c81651a5947666c891d9248150665c18fef178e3464ab7843d1e3a3bf492087f1194a2edc5ba8e39222250644498d7b25c2538c0d18f35260e43fca3b5419978e3c7477e8ca524821fc4a66941920093fbe5e38d6f1db634fc78e8efd2482097c3f8910f1b823fbc6c88b831b0a49645e88bf3194a17f49ff4fef978e443c78e8efd178e320485e8ed724821fc48028b8717c618cc8688fef0bfa4c5a9f3ced71de235bc76d8d3f1b823464ab7843d1e263c6c3398f1d24821d546068c091bf238047628f27129e4f9a5e3cbc7164634646508bff1e3a3bf4ab7843d248230c45d18c2b1c06) (q (ReplayFast.packedGroup 6 0x4222a38cc45214934662fe86f1261d54665f69518a8a736345c19452a7074e0c8055493a41e39aca498e032576413c2b992f09a7f380c7da4c7d97e2300c63e4edb98ae497283dd07b209d313e6278c592141313e7f88dcd189b313462790de9adf3b1494984691cd1399678d867328354bd68888f3525ea37247324e5b99fa340c72f8e5aa3ff47f47728cb51e413b3e1b98ecea2ff49045778f371a4e4d4472f517d8a6643ca93bcf1b0ce53a7e8b58e6b1d161d3ca804d0199f234047315385a48225b49c24f0199d21d3c80b539d97fe4e72966cbff25994fa65ff93e89b972ffc6e552af97fe4aba9cfd39f1e0151765ff945ca7834f04780549597fe5252a1acbff2869398e5ff8e629eef3ddc7804e5b9cb63c028a7cbff229d47d65ff91f497fb2ffc5fe519197fe46428ddcbff23753cde5ff8f36a2a32ffc8a8518197fe4602958d2b11e013f2e7e58f009a4f2ffc69353fb81224fea6e3cdbb17da48fa841c6e92106244484653b18d7e371c9d85451a8a214cc74f523198ae458aa23c609288d34f612092d0a5673c049598d3d1eda3d4a6a3d2410fe22c8c9078fb31cd6351c8b551239bb632548914f858cfa326c8c250d79e3e435c7c255398abe3f6a6acd24125c23cd4ab7843c9e032ffc3d48f009c6b38d496c8cbb22d134be69792e11e6a55bc21e4d2f97fe34ba5b5cdbd1b0a36445b78b6b1b863564a73953924622aac93b917f22f92ffe5ff91ff248235bc12f81691db634fc68c9471283251dc64e949926522ea4630910f1b7e408490794cd1f662f1c7358b2322d6402c6c28c53179e3b2491d8d7b1c9221ac9768d2c981705fca755021a6524084007932f16461edc5ff8d6f1de23aa47b2911123fe3464a0c94772932327476d8d3f2ade10f492082d31816301c62b93bf1e6a4e8c0088d8d220235ec7c88e4311ea3904a1f50219de255bc21e8f131e3619cc5ff8d6f1a3240846fc8ec51db634fc8878dbf23fe5064a3b9499193a3c749208755181a30249168e2b207229348025021a3fe2ffc68c941928ee526464e904ca21f47fc5ff8d19283251dca4c8c9d1e3a443c7938e0120425064a3b8f9f1a3238049948c9d1eb23afc9975021801e4132887d32918c247fc5ff8d19283251dca4c8c9d28e255bc21e8f131e3619cc9208755181a30249078fb31cd6402c8878bc722d640849948ba9299a483ca388e6b2016314c68c941928ee32747f8874f187140860078fb5283a48b46fc92131c563b142e79020978f4ca468c9471241e39ac8058ba9299a47fc5ff941928ee52647019334a21f4ca468c9471241e39ac8058ba9299a47fc5ff941928ee52646b78edb1a7e36ac6e0933522d54ca6a0c947728e235bc76d8d3f2ade10f47898f1b0ce63c74994910f1f3e2f1c80593631b7e37047938cbf241e45ac4038eb4a6c751c45e3900b26c6443c724932916462dbc5b68c2f185a47fc5ff8d19283251dca4c8c9d1c5a35bc76d8d3f182a304478e8efd2ade10f47899241079a302460c8c0723b2427483f91f1122a3bc486c8ea905123d945d38f0f175611bc88f948d25dd2f1ea0c9477221e3e7c9948b231ade3b6c69f8f1d1dfa39ac5e392faa21f4ca459191ff17fe3464a0c947729323274a388d6f1db634fc78e8efd221e4ca48ff8bff1a325064a3b9499193a42f499491ff17fe3464a0c9477293232742878c550e9e438c8198d2ca17b4474765874f1a59443e8058e6b25f6483c8ec8dab1b7e3c9c740cebf1cde50729b1d3291a325064a3b8c9d099619f49b183351d023e5a994cf1d1dfa3204994910f217a49445ff8f1d1dfa320488790bd1dae4ca48ff8d19283251dca4c8c9d10d64f9c19a8d2d1cce3464a0c9477193a47fc5ff9499066a34b476b8d6f1db634fc78e8dbf16fa2f7c8024e679f3e3c9a928d36924a24f9c19a525197fe3b5c7788ea91eca47fc68c941928ee526464e956f087a3c4c78e93631e1e49447938f9f0e9e34b29b1d1ff17fe3464a0c9477293232742658d2d107a25049b153e797fe3c7477e8c81221e42f48ff8d19283251dca4c8c9d1f124d848268e5927ce4bba887d32917fe35bc78e8efd23fe3464a0c94772932327476d8d3f2ade10f47898f1b0ce649040b49571221e55c499491ff17fe3464a0c94772932327478e956f087a3c4c72c800f0f6e3d647338fdf23fe2ffc68c941928ee526464e8e590f6e399c0078ecb2ae24ca46b78edb1a7e55bc21e8f131e3619cc78e924102d221ac74b8d2d1e1e3e7c974938d20093f7e9b48fdf23fe2ffc68c941928ee526464e8e5916b235d470191111ade3b6c69f956f087a4904169836d1f4e31e27efcf0f24a23c9c7cf93a6a21f443c6e08d8523b22f3c8f88ca51de23f7c78784cb1f7a39549ba4fbd9af63ef468c941928ee32747008f9f0ec63d8490e4fbda5d248ec7de8e491d8a34b46fc901d066949466b78edb1a7e36fc92083cd1812301c41c86f720fd50666b78edb1a7e55bc21e8f131e3619cc78e924102d250649288cb9288254d4a0c8d6f1db634fcab7843d1e263c6c3398f1d248205a49938f2725d2483c8f88b23100e45ac6e091d8997332e46bd93791a3254d464d8b2326e639640078ff11b2d49469748dbf17d602dc9285373a6e65104a0c8d6f1db634fc78e8dc1253a47648a45373a88250646b78edb1a7e) (ReplayFast.packedGroup 6 0x2d5417b8d1b2a063a048058c9b1c1a31547b295711f1a2f945ef8cff1bb609dc7008bd518863ab486f92a725523bba68dd1451d523bc49878d1b26ee30c465e8bfd1fc6102c936914d1c82209c81c8e471d6a3ff49b4535fa55a539c7d98ea91de1365665b8c9b18aa376c13b8e0117aa24c462190df0f762d7c9548eed1f813716a66902117522dd46c295031d02402c7b28f8d1b8637146ca8d991d524ab47788c9b261e4d7c5e395031d02402c62a8f652ae23e3413b8e0117aa38940d38ee30b9e42629afccff20863b8c7f18df9186240e465e4e479936391c1ab935f161e47fa81cccb71cc640e4a1b943525993a067408f651d1233fc6ed91cf18ae3834ab88dd316f22f3cab88f651d1233fc50591cf1ba6315c5d48a3503463adc7038a0b1ba6376c9868c95260e32547038dd318ae3184446934924de3c5c474922aa60f47f49539231260d3ade9568ea91de24c3ca8c8ee3034e53ac48e81991eb249bc75b888d193251fa5bccb79255a3254645927124de01448b14c8b9c0e282c9834b7998b631847c68b751eca2e2ca748fb31d523bc2983c1990f86395c62392989d13316c9208cb716ea540c70f92e1239e315c5d48f8d17c63d945c58ea91d023bc46e9930f29c638ec7dd8bb726d24ab471c956f197a223421e9435260e3a228e7cb751eca473c67f8b7916ea3d9464591f11d523bc25bcd2ad1d023aa477891f1233e2de49b451cf9d02381c5ba8f651d02473c64892ad191647c47548ef0a39f49048e78ddb16ea3d9489f95751f1a2f8c5c58d91179a45145ee918716ea3d9464591f11d523bc28c3d2ad1942325434d902f230d322e76e9240a39f3d947c68ee3239e49045ba8b8b1eca44fc6c88f8d17c63b8c7408c8b179a451417b8bdd2ae2282c6ed95750ae6328464a902f123a395c6c7912ea39f4ab4734846923e23aa47784bcda482316c65b8b752ae23d947408a0b1bb655d42b98f8d17c62e2c5e68bcb1d523bc48f88d89233e44bc76e8b55255a416c6508c951c3a147c8e78c951942376c674902f22c6003c3e18e59243a2c3c15292d8a39f47fc826800f0f6e0efc7ac91db1dda48748e78fc0a3ff4bb465b8e5320e63ccc953943523f93a069208f8d16ea3d946b98ed91d523bc2645cf8d1eca32449568e6908d247c47548ef09923316c92092ed16ea55c450595750ae6108c0c28c9119162e2c7c68be31b223d9489f8ea91de247c46c4919f1e3a4b848978b5505ee416c8a2851f1d0232dcab88a0b030a32448ff8423030a3dfc983956f087947fe8ff8ee529324d8c9c74e819d0232dc9768da71ca650d4839947e9b4f4bb465b8f37209a003c3db8b591eb235d490e8da71c9249d49dd8e63254e303c8fe94511cbd3a067998ee720e639247298e809abf32dc40383571bb6325c7038d5f1fb61eec5af893122c633b47e04f8d9eca54ba97cd2411b862fbc97c547fa54e47f29b7cbe128b209ec9b74da79bd6369a965cde5259550fe65b8e5b287e3c82654d4cd20854a9e9538d0319513ad68c88793212951665e79458a2e7201c8b94ca9996e3ccc6548e5f1e6d4b3665b92cd27d24a9c04c91fca59b32dc9668cbca6df26a49b75235979e48d491e8dbb197e47f41cc860b25613aeea668cb726ee36fc65e9369067e349a5bacb2316e92de65bc8ebb1d6a51fc6ae8e031f1a490462d94cd171a3aec5bc800f16b20efc6e68d751646342c6c48f65269a37448058be9225e4b847178b5520b638747c5952f0ae631fca4e90431eaa3b8c34d8bd32346051469585f904823c127c6cd0b24822e347c68d891f4a0bdc8974eb59eca37427d2cc5b2482533465b92ed17123d946e8900b17d236445f991451b1244bc5aa905b1f1654bc821851f00823b8c85d869b244e394c83993e89a1732dc701880718aa326c6af81f31d0a4d4c7e3858d1862342a60ed1fd197f32dc6938cbf196e349c60e8fa5273d32fe7bb8cfd1e412e6e5cd8ba125294d8e64c83a119da376c19a863f1daa48746f28deb235e2c0c794519fa4822e0c5658d89233d3e7e6ed902ea07332dc64e9499286d36866798e031ba6315c630880725be326c7bacf751ff6465c7cb90df26371a0c620931aa32f1eec00a91971aea53ac91551c198b649045c58d91173e402c8e08be9225e2edc6d0860123ea49aa647ce1b191d48b665b8d271c32386c9cf8eef1f4b340c7904e3daade10f47898f1b0ce63de480250c79a5a316c8888e8b1c062a0c6eb8c5724ba3d748e38ba3277e066472781911e8e431c2359501201602041208e410f6e38f45d4930f2ade3b9421e9049112628d42758fa5211a538c7298bdb2099302662d8bf103462eda606d2411646004471793f322223c4c79a8f0f1c2a4faa5d1cc571bae2e8a9f5d241241e39ac98791f11bae2a0ca52918327d6402a967d2cf248148c6706927119d248c2a07cd8d281d3c768899240a0ab384c3ca9054a87f3cdc7c8cd011cbd44fe5f9913ea2033194631915e980f49046e88d731a12402a976c96d248134b653892409af70b4c9204ec989a649025e7caef24812f1e3aa9240a99b05a4920502184be490262dc7f12481316662c8c5b2169443e19f90b6a653483c6798e6b1872402aaaccf891cb150de2328c57209a50dcaac87b6a86f33bc62b8465286d51de702868b209950666e08099020a))) (q (ReplayFast.packedGroup 6 0x4fcc78753479b0a2f9c9a38b6aaa1f483c8b58fb31cd633cc591900b1a8e543c8dc8f64a0db483c735900b19e62c8c8b58d1919c62d5482e506fa0de33e483650f79b7e36ec7b2532d9c023274674932d290e43dc3e18cd92435424e49785db2122424c4528f829e533b3c79454cda99a31ac63490c2a99b305c6328c63218553f662a94fc9d83384c7604ebd99e62c8c75e8f1d261d420e6c28dc108de3f8a994d20f1cd6402c62a93289f4736347d14cb78ce63de477e540d9b6e50327d1c4b11f45521e24d8ce9202e43dc3418ad5290e45a2996cecb265931de5c18a0f20c9469e7e39477234d339664e83a119ca53443e18f591daa31f40078335245e43dc68f8c7722d14bd67038dfd283531f60c6809b22d140ae449935aa5d7402ca739294a27f370c7e7913ea7433bf480293a1182e4bac5c381a320554e0e152921a979f083449c943ea83348448b694e728162a2494a52cfa59e3e32810d021283154665e79518a8a7514c9204c5b98b64e0a976d2ed18f935ee7c68d7b25e945fe65b917e9a5b34b484150699a5a41a26e3cbcf1b8d435e8888d7b21ad35666ac91109da335ec7684bb9979e2ee297fd4cd25fd53a662d94e8a07b2f3c81e553f98b654faa23cd7b288d2e1662d8b84a477533491d53fba7f649029bbd4cd26ed34e662d8d3896ef4bb45bb532b979e4caa9c4d3892481412682491109c77316c71d5351979e4d4295ecbcf257942ce8599240a73b32dc9ce53b7a76e49029d1cd7b274555ae976956aa64f53349935113a2264902aa0ccb72a814fa665b93e8aa1732dca85528fa99a4a3a76ecedd2481526665b9498a08f411c92051b9a3724902aa2cbcf2a8948a665b9228a0bf4bb482f5075a5da41d280acbcf20294e36a66938ca69b4d34920553d996e54f2a3ccc5b28f1546e5e7951aaa13316ca84551f98b6547a788cc5b1e21538e62d94e2a93b316ca4e4e77a222316c73b4dcb9b964902a0bcc5b282d3b6676c924099c7342492054e1a9c249027bdd1111ef64902a7acbcf29e93dbe62d8f6ea7fb53349fe54bba9764902a04d4cd28114abe65b92aea7e34fc492053f3a7e649025c9cc5b1725517665b945ca92b32dca4a5435996e50d29c9cbcf27254d6e62d935aa8cf519c92053aba7564902a03d4072481356e65b8d5aa7df40849f7540b979e502a9dcd3b924812f2e5e58ce302be0b5c5b8530ba99a4c2a980d4cd2601398e65b8e629fa3316c7e85043a99a410a897d12f24814b869709240a5cb4b949204f359e6a44426a2cbcf1a8940365e7900ca25332dc894512b996e44aa8d3ccb7234d45a665b9168a24f32dc8934fc1996e3f028b3ccb722cd477665b91dc998f32dc6634f819f024442787cf0f1f193cde65b8f369fc740847f15145a28a4902693ccb71a4d40ae62d8fd09feb316c7fa4bb798b62eda81ad2ed20694066a6690189d933b248154fa39af63e8a875d02121d5494ea669252a47f2f3c91f523d979e48f2868cc5b21a130dea66923aa46f2f3c91b4f8f9af63e3a846cd2d2119422e810908aa113408484450879a5a421a839d2ed20e541c69769070a0cb316c8325063a5da418a830cc5b20c1417662d905ca0b7316c82d4bff996e2ffc61b89229d7b316c75e53d1979e45cc9e84b9b97362e926fac91d0f8242846fa8cd0a76332dc9208e5122fe340401493b0a49349c4924520d9b0a36249064ce7996e337c6738d5a9dcf4bb48388c271dcd3a063ca8e309ecb3f3c67f55039dba4902ab8ccb70d5a1e546634fb798b63eda888d1111f1b3e34ab895031eca3a048058c5518f6201c7ba92ad25be3dd49568f651f1a2f7c6db8d73296651649b48f8d1eca35cc63d95752a063a04805957106ae2234a808dfd19523b8a96fcbe119fe376c64b92df0f762d7c00a927b1aea3a3c7f58931034e311c77192cb1b5e3bb46af936e9ae753347c68f651ae6490465b8c7b16ea55c42b995031d02402c2878bab1f1a3dd4956880718aa3d9465e8ea91de24c3c859936906ae43943dd80151aea3ac419f917f16424df26b9d0431dc545ce65b92af114e3cca9b7ccb7179e3cc496c92af26de48fa96fd5712a063a048058c7b100e315461c90df0d0628442878c412aea38346e9926f24b606648178de71cad3dd6ab895031d02402c63d880718aa326c7018cf12aea374c96f8f7499e332dc64d880718aa143c678917321be50b449087bb284a337c6ad4c7ba99a49045ba95031d02402c7b28b8b2ae236445b78b6d1f1a31ec6b98d8527e64d7caba913f1756143c6ca8b751eca35cc9af957517562dbc5b68f8d18f644cc5e78f8d17c22dd4ab895031d02402c7b28d7326be55d42878bab1b0a31545c58ddb192e09dc86f8b5f284a4ecc65b8e631d52308ca8b53b3a7663bb47548de51de23fb499181a71ee14ece65b9241179e315464b850f04ee437c7f886571bb650943dd8d731b722eac6ad8f211d523bc48f8932321664ecc91f91fd1c86394c1ab917ca26733fc8998bfd226d36569568ca11936365467f90431b7a46dc9bb8ee3002239246fc869b2ade2ff47fd843d24da44dc8a6800f27f636b47f8908517f63b929afcf651f1a31849af924116ea2e2c8db9241299a40849768b751eca3e34ab895031d02402c7068d9519fe410c7718df91b7a371464d8ba927e636145c58d9116de) (q (ReplayFast.packedGroup 6 0x3ecc6798b2317163c6c339920f1cd64d6ca2d910d25e2315c7068fb31e3619cc9078cf3164652fc8b58d8527e63c3c9e68dfb1c1232fc81085cf1d8a3b8c770950f1f9d4d6e8058893146a4d6c7709293208e4b948b58dd3237250fc72083991a594f362af8c9704ee376c9e68c45188648843e183cb1daa49c477684bb22c633b43b3936d1f814f362af8c9704ee376c82293cd16be07cc95489311dda331aa5fcc9704ee315c7038dd3297e311c62192a2a21b376c8868cf316462dbc9078e6b18c247c48cf93fb201645ac98f8c970a1e315495c8e0721be4a943dd8b5f284a37b47768d5aaa83376c5af8eed2a81441678e92e11e1e276479a52139dc233cc5918c6123e2381c78e8f7b1e1d46e66798a0b1c0e5464762875f034e42d448e8f592442487c64c8e49254e2f3c976550fa41e45aca8794e71f65516ea2d91b92426441472091b919e62c8ca2d8c6123e236249078eb119e62c8ca2d8c6123e236248828cf316464d349708f0f13b23cd4ab7843c9d6345ac6de908b01224da2909d21325264da46798b2318c242cc8f8510599e6516c8828f0f1646318488991f0a20b516c88291b90abe33cc33e850f164631848f88d891712483c8978e2f17ea00546ba8f451d623ffc852916b19a64fec96c5105a41e39ac80591b919e62c8ca2d8c6123e2467c9b451b999e62c8ca2d8c6123e236249078e6b23724d34787910519e62c8ca2d8c6123e2362478d8dfd1f9e33fc9a68f0f23722e249078e6b02fe237463f891d03323fc479c915d1cf6350c988900b18164b8489794bb1e6a38bc87b843d214e2ec49595105a2d6538480592e10a1e19f462a8bf5220a1eec5af919b1cf64c4479a956f087937f6a2d8c6123e246e46798b23241e39ac6fe900b2646444c787532398aa33cc2878c6123e22eac33e8bf5220a1eec5af8015233639ec6ba931118fe4c8ca038f352ade10f26feccf31646516c6308edd23e146e66798b2313da3c74787550fa41e45ac6798b2318c247c46c48b89175636e49918be118464034a1f545ba41e39aca2d900b181633cc591950f1f663c6ca718f0f237237f47d9920f1cd6516c8058c0b237204f47db950f19e62c8ca718f0f02fe2e4c6e38b831c464bc478d92c12a3653a46cf8dab1b3a43dc71c81ff2a424aec86b891d1e7253026fecfcf19fe410c7718dfd1ef655bc21e51b999e63ecc9078e6b28b6402c5918f1b23723f3ca974dc7a41e39aca2d900b18163ecc6e3950f241e39ac7d9945b2016302c724940919e647049098f1b0ce64a4ca8c8ec51bfa4bc40bf8ebb241e39aca2d900b2a1e4bc47d98cf307f21ab48df92d918b6224c909929317da45cc7fa8fb69d77548475d91fd192632fa6e3d4e31e1d47066798b23241e39ac8e04c0b97da2fa46054c93a1ee483c735900b192613cc6e3900d005250fa75dd20f1cd6516c8058fb318b6224c909929317da48d45e18fb69feb2f0c91e54099e363ecca2d8e49281243dc978950f241e39ac8058be319e62c8c5c1951f1fea2edc7e78e3919fe3aec65e93692936517469352bb9f66483c735945b201633cc5918b8325e2543c0bf952125761cd465f8e3b23f950269078e6b20162f8ca8d8c939f9e30dc67f4ddd9bba33b4649545ba8b6543c9788cf32812379c705918519e64bc4a8794091c16314c6e98b232ade10f47c792fd1da249ba7c7d45b2a1e50247058cf325e2379c7c7956f087a201c6298dd316be54045ed90e51f0253bc9538dc8a30b3c3c8c2956f087946168a08f8f100e314c5918f35002246142af8f8f100e314c6e9927125fa49bc6b5888d09ea0dcc5ed9347270a3e0409b830d21ca1eec00a8e87233a3d1487890ef20a6333c68e9232a30b2d7c0cc8bf5230a43946208bdb1f024c6482793851c824a9c79991fd0a7a503a9c2c9af270a417c1ce93c1183943963c3830d21c937267778c3128e332cc7ca54ef843a4e1482f839d1a4e32f2a80cc531c1a3e5ca7e8a11205e496a7c7c8071f1d5026a2d950f25e25024a8792f119e6201c6e9950125e2543c6298cf3100e53bcab7843d1e6a33cc5918d8d26995406787855f0e6a5404850837328e15026a048f0f1b9255bc21e4dc99c4633cc591920f1b923a7c2328ed09b9350246798b231b92201c6298dd319de119497e9501291643140cc85c70a7e0d5c72b906f15f2499c70c908e9b933b44a8083570f0e4d1c7c0905f27824da27c7cd67193e48c45af544797ca4e12768ce43111a2a0c79a8ed11b1a32fc7bb944723f950266798dd31646157c8a095011c8611941b994091c8255bc21e8f351b1a00447d18f8f1b923ddaa04c55f100e4284a38c91d1fe23ce4a388bf4a8b733cca87880725e23ecc78d86731ef22c8ca2d8f0f2a5e355c7e78db717ce2ee497094092ade32f421e8d27255e3cd47058d3d26d1302e9499212a8b74bc47d986731ef254bc6ab8fcf1b6e2f9c5dc8e5328b6302c64f8f64981736dc5f38bb91ca6516c7708cf3100e314c6e98e0d230a00549548d7518163b1410c94591dc93d968b98b6ba3fa2f3c9535347a54e3ccc8fe8d2728ce398aa87cfb3241e3c6c3398f7922d6543c909929329ce355aa87d2f11e36543c6298cf31646483c8b58d851f6636f47f18e41268e3f3ca978bdf16d619f42af8b8b1ab252ec5418dd7218a12ea5b5ccf31646) (ReplayFast.packedGroup 6 0x2fd40cc83891d0a41349f493bf2ade10f49d18f3499e34d6c5f88cf319e23fec6798bf1100e4d6c64d8e031ba6314c86f931b187133c667892f09ff733cc5f8880726b6326c70181f31d0a4e947fd8d8525e2374c8cb4d85a6b62fc46788cf298c32fc45fa935b18c236148fe92a7266a07cc63e8e851a7d4cd66308d8517ea47f49538cf326b6326c6734d8599e62fc49ad8e031b0a4cd467892f098c33184ab7843c98c33c4c5f8920f1cd6402c63092f11ba63ecc9ad8cf316464414787945329c63cd45ed8f8d1c36315c5418ee51b0a4e027c6d0c71f193e8e0088fa2a20b2fc46798c6125e22c8c8a092e11e6931866798b2326b62fc47018bf518c215cc8f88f1d25c255bc21e8f13220a3cd47878dd502fe42dc48e81991e72457473d931123fa3b94953894126892fc66798b2317e24bc45d59389241e45ac5fa8cf31646379c9538f9717e247c490793fb22d53e5e7cb867d259e3c4cab7843c9bcf2fc48f8920f22d64fec9608f53087a3c4c907916b17ea33cc59191fd1bce2fd49ad8d7b27d22fc49788cf31a4e387c2a1867d01ca3a826f3cf331f2e19f49674d7b99e62fc4978935b19362fd46bd92a71bce483c8b58dc10132422a6f3cde719cf31543a78c389bcf4d6c64d8ca10f762d7c0f98c7d1d0a359482689211bce49c46738c5522c53e5e6798bf125e2143c9ad8c9b241e45ac7cb87bb03e63a1463e8d65209a2484a164f9796463e5c9aa84cb1e3e3c549674c7d96be4d6c5878c7d19764b626bdd20f22d62fc48f88d7b27f647f26bdd2c11ea610f46c28f1317e24bc49ad91f119e62c8c70f867d01ca3a842188e411af550b66f38ce72859387e907916b19e62c8c9f98f0e9b0b2fd45c1935a97e3483c8b58e6b17524c3c5f88ba9261e33cc591920f22d6361470f8d1919c63c448368bbd25c24fcc8758dc11c5e33cc5918ba9261e3c449ad92b31f1a49046798b231a122ea4606956f087938be21e8f131e1e33cc717935b245a30347c6522d9e6a48b49f58f8c97e3402c5f89083294a2fd49ad92a729323c8465d8f6ca94b52946798b231b0a37047f1508399e62c8c5d4930f17e2420c6048fb509963c3c789956f08793ed6629935b193633cc61c8b5f03e63a147da8de7246130266798b2317524c3c6e08d8517ea4a9ca528fe297072c3ca1a8f32a94b4b047a9843d1e2633cc5918ba9261e420c787935b05fe026479a91fd01fe52925f8cc5326b6326c5fa8cf327d22fc45fa935b18a6326c6798b231bce38149598d27087a3ccc7898b8326b6326c9188b5e970730e426592ce97e33ed40078ff118722fc4953855f25823d4c21e8f1319e64b3c5914bf1a6b6326c6798c391646132c9678f132ade10f25faccf31646483c7358bf520162fc45d4930f170630225f8d20f1cd62fd48058bf119e62c8c5c1956f087a3c4c9ad8d9116da47c45f98c031d7a5384787916b1c063dec8fa926a97eb4d6cab7843d1e2633cc591920f17ea47c46d08bf523e24c3c62a8cf326b6328464d920f2ade10f45918f8516be07cc95493bf1d0a3cd49378ee527464f0470294771f8e34bc88853c18a7a1a849e093b720d23ddc08892fd22d5368678793f31b4245aa937c1f31d0a2d7c62a8c9b194222349378de91be23ed4776945a9c6b381492794771f8e38d25facc5526b6326cab7843d1e2632846798b23241e2e547d9850f19e245ac9f993fb1e1e19f45fa87bb16be0054954919b1cf63d147db93111dc93ede9708f34a8b716342389168a11733cc5918d8521163f8c048930ea6b74d6c789956f08793b6e4468edaa143374c705873521414d6e9ad945b241e39ac6798b231f6e45ac9f98f0f0af637946798b23241e3edc8b593f31e1e4d6c88691fd13da516c78d8e6b18c2315c6a38e0d19e615ec64b90fb2a162d7a6a3d00b1a8e54ba6f2d1f129c2402c64b8c5527ca2d7c00a950b1d1e379475f802d1ddd4436a2d8cf31646483c7db916b27e63c3c2bd8d8525824d6c7a98f1b0ce639ac8868fb325e204147068c571bd633cc59190212a5d37ae805855f279a37a46f58dab1bf6422421e8e41166e04448248f3511860b8c54190a51e72460a844d0890b9e3b8c7628fcf29ce3b82a97d0471f9e54ba7dbd2c126b63d4c21e945b1bb63c6c339920f1cd633cc5918a0b1f6e516c6798a0b1c0e4b049ad8f53087a483c7358b231b2e402c69e920f1cd6516c6cb900b19e6282c70392c126b63d4c21e8b232a424bc48f892131dba4a4a69ecf0f28a63c7479a8d3d23e13ede8fe910d1f664bc4a5f900b2042224c770929317da54647db8f6f2a123b1470e8bc31e1e3e043af81a7247a04dc8b9911b193248c29add45b241e39ac6798b2326b64fc46798b231b1233cc5918f1b241e39ac76c945b19e615ec9ad89ed1c3e325c994953912623db2a9ccc55192e54e46f295409db3402c76c90471f9e54ba6c4d3f31e1d4fc68b58e071416365c8058b8327e2548497891f10ae63624aa5912f123a0664ab780111e72457473d843d26223cd29f8cf0f19e62c8c9078e6b1b2e402c78e8ebd27e247c49538d8f1c1a315c4468c9919d23e7c92d4d9799e6282c7038ddb06ae325c62a8d971fb61eec5af8015188e49ec6ba92cb1dda357aa85cc970af6376c776950aa04333cc5918b8b233e28d4815930ea6b74da4a2d910d25e2)))) (q (q (ReplayFast.packedGroup 6 0x3de477e8c8126d24d4c98b8357001e1edc742805119de3fc48e989e721e651148b44d6fa6b640d43398c951ef2481ca0b8c5b241e3c3aa66c9a31d4939be9d38e6f1a7d32069f98a8f190133ce62a8e05194233cc7028ca11d824d4a679ccf326a533c67898cf097eb3c4c5fa52779e2649dc97d4b6f96de53329d0d3a125813bc67788f131add39969608f131cc94906ab78cd72481506ea0d92c09ad33c4c6b44dcf9b9e4b02935d05124d5523eab7948eaa933c4caa452939e264a4c7785545aa8a4b02948cf13252139deab78e76a63f2dbc98f5287a0a24a1a940d05125013cd6ab78f349cdb2dbc73650359e263c6a89acb6f20a244d2793cf2725813e06ab78f809e1f3c4c7875481a0a22dbca404ec59d8a3bc2802d005258144de8288b6f226d511e7898f1b0ce63de4960956f1052300c8028be5288e40d48388f81197a2ff43c38f3722a2397c1f8936926a64c5c4e68e8500a2279c8794eed9e263c6c3398f79282f4b045b790511dfa40145f18b8529024f0e78e94e31949481e77e920721a34b045b79051200a2f8c77e8b8726b64344a0b93c29d4b376c3b18c550abe3a9490e87c307963b549248e811dda464c25d905322ce488e4df922298933c4c9608f1b0ce63de47934d039e6633047ca52078de2481a96cd2d923fa32ec7904cfd99fa340c9cf4c839eda3bba679c00f19e61eda62dcf131e3619cc62d8c829d8333b4760520f9346376c7028ca11d321cd457e87c31eb23d24907891d001e31249278c5119be33bc7088ced19be2bf47039167036648e2708c7c31d3206cc4d192d91e62398ca338d2698b73de477e5021a042316c8f88e112042316c8f88d571c924b04789956f1c0a2eac5918f1b0ce630c47bc900522263c3c7c28f13164638147138f1b0ce63a0461d86471ab13e162ed8f850c8e35627c2d0911c2a4b8479a4e119c223c4c702911f23ce447478d86731dfe2c8c7c28fe89c23349c65e4fe9aade3c4c7248fab20162f7c9708f351c2a42443238f0f29c6444a7c2cf1318aa326c6508ff125063e1467391db1e1e125c8cf4fab9e264b0478d86731f55330679b8d031982397a61dd16718761f048488fe91c22187c8b44c3ba5823a048b383231c0a3ce47f991f3000e30ec8d4941b0d363fea889d05116de444c8dd9134999338546644ff3a1223fa47088e1322d2187c8ee51f19aae525465e4c5ba042392462d8c951c023afc7ac8f531aae525465e4dab8af604dc2d19052a4931d9c92450219e264b0478d8673204236ac8f88f79200936ae78992c11e3619cc7d5956f1e262c8c8108c2f185a3c6c3398dab20422f7c7f98e5327d22e64a1a4ff39e263c6c3398ff31ef23bf26d5d1611b56066497093771e6a36746de8f79269a3bf478792ef02fe3e9a8f8cf1316463c6c3398bdf29263c3c8f88f1316462f7ca498f0f0cfa326c9f28b5f03e63a146b28e5327d22e6471a8d569acb4b047138d650d36535a8f8d11d1fe23e12a49d34d1b3a48ea7d5cf7920093fce78992c11646389c78d86731fe636ac78794d70d36489c34d8d57082630c45ac8fab0f6e003c74091dd1ff722dc03990ca97d72fac60191449fe74d348898d9d25f63fcc91d4dab9b564dda6abcd27197940869608f131e3619cc62d90211ca64fa47bc900517ca2e64a1a5021992a507400787b71eb2534461892291a4e32f2a1accbd286a4da27a9c00f28394e5e6ed8ced167a4e5c75f8bf1a4921f0a62dcf1325823c6c3398f791e4d2e7e8898d5499cb380467253ef8f2a4fba5b7cf1316dd41468288f139e2655beab7843c9dd731541ab8c38972b539c80f940a98ef13cc63b50e598aa43928b5cd7d002931de2348ca4a40f17f46524b9da422442c5ce94cd19062f8c5c38a35205631dc9035317994231549a9902f001d2ede9a087b7209941965ce92112216419262ed10118a231748b05065a99a068c5c39065176e4c5a80fca89194941863199060a40f407c90353ef9c2633b4370854327e94aae453956a972f08349db53178de23292754cea91de12dbe5b78f1b0ce52dbe5ce8f791df92e765ce8b6f172e4c5a828d2ab20a12e6660186a120e1407e9fd93169c37386c80f4c81a422442c5918c81173252049fd9317020a4fba641d211190645b48b58b951dd63cf25cccb99173e4c5a987c1bd24a5300649c8d44a0c708346009062a8a3328494191db030a108ca28519fa54e3bba66ad21d19aa488288fcc2d185e447a678d277242131866dc8a8920192fd678d86731ef23bf4908535ba2164d6c7bc86732ade10f47898f1aa6b73bf49085277a4ee3bf285aceff2015312662c9119223e31246e990b4a47328443b392389cd7268c3078d271e65483e57e8e991e973d2c8f95239a4724872679ceed23b93bc677892c1a58233cc9078b231cd64d6c5fa8c6119e2402c8cf930f18b62fc464e8c95254e3d4c810843d1aae3c4c93b4bf1a6b62fc46798b2318c2483c7358cf12016467c98788931ff6524c7fd8bf126b6380c6798b2318c2483c7358cf12016467c8f88dd3261e224c61d90b71c8228d469c8bc52119524ea498e41146a42345e2905ca4ef49dc7bc508da6b62fc46798b2318c2483c7358cf12016467c8f88c571ba64c3c449908d210e394c72193809ff74d6c5f88e0319e62c8c630920f1cd633c4805919f23e2) (q (ReplayFast.packedGroup 6 0x4646799891725b242cc93b947920153b267998cc11f29468682f8f8116462e2c6c892f918062f845d58821234204dc78788291d9241cc21b89bb17fa464491b9151226e367c35f91569dbb300c72489a320e220a47875419a832402c76e90471aa93a6e81a86731ef23c9a837ce9b20dd33ce810903519e63aa46248fcf17da403481a90211d523f3c65e8cc1173639244d18a4504223c3c7ca8f3717de300c41490711dce4ee25cdd495206a19cc65e8f791dfa382464b90211d523f3c5cd90350ce63de477e8c971bb631549d38f371b7245d4a058c0127714e9e62d93a70f863d6474792710f82332479a8b971cc6383c9714b9b9736316c48593a71eb23a3c7a4891d002a3132806cd2719fa40347248ee927363182806d0350ce63de477e8d271892325c8068f33247e3b5419a8f00a47f31249d38c5b17365252806d0350ce63de477e8c97201a316c703890b274e3d647478f49123a0054626500d97de36e480f900d25f648fa80fc98f203d313662692b522312e6e8ba8b9aa77308347c852ab97de4aaa5cdcb9b17c236e4a73940b201a32949dc93fb206e46043485175a9ce407a5f6d035204233cc7548fcf18923bfc5f691751a4e33f49b08e491dd23ccc60181a325da3b9c97d5361a06a19cc8ba8f791a4e40846798c4926c252528baccf3189245d4a4a4effa6b640d4339900b1dfe3e84a135175a6b640d48108ea91f9e19cc8ba89a31e1e53e47bc8efca2eb38249ad90351d523f3c339917519823de477e8b6f1de253e4a818f0f034628d48c58e091c624fbc31f91fd26d64a9a8c5d18b19324dac19a863f1daa459c2d4921aa3173bf47ca92a723fa150c8c587c11efa534c8685175a06a19cc7bc9360a16b4d6c81a867317162e1c8ba90b4a6c34d6c81a8ea91f9e3bf45b794f91e1e540c0d18f3319324dac19a8ed526c23a649038c5aaa072e1c5f094e9194a540c2349061290153e65b7829f170a2e1ca7494812a33540c6524ef1a06a3aa47e7867316de3b147789519194933ce6798d5729f209dc64b8e09197a330486f8ebf19aa2cf45ff54f9a06a19cc7bc8f26a1bf09dc64b8c55185e30b43e18e8f22c2005428790de99e733cc6ab521199e2408494992112016411ca818d549bab33240aa8dd529f2001a88ed0350ce63de477e911d182e534c7ac8e6917f23b1272dc9391cb533ce8108cf3223e308c787511fa23e291459e8c82a23f2c8c81a8673223e514c9498cbd1982304c2b98ff9141638245918cb31c26424c6768e131e52386c7318f351f46390483d9090a1271f0c2ed921f212233240d38e411e6a424c7d18d009ff32ffc5058bab1c122c8c7fc91bb1eb244d48598ee5067e37d2a29cb2319e2483288fd11f1dfe4d9c8f3900b241a3324a298f34984740d43398c231c12331c4d18e091756312c9fa8735197a33047a593c89897268c2bd8e09164640d46258b231d023bbc99e9293197a33048b38ea323764a9c89a9043206a19cc7bc8efd179e5062625c7c3068a18fc2ed921f26d6069c62591f30c8e150c79a8011180e4f447e74cc7a23a447c7ac90551f92331c6608cbc98473de480253c9a2ce06642ed93c89e9715ec7fc83231e954f4681a86731ef23b1477e901526564f445e791fc9713417c7c053c9941615cc9e44c619e663c3c601882917de3b9c83892fb841a4ac29e8d2a71dde384c848854323fa42cc9e892c4a41b4fcc78e8d54a4232f8481a86731ef23bf4908920d22da4bec6308b8918464ac2821d503201533ce81a86731ef23c9a72dc20d1cb54f26705873513464f229facced1c26382c39a879527e9408699f8d5723e24d6c81094951c0a33cc6509043193636f472492531a7e313c0078ec11e1e3b2c77784972129494e9ad94951b7a39247028c9b18b6488c9fe8f0f2902356470a86472122001c7c4904ca0874d6c81094951c0a33cc81a867320864d6c810949519e638cc929930f206a19cc5f48f791dfa2dba987cc5b26b652549298e331c0a389c81a86731ef23bf45b78b87261e3bfca4e8e771f0235f464e93a10e6a39247f492e10f82176c79a8f391c2a3754a44862b29854e869d08f33254e3304a388eee9afb4d6c77e8b6f206a19cc77f9495293a39247028ca11cb2003c5ac8ec11d9635f4777948f1b31410e78790431d8a3de49138efd282e305a6decc9b1b7a524c62d8c4f1e1d36667f493a1254d4c3e702922728354fd637093f4a4a74d6c5ef8bc9206a19cc7bc8efd16de2e1c61b9253261e36646ce9481225e464417b8b55228e010482d5227a6821a6c3db9226a92b40d43398f792009488e9f993fd2901425678092a697d32fa481a86731ef23bf4832909523221e4a987cbdf261d524e5ef9493261e5202627ce051a7e0db439a800f16b235d46274dbd9b7a4dda679ccf31aad411662a8ddb0ec6157c66a87c307963b547479249232612ec00a905324464112679d021189233cca4a8cbc99e7381464a8ddb194240d43398bb71dfe33cc7248d6f201653347378f0f23a6316a679d35b206a19cc7028c95176e3bfc6ed8cf313462cf41088f0f1dde3bb49539447201533ce9ad90350ce6381464a8bb71dfe376c6798f131e3619cc7028c95176e3bfc650920f18b63a948058f79240d33ce7878eed2016511c6798cb319764cb48cf51d398aa2edc81a86731862) (ReplayFast.packedGroup 6 0x1f0c7ac8ed519be4d0448e8d0c99d740d43398f791dfa4c5c6508e01192a376c6758b5f03321f0c7ca8ddb192a380498b8ceb0f86394c8f0907120e63c3c96b8efe9f2b2e0c7ca91fd22d24b5c7878c8118b6242c6268bcb18aa37728b4d35b206a19cc7bc8efd1dfe45a401690350ce63de477e9317192a3bfc85a8ced20e62e0c7ca91fd173a28d48158e99194a1f0c40594071c3545a69e18f0ea5af00b496b4ceb996a32848f0934128b633ac8b48c1f26d2519c8a84e1b9c363cd2839cbe31ca6478460181a320e610dca1a946722a14c5e7008c951bb64d6c81a86731ef23bf498b8f0f27863bfc74291d318b53a167008c951a7e242c0078b591d0a3fc46ba8c4ca7872e145f193c3290153968f08bb7a0e21e3c3539150a62f380464a9317176e1d8ca728763192a3804016921d1eb2003c9a954e59dde4a9c307921d1daa0cd47804bb7a62e40d43398f79192a38045db8eff29ca40d43398f79192a38045db802d240e316c74c8f59001e5072a72ceef254e183c90394e518b54c5e81a86731ef23bf464a8e01176e328498b8eef17ca31447b68eee97cb2f947008c9520ca316c57e941d001e3d6466a8f6c98a306cc822531797ca380464a8ddb19da4c5c3708ced005a32d46598c951c022edc6508ddb20ca316c57e8e990f860f2c7ac8ed524e23cbc628919323323a1c48e800f0976458c8b4915f207e48bc17a818518b2348468f905316263b7c92a4ceb99d6385c62e5263a2ce2d7a686cc5118ba457c6868c5913b2498a7caccb31ed933ce729907119e6394c8388cb319ca3e52838cc0317ca20a455c9070a03f063404d9128aa8b061487e4cf39dde4a9ca4c8f20a81b3804a9e8f52a3c3355c81a867323c250347298cf31b6e2f9c7bc8efd1772551480f940d1ca633cc8f08db717ce2ee4591902122263c3a80fcca504f6407c9b4502199e6478481a9021227e2f245918be7175638cc8fa91e1186e33ca5d5cd57206a19cc8f0940d1ca633cc6db8be71ef23bf45dc9545175650347298cf323c236dc5f38bb91646524c67991e117ce40d4810913f16462e2c6db940d1ca6351491b8e3320323ad47298db717ce48dc5e492f9197a26eca2e956b26d140665f38db7203245446548ab520c5524e8898f0e9757329413d936928ba32f280fd45d19794786810929297d72f245c58beaa81b52546ab935b206a33cc8108ea91f9e50349ad90350ce63de477e8cf3204247847548fcf1c4e407c62d8e0b1756524c81a86731ef23bf480f8c5b06da38cc7058db70abe36347248eb518024fd47dc91509b1b36dc9bb54939e1e3994a49934d222639246c78d8d29ea0bcc79a936902aa385466480070bb63c1c887804729855036a06948097573bfc5d59518a03f407ca738dcaa3c340d43398f7923c2401261bcbe71b6e30da8f0cd5723c24edc4038cf3185a2f9c5918e271c164d647328e4925c21d7c6ea8f34a76f2c8c6788cf3276e4d6c9118b9ea76f355c6798c2d23c23c3c9db8db71d6a4dda654cbc917163ad48a89019180a2bcc8a253b78cfa36dc81a86731802454465e820d276e3cdc654905f1e6a397c7628f811c2a191c0938dff21ca45ac6a551e1a3c23eaa9facdb7251e2f3c78793f51ddd47d65c591f51d6a300c93551e1a06a19cc7bc8efd19e62c8c6168bab222647846168cf3229e36dc75a937697572eac7dd8c16a29f36dc600820d22a32ff499f9150a3c330b48f08c2d19e62c8c5c5914f185a33cc5f38db7246e38ac81a867317723de477e8b2326563b14a0c9075209e444c787514fa29e4a0481a867317ce36dc5dc923716463fec7058e2b02fe4fd48278eef1d8a4a9c30c816507f23ee4a1f4ffba2263c3a8f0cfab206a33cc5f38db7246e2c8c5c58bc9204244fc6a292b1180a451457993009f733ee49db8f34a29f33cc5f38db719e22e2c90692811d6a30da940cbc925f24a048a75113a67e444a827c75f1bfe1cd40bf93f5209e24740cc83891d9647847fd916719c23304799816507f243e283acbe71b6e48dc5918b8b179241d497c905f1e1e26ec5798f812ad64c2c5d79117182d506681a86731ef23bf46789418985b40849494cf3a04233cc6168c4918ee40d47548fcf1ca63d2481a86731ef23bf47548fcf292a382464b8e5317c22e5462d890b1d1e4a1466a80a31dba3b227a4cd2719fa3d24a4a4c77a6b640d48108c2d1d523f3c6798e531dfe40d43398f791dfa525463b93932a0632940ff93aa9e9340d43398f791dfa325c9958b951d8a316c6fd890b1d1e33547984e8f9eb23a3c7a4891d002a3132616ccf31ca6408481a8673185a30bc74d91911ef24a4c7e58c9704ee40149958ec51bf6069c91087c31eb23a3c8b0833d002a143c5fd906e9f9740848c8929319fa40d43398f791f96349c65f8b23185e30b4729900517c24cac9088ec51c0e282c0d3875f27361f0c1e591611f5246847998d13273e397c50d811f23fa48f4859857f24ee402a689cd131a2e432a9cdca0b1c0e4f5490f8c991c924e6c7998f0f180620a483851919ca640d43398e0925263de48c88c9704ee40149958ec5034e437c9105191a5262c8c72990350ce63de46788efd200a4cac762941914161d7c8c890350ce64cac76281a717c2382476e921f0796468488e5191a32251749ce92a723fa42cc93b94792015))) (q (q (ReplayFast.packedGroup 6 0x316c76d8c4913522e845f0932f0f8235746b4935b170e13cca8d813d29d23c3c91e953f246a367c6ce8dbb03462d540ff8e6b1ca6332486b4f27a06a19cc7938e0d1d5246b45d48d9104ee52fc59190350ce6315c7bc8efd200a376c82f92a7265646b47548e0d1bb6417c7998cc11b2209dc64b93511eca349ca0a8eeb1c124e5c931532ba6563b146fd81a7279a505478791fd27e64af49624f279ef23c9a82fcea9235a376c81a86731ef240146c88277192e315c82f91ad1d5209dc64b8c570226396c7b2820d12720d5ca0a8eeb25624c54931505fa656417c7628f811bf6069c18687871ce5498e49892629bb73aa46c88c971bb6315c918874f16be30e26c8cb23206a19cc7bc8efd200a4bac8d68ba91b22330481a86731ef2401477e8e0714163264ab391ad1d524d447b28d27067e4b42ab3d32b1d8a069cab392f9235a40d4339932b1d8a069c5058e0719822f844d48b6b207a24740cc8d271eb248a490f52f9a52a402c97c891d1eb2487c72492ed22fe48a40cc517fa35a45fc67c9346a5f33aa46e994ea9b232c8c81a86731ef23bf480292eb175246b45918b8b1b2240d43398f79200a2f8477e8e071416326479992f922da46b47548f650226083449c92d1067e4ac28b6d32b1d8a559c96c916d25564a544dd900b0afe48f2ab3cea91ba6559c76d4c999d52282c7038dd31bb6326491881990f864f546238e56996f2ea481a8cb719494d6e8d6935b29f240d465b4d6998c635a4736867326ce442a76dcea91ba63b6a7b2cf6523592dae75491ad13522f846e990350ce62dac6d794eb1d892dae8d68bb928b22daa8b6d1ad25b23ccc45392bca5d72ea48d690350ce64d9c975916d258a547c80552eba35a2ea482392ea9b87370c8d6cea9235a4a4c99791012a92003c5af934d1ba6315c92d8465292a390c64d8d3f29fa4e94728836d273e4e347874e439c862fd48854e4398ca3aa46319293265e4d346e98c5724b622347218ba31c4635748d68d4f170e4a447549293265e2e8c9708f34a5234a44a4081bd170a4bfc7e890bb1b3e367451a8b5521ad4d369a68bf522154d369a69495252646b4a4093fd18b54d367549293265e4b845d18f34a52746b49498ea918ae2c8c9a68dd31c06393c754934d22823cd4701817f2a422c8c9d18ea918ae1cd4850948b123a0e2434183731e72429c6189570a7474da49d18d569c9f3c3c9708f3515064efc5d1925d0332471c7ae8e4f02aa06447a38c8f1dde38f49c68cbe9c7b38f4960534d9d5238345918b8b18ae40d43399367269a2c8c7028fab23e233ca7d5cfab25c23cd47548e0d05c62a0c6eb8c571aae36fc99393771b92392464e8ce902ca405c19a8ecb235e37cc8c1534d9e1e4fcc9a692e1248245b46ce8f35251e2a0c5ef8c9b277e2e8c92f8b5f25063774673919e97bf3eac8058bdf29c6444a702cea91646381472892e11e6a375c5418e1505c6191c8c190bf0262479c82a8cd118624772679ccf31b9147c69938d569ca339448f851ad9d5238346318c65235a40d4339911917964a4c64a8e0119da3c3c7b68931270653446018d57157241c45bb878f22a14e0e6e48ea91bb648c43e193829edb38346768f0f1c0232547b68cfd272e3bba5e5cf792009446681a86731ef23c9a8d6d32f235a44648e5800f189255247008c951796315c8939123197633bc7e39128aa933aa4aa48e8aa9a332ec7008c95148a53441e58f59001e469a676cea91c1a380464a8ddb18ae33b47e487c324e249248b18a111ac133b66768f6d1ddd33f67b68cfd18623bbc6728bb71a0533f667e8d271e61449e7548e0d18ae32546ee912319be449a676cea91c1a315c6ed8c9519da00b4a6887c324e2458a5d4cba91d51318e6318ea89c1b38347544c6598ca3aa6a4a8ea919662f9c8f08dbf197a4cfc9a88bb8996732cc7d58ea923c2389c81a8673271a4a4c7878c9d19d2059465e949917fe405c19a941b1f1237e48264bff986220f44a08bfe9b934a9c6e44cb399663aa48f093271a0532ce75491e119663bbc99392a69d532ff47545351805206bc79b4bfd97fa40d43398f7920092ff68f08be11b762ff48f0935100523cdc65e4bfd97724cfa667cccf22cd4cfe8f0933f17fa32f49d891369e6f3e4479b4ea99d5233c2679d499197933c681a86731ef24012754d0351d524a4c8f090350ce63de47938cf119e630c47298e01192a376c65091e11ca254f480f8e53192a339401686e129a21f0c76a945b1e5e12ec9a38dab1711407e777901f254e417c7c085a317fe35847e4876717e133ce7878c3119e533c67008c951bb640d43398f791dfa2c8c6788ca123c239447a98f591d96475ca68931f192a30c4a06531f9e1e4fcc98f8b230ba6380464a8b8b1e3a2f8ca71912f241a354479e8d8f141615cc7d88e58a63f4c7c66a9299034e311c6218ccb196a338466f8c752a8a40ba665cf0f2506328459191e11ca247746768ccb23b63154211920d182e556472c87b124ce44ac3db8b59077e2484a2892731aea468c9008cc49d533aa46248fcf262e33ac7778eff29ca32847008c950ec63db40d98cd50f864d0482254e59e1e5394953949919793bfe6758eef26b640d43398f791dfa4c5c6508e01192a376c8f08e511dfe4f0c8398f0f17064a9c77294990c1e2e7457e8e991e42) (ReplayFast.packedGroup 4 0x304c9a88bb9226e4a1c6db8be71b862f248d68f2716464d4491b8cbd1a8a3cdc5c58c05228a2bcc9805287a50e2fac6e45351a35a32f49a88d27252a3d947298cc116463c9c8d68ea9111a315c86792e11c923cd46eb8ba3277e1f5470a925d268a47742ed91c71eba4d3a94ad295206a19cc7bc9004a52b3aa48d68c57252a394c6748cc1255e4d446938efd193e1d3c61c8ea91c1a315c5af81f325523c34a4391669dfb2c8c66090350ce63de477e92eb1ba64da294acea916464a5464f8ce716be4efc6ac5295975236dc5f391ad1e4e2c8c81a86731ef23bf45dc929525d62f7c8058f0f25ea4b02787cf0f2ade3dea674cea91c1a394c6748c571c9a327c3a78ce716be07cc9548f0d1e0243f46708cce9c9b3aa47298e4d164640d43398f791dfa4bac96c8be71b6e46b45d48f27164640d43398f791dfa4bac729901507325164281860b1d8a38ac4d492b1252a413c5ef8f0ea5b34b649bf824125c23cd26e9cea91ba6382c19f91e72952389a8f3cdb717ce3c9c48e81990712479c7f98e492475389e7548e271ba653ac7324be79e4e2f9c8d64db79e4e36dc8d64bc997923c9a713ce271e4f46b47548f2722022d7ca4a8c49265e315c65b94e718b6374c5d08c97121653f492d4ba19d52318c63291ad1e4e472ca4a8cb729ce)) (q (ReplayFast.packedGroup 2 0x316a6b4cd691ab93b6e6318eda979f2f3c8d64ea99d523c026dbd1ad1b6e2f9c5dc551b9b6e546c8d64f279e4e53d48d64d6798ca359aa73d4e72359472e3e391ac9d533aa431f4c659d522d7a631cba918c631948e54d5d975231946ae4ea9975244047544ba99b6e46b45d48dc317ce3c9c5919295197a) (ReplayFast.packedGroup 1 0x525465b8db71ca6539c793951b18b6472c6b48edb23fa40d45e792a70ce6327c7bc8ea91ace39246e791ac996f2ea465b4c5b9752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040050000000000000450000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040050000000000000450000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  exact peel_all [8,34,58,66,77,100,102,106,160,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102]) rfl
