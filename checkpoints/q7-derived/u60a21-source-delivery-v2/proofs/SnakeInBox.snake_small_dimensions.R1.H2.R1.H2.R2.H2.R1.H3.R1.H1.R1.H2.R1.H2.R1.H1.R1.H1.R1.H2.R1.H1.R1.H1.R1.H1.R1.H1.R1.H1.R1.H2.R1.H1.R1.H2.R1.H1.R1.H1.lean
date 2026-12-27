import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 131403384971311)) (.fork (leaf 1030033819615609698666218127392) (leaf 56924943))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 139105067032699)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 4399639) (leaf 140204578791547)) (leaf 62129453998121)) (.fork (.fork (leaf 68725718556701) (leaf 4563499)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4440469)) (leaf 35737953558581)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 107212249784323)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4227393) (leaf 127008962797667)) (leaf 136905775440087)) (.fork (.fork (leaf 128106594902153) (leaf 120406926254107)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 95110776053773)) (leaf 101716973494325)) (.fork (.fork (leaf 35738356211743) (leaf 1143928535577249675704961974350)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 62127843434569)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53008689) (leaf 950815326183454880137059500096)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 54628696190)) (leaf 24740152582149)) (.fork (.fork (leaf 21441483431939) (leaf 136903762043093)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 48934106603545)) (leaf 130304007577645)) (.fork (.fork (leaf 121509793800269) (leaf 56515293)) (leaf 4342097))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4440565)) (leaf 123709085196433)) (.fork (.fork (leaf 4342109) (leaf 35736342749209)) (leaf 53942691))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 467671458581)) (leaf 4407731)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 125908377215173)) (leaf 44535120453701)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 901291679798411096616602468428)) (leaf 4309265)) (.fork (.fork (leaf 4276503) (leaf 114912724066501)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 53385567)) (leaf 4530727)) (.fork (.fork (leaf 29138736029701) (leaf 633)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 62129856700463)) (leaf 48933703852101)) (.fork (.fork (leaf 42682916941) (leaf 55630449)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 66524816023605)) (leaf 52822711)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 693292363247137775041065943048)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 51132995575837)) (leaf 4538839)) (.fork (.fork (leaf 44535388905489) (leaf 70927023808609)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 39058595863)) (leaf 67627683438675)) (.fork (.fork (leaf 100617059360903) (leaf 657)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 136904835899593)) (.fork (leaf 4210975) (leaf 4555257))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 85222151577731)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4391291) (leaf 134702322327605)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 140203907735727) (leaf 1247920940039705221737177874552)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4334095)) (leaf 4243763)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4227369)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4391293)) (leaf 4407783)) (.fork (.fork (leaf 99509359501333) (leaf 137997098901595)) (leaf 105015240155183))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1138976170883411369896294056012)) (leaf 37934560485379)) (.fork (.fork (leaf 69827243728991) (leaf 1257824460501553204927940493436)) (leaf 4555235))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 96210421899279)) (leaf 134705812644067)) (.fork (.fork (leaf 4407767) (leaf 46173003905)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 29140078338053)) (leaf 35736342732817)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 445120127705)) (leaf 4268551))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 43891023967)) (leaf 454248047345)) (.fork (.fork (leaf 4260169) (leaf 11545744547843)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 70926084186217)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 16408554645524209763)) (leaf 4571547))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 85218258280459)) (leaf 464718308107)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 35736342732825)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 62127843418185)) (leaf 52232775721031)) (.fork (.fork (leaf 623) (leaf 92919001325703)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 673482904471784551806394269704)) (leaf 120407194820635)) (.fork (.fork (leaf 130303739076653) (leaf 4309255)) (leaf 4473289))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 136905775554793)) (leaf 473846227747)) (.fork (.fork (leaf 88521357598865) (leaf 4243829)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4407683)) (leaf 57730333810761)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 123705863938201)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4407707)) (leaf 4407759)) (.fork (.fork (leaf 4522423) (leaf 649)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 466060649233)) (leaf 4358509)) (.fork (.fork (leaf 16079734143533146123) (leaf 4243805)) (leaf 140200551833775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 70926889590897)) (.fork (leaf 583) (leaf 4456849))) (.fork (.fork (leaf 122) (leaf 688339999733990172990103502854)) (leaf 58383297))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 50467438656)) (leaf 457066963705)) (.fork (.fork (leaf 4530727) (leaf 56875785)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 767577834835439091427274178582)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 56548065) (leaf 1218209169838954549289179250796)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 137997233135739)) (leaf 4587989)) (.fork (.fork (leaf 57613155) (leaf 47380054034)) (leaf 4210983))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4522489)) (leaf 138003407855771)) (.fork (.fork (leaf 4424109) (leaf 57990033)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4210947)) (leaf 4440531)) (.fork (.fork (leaf 4374789) (leaf 812149115899509319876720754696)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4473271)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4210971) (leaf 53332287299657)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 16084238292916330507)) (leaf 51944013910)) (.fork (.fork (leaf 4506031) (leaf 732911281978543932467369508872)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 134702322065461)) (leaf 4424105)) (.fork (.fork (leaf 4407791) (leaf 131403384938543)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 467537224469) (leaf 141304358969585)) (leaf 52229017165851)) (.fork (.fork (leaf 140204578660475) (leaf 4440501)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 787387293610801321311109300254)) (leaf 54532587)) (.fork (.fork (leaf 4473317) (leaf 105015642841255)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 70926620958809)) (leaf 4456961)) (.fork (.fork (leaf 4358441) (leaf 66528305913909)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 4342033)) (leaf 665)) (.fork (.fork (leaf 53565813) (leaf 140202833862863)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 53598585) (leaf 123708011454623)) (leaf 4309253)) (.fork (.fork (leaf 4235779) (leaf 66524279119897)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4505987)) (leaf 139100905971885)) (.fork (.fork (leaf 96214716899367) (leaf 457335431929)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 708149458509379421723259224078)) (leaf 4456879)) (.fork (.fork (leaf 140204578824383) (leaf 30239724199943)) (leaf 138004481728683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 44025258081)) (leaf 30238247673863)) (.fork (.fork (leaf 49796268086) (leaf 4374837)) (leaf 55958169))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 432904823479)) (leaf 4506061)) (.fork (.fork (leaf 48051224604) (leaf 4342101)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 26941055115281)) (leaf 69826572574767)) (.fork (.fork (leaf 136905775554777) (leaf 103915728511021)) (leaf 4227445))) (.fork (.fork (.fork (leaf 55450203) (leaf 4211039)) (leaf 35737953542169)) (.fork (.fork (leaf 4456905) (leaf 1158785629363652716749034913876)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 97318524526737)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 135805190037703) (leaf 127007486189767)) (leaf 4358453))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 455858856691)) (leaf 53332690001951)) (.fork (.fork (leaf 4325729) (leaf 58039191)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 139104933028021)) (leaf 122606352326811)) (.fork (.fork (leaf 113811198697607) (leaf 58219437)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4374809) (leaf 1238016210762704572061983604852)) (leaf 4210999)) (.fork (.fork (leaf 132505178595533) (leaf 136904835899561)) (leaf 4243789))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4456897)) (leaf 47830836371463)) (.fork (.fork (leaf 136905372803241) (leaf 45099130993)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 34638307647519)) (leaf 114909770817677)) (.fork (.fork (leaf 99516339658901) (leaf 53332287234073)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 141304358985967)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 53330676293661) (leaf 822053844696854088489839919116)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53331750363153)) (leaf 4276521)) (.fork (.fork (leaf 95117218521101) (leaf 1129071441495734758279226654792)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4227453)) (leaf 100615985488007)) (.fork (.fork (leaf 4325683) (leaf 67626072694811)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 56695539)) (leaf 87420906365063)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 99509896421429)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 132506252353681)) (leaf 58186665)) (.fork (.fork (leaf 4587981) (leaf 123708011454617)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4538779) (leaf 4473337)) (leaf 140200686117039)) (.fork (.fork (leaf 655) (leaf 109410601984131)) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140204578693311)) (.fork (leaf 99517816021045) (leaf 4489665))) (.fork (.fork (leaf 4424185) (leaf 119311441764563)) (leaf 4407799))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 70926889607277)) (leaf 136905372803303)) (.fork (.fork (leaf 99509896388629) (leaf 4407755)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 24740957921293)) (leaf 437603017411)) (.fork (.fork (leaf 130307497500845) (leaf 16516702610843853027)) (leaf 4473301))) (.fork (.fork (.fork (leaf 54696447) (leaf 4309289)) (leaf 58006419)) (.fork (.fork (leaf 4588017) (leaf 29139004465157)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 139105066262651)) (leaf 593)) (.fork (.fork (leaf 4588021) (leaf 140204444672215)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4571553)) (leaf 98)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 128107668906183)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 132506789404873)) (leaf 69825364418591)) (.fork (.fork (leaf 62125695672361) (leaf 4292973)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 54352341) (leaf 85214097530899)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1105924)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 134702322573365)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 138003407790235) (leaf 57072417)) (leaf 1030033819615609697566438064160))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 131404458745903)) (leaf 99509627953173)) (.fork (.fork (leaf 44) (leaf 134705544192197)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 56335047)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 51407077454) (leaf 454113813233)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53332555735117)) (leaf 106114751766673)) (.fork (.fork (leaf 4325697) (leaf 110512261243017)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 139104127590573)) (leaf 458812007165)) (.fork (.fork (leaf 140202833862871) (leaf 70925010329693)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 61029271330887)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 136905775308983) (leaf 66528037642313)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 99513654517813)) (leaf 68726792233005)) (.fork (.fork (leaf 58203051) (leaf 15971647750865510403)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4473305)) (leaf 469282267927)) (.fork (.fork (leaf 96218744217647) (leaf 980510172086854270676569718796)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 106115288703145)) (leaf 88521223397517)) (.fork (.fork (leaf 47832447049751) (leaf 53332690001999)) (leaf 48933703852103))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 123709890863261)) (leaf 53778831)) (.fork (.fork (leaf 464852542219) (leaf 58384737)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 57252663)) (leaf 80823433846787)) (.fork (.fork (leaf 54663675) (leaf 141303956299993)) (leaf 53582199))) (.fork (.fork (.fork (leaf 51809779796) (leaf 135805324288227)) (leaf 53332690018385)) (.fork (.fork (leaf 4432411) (leaf 65427317907527)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1228113899115955198964373520496)) (leaf 48934106505241)) (.fork (.fork (leaf 53017886822) (leaf 4522453)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 118210990497927)) (leaf 55253571)) (.fork (.fork (leaf 68727060930605) (leaf 53331750412305)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 66528440148023)) (leaf 4309361)) (.fork (.fork (leaf 70927023349823) (leaf 53331750395921)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 441898509007)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 4538777) (leaf 70926889590881)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 466194883345)) (leaf 95111849844781)) (.fork (.fork (leaf 70926889525313) (leaf 136904835670185)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 460154348287)) (leaf 4391267)) (.fork (.fork (leaf 50601672770) (leaf 4260209)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 125906229502117)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 92918464454791) (leaf 53328528744465)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4325659) (leaf 123709085573325)) (leaf 46843117578)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 99517815234611)) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 95119232573485)) (leaf 4424149)) (.fork (.fork (leaf 132503030849709) (leaf 123705863954585)) (leaf 671))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4424137)) (leaf 4260193)) (.fork (.fork (leaf 53823291506) (leaf 53332555702301)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 114909770817673)) (leaf 135805189939383)) (.fork (.fork (leaf 4571529) (leaf 30239724216359)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4440523) (leaf 451026428647)) (leaf 461765157637)) (.fork (.fork (leaf 458543538941) (leaf 4227381)) (leaf 54483429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4227433)) (.fork (leaf 4522457) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 50064736314)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 58384713) (leaf 116008879808643)) (leaf 70925010313305)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 55040553)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 53188935)) (leaf 106114751783085)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 14844950634499)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 58384681) (leaf 4555259)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 53332555767837) (leaf 54843921)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 58384765)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 96210421899303) (leaf 4489645)) (leaf 4325755))) (.fork (.fork (.fork (leaf 4506029) (leaf 846815668756404478836625522758)) (leaf 124808194449539)) (.fork (.fork (leaf 141304358969569) (leaf 106115557138605)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1183547452611514839356069363806)) (leaf 4571527)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 673482905652448238364382052364)) (leaf 4407803))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 55974555)) (leaf 131407277777123)) (.fork (.fork (leaf 76425118900227) (leaf 127005338427527)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 91818415939715)) (leaf 130)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1163730740281207899548793618518)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 136905775325399)) (leaf 132507192058031)) (.fork (.fork (leaf 4522451) (leaf 121510330736797)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 54319569)) (leaf 141303956300021)) (.fork (.fork (leaf 42334217707533) (leaf 767577834835439091427274276902)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 138004750229731)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 137997098901619) (leaf 1228113899115955198962762645616)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4456929)) (leaf 4440461)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 438945358537)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4276597) (leaf 4489729)) (leaf 70926620958785)) (.fork (.fork (leaf 96214716899371) (leaf 53762445)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1134023806189564056888371396682)) (leaf 96217938911367)) (.fork (.fork (leaf 132506789404841) (leaf 4571575)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 140203773255855)) (leaf 4358529)) (.fork (.fork (leaf 85214097530891) (leaf 473711993635)) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 112711552966797)) (leaf 48856629288)) (.fork (.fork (leaf 4538769) (leaf 109411541508227)) (leaf 653))) (.fork (.fork (.fork (leaf 601) (leaf 911196409186092210184164016176)) (leaf 123705863938193)) (.fork (.fork (leaf 137997233119323) (leaf 68727732084829)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 950815326183454880137596502112)) (leaf 86322065793051)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4358445)) (leaf 4456945))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4440541)) (leaf 439079592649)) (.fork (.fork (leaf 120406926319643) (leaf 135805726941411)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 136904298930389)) (leaf 85214231748619)) (.fork (.fork (leaf 55614063) (leaf 127008828350631)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1084492905179650891422031331382)) (leaf 139103322218701)) (.fork (.fork (leaf 443643552467) (leaf 4211031)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 472235418401)) (leaf 141304358772929)) (.fork (.fork (leaf 4489679) (leaf 96211495673871)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 57809787)) (leaf 436126442177)) (.fork (.fork (leaf 62127843385361) (leaf 106115288703129)) (leaf 4555183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4424081)) (leaf 4473315)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 443375084243)) (leaf 4391251))) (.fork (.fork (.fork (leaf 460020114175) (leaf 54155709)) (leaf 132505178546321)) (.fork (.fork (leaf 53332689936415) (leaf 62125695688749)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4260121)) (leaf 4424165)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 141304224686305)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4456857) (leaf 127004935774343)) (leaf 4260177)) (.fork (.fork (leaf 631) (leaf 132507057823917)) (leaf 114909770817679))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 51272843340)) (leaf 4391263)) (.fork (.fork (leaf 107211712913411) (leaf 4374835)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4292893) (leaf 4211043)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 641) (leaf 18144022454287)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 58384719)) (leaf 4227353)) (.fork (.fork (leaf 106113677861009) (leaf 577)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 48453926946) (leaf 58384753)) (leaf 445254361817)) (.fork (.fork (leaf 53959077) (leaf 62129722695761)) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 66526963769431)) (.fork (leaf 473577759523) (leaf 47832447000599))) (.fork (.fork (leaf 450892194535) (leaf 95110776004621)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 54860307) (leaf 4473299)) (leaf 54494462076)) (.fork (.fork (leaf 575) (leaf 34636696870927)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 55417431)) (leaf 123710025162959)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4243741)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4563499) (leaf 54712833)) (leaf 4538785)) (.fork (.fork (leaf 439213826761) (leaf 464584073995)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4456913)) (leaf 4325725)) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (leaf 250))) (.fork (.fork (.fork (leaf 54139323) (leaf 136905775440055)) (leaf 58384717)) (.fork (.fork (leaf 53330676293663) (leaf 86322064891931)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4342087)) (leaf 4522421)) (.fork (.fork (leaf 141304224751841) (leaf 4292891)) (leaf 4301323))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 70927023743041)) (leaf 4522491)) (.fork (.fork (leaf 68727597867061) (leaf 4260113)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 57826173)) (leaf 55073325)) (.fork (.fork (leaf 40132468775) (leaf 911196409186092210183895384112)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 52828443) (leaf 4342021)) (leaf 68725718556749)) (.fork (.fork (leaf 58384725) (leaf 4243781)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 812149115899473287231209766920)) (leaf 80814775779332)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 43435608825863)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 435992208065) (leaf 67627683438643)) (leaf 123705863954577)) (.fork (.fork (leaf 4243811) (leaf 4358455)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 817101480593356630685620125706)) (leaf 136905372803273)) (.fork (.fork (leaf 31339772813353) (leaf 1084509830141125496230477217846)) (leaf 4227333))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1138976170883411369896697168012)) (leaf 35736342749201)) (.fork (.fork (leaf 44535523123217) (leaf 118211393151111)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 38521659407)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 100617059377319) (leaf 4342041)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 762606125262424593148619816980)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 58399683) (leaf 33538661785629)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 55990941)) (.fork (leaf 59928820162629) (leaf 4473257))) (.fork (.fork (leaf 4292987) (leaf 55237185)) (leaf 891386950410734484999266664488))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 69825498701903)) (leaf 4505993)) (.fork (.fork (leaf 4440475) (leaf 1049843277800703140339202981928)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 822053845287203942044074016780)) (leaf 123709622493385)) (.fork (.fork (leaf 4489697) (leaf 123709085556937)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 48930482233367)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 136904298930329) (leaf 58384705)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 4391245)) (leaf 105015105871919)) (.fork (.fork (leaf 4587973) (leaf 61027123585067)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4538837) (leaf 693292364427837482149534138376)) (leaf 98416693764227)) (.fork (.fork (leaf 128107132035271) (leaf 443777786579)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4538829)) (leaf 114912724033613)) (.fork (.fork (leaf 106115691372719) (leaf 4538831)) (leaf 4325655))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 95118293082253)) (leaf 135802505322675)) (.fork (.fork (leaf 138004481728715) (leaf 53332287348761)) (leaf 4325687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 121506840682651)) (leaf 140204713140347)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 57730333745221)) (leaf 56892171))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 119311039013063)) (leaf 46732801122309)) (.fork (.fork (leaf 117111747322053) (leaf 130306155323589)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 1242968575345848894931856703606)) (leaf 138004481663099)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 53221707)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 2698708711537573147103288501221146424141955106)) (leaf 45631544647683)) (.fork (.fork (leaf 4588027) (leaf 141303419248833)) (leaf 56711925))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 58384657)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 57465681) (leaf 4489713)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4342045)) (leaf 56171187)) (.fork (.fork (leaf 127007083520135) (leaf 57629541)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 47782756376)) (leaf 53331750395977)) (.fork (.fork (leaf 647) (leaf 85221748859011)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4571523) (leaf 47830836387863)) (leaf 138004616012003)) (.fork (.fork (leaf 132506789388457) (leaf 585)) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4407751)) (.fork (leaf 101716972740661) (leaf 95115071037483))) (.fork (.fork (leaf 4571561) (leaf 124807791796355)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 128108474425541)) (leaf 4456887)) (.fork (.fork (leaf 34636696870935) (leaf 46734412161093)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 84122371432583)) (leaf 57449295)) (.fork (.fork (leaf 4374801) (leaf 87421577420827)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 72019286777859)) (leaf 69827243532351)) (.fork (.fork (leaf 132503030833297) (leaf 125909316690019)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4456873)) (leaf 4342047)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 76424849481731)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 4522401) (leaf 4571565)) (leaf 70926889607285)) (.fork (.fork (leaf 66526426865689) (leaf 1208304440598833875863278780520)) (leaf 1148880900271092483463989821520)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 43354087511)) (leaf 139103053652125)) (.fork (.fork (leaf 4227437) (leaf 461630923525)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 132506789388489)) (leaf 47833655336967)) (.fork (.fork (leaf 141303956250817) (leaf 931005867666333557036501762104)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4587993)) (leaf 58384761)) (.fork (.fork (leaf 57056031) (leaf 66526963769429)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4276485) (leaf 26941189365801)) (leaf 4587977)) (.fork (.fork (leaf 95115071037453) (leaf 5021876)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 113810124955783)) (leaf 114912858284177)) (.fork (.fork (leaf 453979579121) (leaf 625)) (leaf 4227357))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374811)) (leaf 136904298930377)) (.fork (.fork (leaf 123709085556881) (leaf 4292941)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 792339658304644129070137147424)) (leaf 35738356211759)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 970595771292620742025836265480)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 132504104607917)) (leaf 105015105675311)) (.fork (.fork (leaf 4489725) (leaf 4456841)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 17044242358287)) (leaf 5014110)) (.fork (.fork (leaf 4276505) (leaf 44535522664463)) (leaf 57269049))) (.fork (.fork (.fork (leaf 53926305) (leaf 51132727140421)) (leaf 141304224555201)) (.fork (.fork (leaf 70927023611969) (leaf 1030033818471898054197563752480)) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 35738221977645)) (leaf 4424129)) (.fork (.fork (leaf 4506083) (leaf 139103322218709)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 452503003883) (leaf 53328528793617)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 127008828317795) (leaf 97318389293101)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4587991)) (leaf 132507057627309)) (.fork (.fork (leaf 58384665) (leaf 4440571)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 42280214599)) (leaf 114912455172233)) (.fork (.fork (leaf 4342091) (leaf 70927023824991)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4276531)) (leaf 70926889525345)) (.fork (.fork (leaf 118208171532423) (leaf 53286355050)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 43433863553039)) (leaf 40669405231)) (.fork (.fork (leaf 45636067449) (leaf 4268551)) (leaf 4227397)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 123708011454621)) (leaf 66526426767385)) (.fork (.fork (leaf 444985893593) (leaf 53332287348821)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 1030033819615609698665949691936)) (leaf 110512261111943)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 458677773053)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1193447346517305449837751713954)) (leaf 4555201)) (.fork (.fork (leaf 136901614280873) (leaf 35738356146207)) (leaf 55056939))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 96216999387271)) (leaf 54876693)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 141304358904033)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 96210421866511)) (leaf 4309317)) (.fork (.fork (leaf 4358513) (leaf 469148033815)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4588009) (leaf 4456951)) (leaf 114912724066449)) (.fork (.fork (leaf 135801968418967) (leaf 4309321)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4260119)) (leaf 455456154355)) (.fork (.fork (leaf 123709622493337) (leaf 1267728283084220674327277469824)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 29139004497941)) (leaf 443509318355)) (.fork (.fork (leaf 25840603750407) (leaf 4465183)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1247918824308831417896466317432)) (leaf 141304358985975)) (.fork (.fork (leaf 136905641205941) (leaf 4571571)) (leaf 4243821))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1049828770395719859609753681960)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (.fork (leaf 112711552868493) (leaf 4292895)) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 135804653068439)) (.fork (leaf 861672762837928402911926845516) (leaf 4407779))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4358523)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 124808731320451)) (leaf 4407703)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4522395)) (leaf 4211007)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 41743278143)) (leaf 68727329169461)) (.fork (.fork (leaf 120407060602907) (leaf 4211019)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4260137) (leaf 132506252353741)) (leaf 4440573)) (.fork (.fork (leaf 88521223381137) (leaf 4309347)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 64327672045637)) (leaf 4276533)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4489633)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 475188568873)) (leaf 95111849811981)) (.fork (.fork (leaf 57105189) (leaf 16516641038191779955)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 55810695)) (leaf 615)) (.fork (.fork (leaf 123709622509781) (leaf 16084304263614980227)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4587983) (leaf 891386950410734484999266664520)) (leaf 4358525)) (.fork (.fork (leaf 4210951) (leaf 54499815)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 39192829977)) (leaf 4497955)) (.fork (.fork (leaf 112706183635021) (leaf 4243717)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 48933972287513)) (leaf 4497955)) (.fork (.fork (leaf 4276565) (leaf 117110136348821)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 5014111)) (leaf 4424161)) (.fork (.fork (leaf 47834058006599) (leaf 42334217674757)) (leaf 4358451))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 648721082183211673325238550535)) (leaf 53332555767885)) (.fork (.fork (leaf 129207986053219) (leaf 437468783299)) (leaf 106113677893785))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 463107498759)) (leaf 101716973658265)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 66524279136309)) (leaf 4210991))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4555249)) (leaf 57088803)) (.fork (.fork (leaf 58022805) (leaf 643)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1168690358751333830316596068440)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 141304358985951) (leaf 136904835915945)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4407775) (leaf 78624276406403)) (leaf 39035280089091)) (.fork (.fork (leaf 53332287348809) (leaf 53975463)) (leaf 4276553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 871577492225609515379708264480)) (leaf 56908557)) (.fork (.fork (leaf 4571585) (leaf 40266702889)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4407687)) (leaf 29140078370853)) (.fork (.fork (leaf 99515801968661) (leaf 72018481422339)) (leaf 4391255)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141304224751857)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72019286745091)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4588005) (leaf 100615985504407)) (leaf 639)) (.fork (.fork (leaf 4374813) (leaf 141304224768237)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 470624609051)) (leaf 4432411)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 69827243663455)) (leaf 599))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53689057392)) (leaf 134702322458677)) (.fork (.fork (leaf 56187573) (leaf 140204310323383)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 827006209981051255601953849358)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 141302345474209) (leaf 127005338443943)) (leaf 4506085))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 30239321546759)) (leaf 629)) (.fork (.fork (leaf 105015642808479) (leaf 85218258296859)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 47830433718279)) (leaf 4243835)) (.fork (.fork (leaf 57729796874309) (leaf 56154801)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 679)) (leaf 129208120270947)) (.fork (.fork (leaf 134706081079523) (leaf 88521357615247)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 476665144109)) (leaf 4210967)) (.fork (.fork (leaf 53205321) (leaf 67627817787491)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4309357) (leaf 931005867666333557035696324664)) (leaf 4260161)) (.fork (.fork (leaf 52212482138) (leaf 119311441666201)) (leaf 4276579))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4243757)) (leaf 52883652708)) (.fork (.fork (leaf 67626206978075) (leaf 97318390276241)) (leaf 4505997))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4489709)) (leaf 45501833335)) (.fork (.fork (leaf 4473319) (leaf 4588033)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 54893079)) (leaf 99517413531813)) (.fork (.fork (leaf 53795217) (leaf 139104664461493)) (leaf 4260225))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 51133264076869)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 136901614297269) (leaf 138003542139035)) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 57730333745223)) (.fork (leaf 83022322917507) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 95111044505613) (leaf 4588003)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 154) (leaf 452637237995)) (leaf 645)) (.fork (.fork (leaf 70926084202605) (leaf 137996964618331)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 53328528777233)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 7194383321030331514884) (leaf 46574649350)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629216065251710269030484)) (leaf 127008023060679)) (.fork (.fork (leaf 4522497) (leaf 132506252353737)) (leaf 4243715))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 70925010083873)) (leaf 121506572230797)) (.fork (.fork (leaf 4440533) (leaf 846815668756377456688769843222)) (leaf 4596271))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4465183)) (leaf 44535388905541)) (.fork (.fork (leaf 35737416622125) (leaf 4366867)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 440556167885)) (leaf 434515632827)) (.fork (.fork (leaf 461496689413) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4309293))) (.fork (.fork (.fork (leaf 476933612333) (leaf 101717107974297)) (leaf 87421443301511)) (.fork (.fork (leaf 18143888236565) (leaf 7129)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4587979)) (leaf 4555177)) (.fork (.fork (leaf 66526426882073) (leaf 70926621089889)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 4309295) (leaf 70926084087873)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 70926889607261) (leaf 53025075)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4456911)) (leaf 72019286728707)) (.fork (.fork (leaf 4571573) (leaf 1178586625400023222798062420060)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4407727) (leaf 4522393)) (leaf 4325661)) (.fork (.fork (leaf 58384693) (leaf 57432909)) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 732911281978507899821858521096)) (leaf 141302345244833)) (.fork (.fork (leaf 4424177) (leaf 1138976170440675999679115264076)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4506097) (leaf 123709622395033)) (leaf 128106595147973)) (.fork (.fork (leaf 135804653084887) (leaf 4440525)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 62129856946281)) (leaf 54303183)) (.fork (.fork (leaf 457201197817) (leaf 70925010313249)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 88521223397525)) (leaf 4342043)) (.fork (.fork (leaf 70926621089897) (leaf 103916265447477)) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 442032743119)) (leaf 46734143692805)) (.fork (.fork (leaf 134702591025205) (leaf 52642485)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 112706183602245)) (leaf 57645927)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 48934106112023)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 120406925860891)) (leaf 56531679)) (.fork (.fork (leaf 4292909) (leaf 4342039)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 92919001391241)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 464449839883) (leaf 118207768879239)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 1129071441200555326253214793800)) (leaf 4358505)) (.fork (.fork (leaf 17043571204103) (leaf 118209782145159)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 42951385169)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 34638307647527) (leaf 135804250415303)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4440499)) (leaf 35737416605737)) (.fork (.fork (leaf 70926621024345) (leaf 135804116164807)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 99517816152117)) (leaf 53330676293649)) (.fork (.fork (leaf 4473335) (leaf 871577492225609516479219892256)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 451160662759)) (leaf 4506001)) (.fork (.fork (leaf 44964896879) (leaf 727958917284696616160911966214)) (leaf 4456953))) (.fork (.fork (.fork (leaf 673) (leaf 1143923699357457876775989264462)) (leaf 137997233119347)) (.fork (.fork (leaf 4456839) (leaf 4473303)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 66527500509225)) (leaf 55401045)) (.fork (.fork (leaf 469013799703) (leaf 62126769446957)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 56367819) (leaf 478275953455)) (leaf 58384685)) (.fork (.fork (leaf 437334549187) (leaf 87421711769627)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4440549)) (leaf 635)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 119311307448473)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 4292929)) (leaf 53331750412361)) (.fork (.fork (leaf 31339638497305) (leaf 4506057)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 226)) (leaf 127008023044231)) (.fork (.fork (leaf 57662313) (leaf 99509359386645)) (leaf 56351433))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 26)) (leaf 114912858317001)) (.fork (.fork (leaf 4211023) (leaf 112705378295877)) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xadc6f5cb2f1bd6305460b8a8f0b6a028c2b04deb9ba6287c091891901462a3c60d85b49c17381c7008e0b0c422db434a89d501ca378c5d382b7014637ac2da8c4b1a3e0c626f5c7a30c422db434a80e513aa37aa705ce011c0e275431080e5189e3154704c3191a361d1a703c7a31c0309a4702c9a1056e2cbc7018e05182e306c7004e059c0a0d0444689a1077e0adc5c480a319e216d2702c1230ac2287c6e98c15151e33ac67685b517121dbc1df888c9c07306460e8e01978a374c5478dff9232287a6fec36708e2147a6fccdd904ba03644e68a37114a2f045c186331bf2127c37f85731026231c0ae83351afa09541ba867f05fe35e40b984771bf717944904df99bb214c420b8def02e60bfc33f83749bef14541fe8143115a2f1c35e8103161a046c5064df58a2a349c6908df49bdb28943758abb124237b26facbe7007a1cb46f9c74718960c626f8c4cf0b6937be0d585670eee17946f6c4771aea09526f5c7471bc634945d385b5056e028a6f4c2b900f137965958de49bcf1da46f2c8a709d5378e6f18c4b18a60c6468e8b889bc71d1c68d8d23063231345c44de18a0633144604ddf998e332c6eec5031b6223026edc375198e296c6d985029bb32d646ebcad91bab2f3c1f14dd38fe61ada6e8c8050c85373e1f486429b9b074c3214dcb8e32190a6e4c2e70c85371e45c86429b8b13ec3214dc3808e190a6e0cb970c8536fe3e286429b7b0a743214dbb8c8612cc1044db98c860ca41044db78c8624041044db58c8628041044db38c86191c1044db18c8610cc1044daf8d5e1d426d6c2850ea136ae43287509b53126c3a84da780da1d426d2cbbd0ea1368e47f87e90c85368647f83d30c85367e47f89ad0c85367647f85f30c85366e52e88fe9b33096447f4d97809a23fa6cacb9d11fd364e3e688fe9b23265447f4d8f8b9a23fa6c6cb2511fd362e3ae88fe9b130cdc47f4d87921623fa6c2c55111fd360e08b88fe9b0320ec47f4d7f91fe07fc2a24d7d91fe0c6c2a24d7b91fe14dc2a24d7991fe2e2c2a24d7791fe0e9c2a24d7591fe26042a24d738c8608940874d718c8611240874d6f8c86006c0874d6d8c862fdc0874d6b91fe241c2164d6991fe15342164d6791fe044c2164d6591fe282c2164d63969a1d426b0c38b0ea1357e4b587509abb16943a84d5b82ea1d426acca770ea1355e35187509aab09d43a84d5390b21d426a8c48d0ea1353e03087509a9b11cc3a84d4b8ea2010c1924d498ea20ec41924d478ea217041924d458ea22a641924d438ea21b2c1924d418ea221d41924d3f89b2043a69ec0a7021d34ee59b810e9a731dd40874d37889e043a69ac021021d34ce419810e9a6310540874d2f93de043a696c52f021d34ae0878b8113fd34a6087839d13fd349e08785b113fd34960878a8b13fd348e08786b113fd3486087828713fd347e087849d13fd3476087806f13fd346e0878bbf13fd3466087890d0859345e08785530859345608781190859344e0878a110859344640e87509a1f0fec3a84d0d93a61d42685c42d0c3e043a684c42d03d2043a683c42d15e6043a682c42d0e56043a681c1210859340650e842c99ff19742164cfd97f210b267dc82d085933e6207842c99ef279c2164cf5885a2a040004cf3885a09f40004cf1885a12540004cef885a019c0004ced885a1f940004ceb885a0f340004ce98b160822673ca5704113396128820899c72e6c1044ce18f92082266fc08f0411337658e820899b70cbc1044cd9920a082266bc54b041133561048c0d0c85334e10488450c8533462128208999f08245878642999b082418e86429997082429f8642999308245c88642998f08241d68642998b08244c48642998708244d18544998308242f08544997f08240d38544997b082455b8544997713941924cb98f060c9265bc355064932d61468544996708240bb89fe9963082453c89fe995f082435289fe995b082413b89fe99572f8c1924ca983660c92653cabf06493296379832499470b141924ca191320c9264fc4df0649327659e832499371df41924c99869e0c9264bc92b06493256192808b0ea1324e1928b1b0ea132463aa8324991f0c941958750991b0c942a3875099170c94501875099130c943248750990f0c941078750990b0c9421a875099070c94004875099030c94605875098ff0c94420875098fb0c94082875098f7145c1924c798c5a27fa63bcb0313fd31d639f89fe98e70c2c4ff4c7191d627fa637c52913fd31b607b89fe98d72df44ff4c698f5e27fa633c06913fd31961e789fe98c727fc44f810e98c327fc058810e98bf27fc5a1810e98bb1e044ff4c5b93fe24c40874c5993fe04d40874c5793fe19ac0874c5593fe11740874c5393fe00ac0874c5193fe2f5c0874c4f93fe0fb40874c4d93fe27140874c4b93fe18440874c4993fe16cc0004c4793fe2a340004c4593fe1ad40004c43864a0ee43a84c4183360c9261fcaa7064930f636d832498770ab41924c39910a0c9261bc4c1064930d6000876313fd30ce2f38000986306b40004c2f8dda0002616c2c1000130ae2288000985300940004c2797a20002612c001149610b2611c0010d0210b2610c2470001307e000898b085930760008a970859306e00086c90859306600084af0859305e0008087085930560008b170859) (ReplayFast.packedGroup 6 0x3bec2b24f7b8e923de65c682950fea13bc7034f77978a2a3a7bacf050af622b45e386bd02062c3408d888304ba1a2436c8555121e108c31d88f70a76260c0c284a900fa07143858b5306ba00f440f851516da05a434a8de3156637c45c48ba7056e3cdc19a4f73832a024c56585091ee328dc4e64f6f8c56082a7b6c94f07313cae6a98d0f1ae635b47954f6b8b4205ba79ccd0f1e713da6798869c9e571efc34b8f2b04013d9e74382069ecb0b4c7b1ca0d0432243c4fa4f599eb2305454785611c1615ec4568bc70d7a040c586811b14193d8666984b49913288c64483449ebf3a246bc841b10720e545bd89710d0639dc6828d091a993d763208cfb06413d6e61b8ecb07ba31ae0e08c6b05a13d666e98a1f0246382c2bd88ad178e1af40818b0d023628327abcf1917113d565b686210af63d4e4568a0d178e046c35e8b0d02053d467368ed1070e1ae473188f29c53305c60a8a0d02362c3408186bd178e22b42bd8e0b1c5215843738a8f0ede3d3e67585b49e9b2e9c70b8f4b8d2a233c18c4f4985b63d1e5e386bd02062c347a2c11b14193d0e49d82b50e22343c74483f30f7e3cd41034f219e42304a79ac42f1e6a08027a0cf3314e53cfe77d8abd0e862eb2701cead13f537c660f8df11c053cf67368343125e12926f1c3fd0fae121434a8b6d119e207c6f14f3b8e2227ea79cc7bf04013cde6778cf31bd53cd6580821c9e67109c6094f31929e2dba797c45709e13cb6580843a9e572dbc4a78c089e5318ac3294f27929e093a792c24f129e18fa791c7b11e43109c00a4f1f98263c762138c049c1f33d46798b89183e314c70185b51c1e133c6f18ab3103e3c6c3eb4e17989631343a38b89103e385a78dcb6d0d293c4e70086210af607f278ccba7056d381e0fe8a3d03d6381a712ce251e32376c28f82731c4a3c4c7838a5b1af635fc6dd83b719923c2c70f86330f66127c37f85731026231c0ae83349e33296c6dd8375199e0eda78bcd791afa3c5623b8255157604a2789ca5b1b6e36ec4608ccd076d376e52d8db31b6e376c78388c1198a332c7884ddb90461614172871306ce11c46ed4f118a060dd46ea8f0f86ce11c2786cf07118138967128a5a9bf735e46be8dfa9c4b35ec6bf833502ba231c40985730dfe127c29884171c4a159a785c2e506ce11c428f848b0d422dcc52d8bed1b663c262c287130a053c1e5e787fe9bab37540e74dd79bae031a782c9d51c0d38060728e009c0b29b47024f038fe62b3a780c0c116a13bfe3c3835a9dfb24dc2bb4efb827e28e277cc675047d3bde23480389deb2f8440c4ef387f22742778c61d03c93bbe57887289ddb0bcc4654eeb8a1e0382774cb670f3d3b9e1be895e9dcb165c0b14ee388fe0152770cba10fa13b7e1de899a9dbb175c0ce4edb95561b7a76cc2b1110d3b5e263809c9dab047450b4ed38cae088a768c445002d3b3e5f988269d9b10244f04ecb95fa1cea764c30311c53b1e3118de49d8b07bc6f24ec395ee3792760c7311bc93afe17d8de49d7b23646f24ebb8fe61b5275cc7f305453ade3f984b89d6b379427487509d67379405e87509ac7358c6f24eb18ce23792757c23b1bc93ab62338de49d5700d46f24ea997ba3792753c8151bc93a961fb8de49d47273c6f24ea18c36379274fc1e11bc93a7619d8de49d3737944888de69d3337942ab8de69d2f379410f8de69d2b37942208de69d2737945f78de69d2337944128de69d1f37942028de69d1b37944ef8de69d1737943138de69d13379445a87509d0f379427b87509d0b1fcc04c4e83964e3792740c75f1bc939fe19c8de49cfb1fcc5f24e7b8fe629aa73cc7f30d2539de3f985ad085939d62438de69ce72ea46f34e718786379a737cde700760c92655ccab1bcd39b66f3881b064939ae5b48de69cd31e846f34e6786fe379a732c9611bcd398e2cc8de69cc305946f34e5f94ce379a72ec6911bcd396e1318de69cb312046f34e579bca20a46f34e559bca102c6f34e5393c6379a728cde70c523792727cde715fe3792726cde7060a3792725cde711ca3792724cde50a4a379a723cde701e23792722cde716f23792721cde707223792720cde7176a379271fcde711a20c9263dcc7b1bcd38f66f383171bc938ee2998de69c7303f46f34e37970a379a71ac7b51bcd38ce1d08de69c6325ec6f34e2f8fe608b2716cb670f3e0422715c79d0c3219bc45282cf146e06544e68a7f0a12024a6fbcdf702d138464ac83349bb337646ea8bcf008219fc1b3837505ca073c3ff8dde9bd324bc6f38cab194e37a2707c3fd19ea33cc6778e0f119e2e2434a8c1f1c061f5c70885b49c53381c700862113aa2db40728695174e378a713cd7f14b61ecc3198d7d1af2389c6ea8bcf1bb235f417281cf1c321ffc1db8ddf0a620dd420b867f0ace0bfc0b98e249c4f0d9c02082ff02e637ee23b8dfb04a938962f282549c3b28946be8e1c9c470bcc4658d671ad628b2710c2bf04a9387e5128e1d9576095270ccdd5179e333466482e5039e1ffc6ee4e1b9c02316462b8c511c36315c6288e0f0632346c68f8e190e8d386e5c48d1d1a460c643a3881f01c938666f5881f056e385e5b68e158d2a2e9a709cdd3143e2f1462d8c5900ee128c54785b5171224642428e119566133a707ce0107fa0394467881f0d2a1d1c5d38d251c1b)) (q (ReplayFast.packedGroup 6 0x99a7b8c0d9114a3dc270dc7b3093e1bfc2b98813118e36e4611833502ba07f436c8f5911061a2406c89cd146e22945e08b83076e386c8408a0ca1273b946b38d6906c142462c68e490f2d41ae76a906aa11f313c62a8e09028622b45e386bd02062c3408d8a0ca11b015c2ee81a31be212145c4508b8dd6159c20b80fb051206fc1ab80330e4a29844ac88c7066a204c70e85730c661bfc3d9849ea113048c2b08a1f151e30546e950879e163fee6fe8f0c9bbf377c7fd508591221282841c689055537761fe8d271a422db4467881f1be538662c28cad196233246668e191bba1e3419180d31ce60832840c90f06ba41fe31d8f939f261c2a83ecee1177233f4356507b9476417a7e9c503118226fc7e94e0987fa2db4467881f1c1141e665b845b024d3c3e6678e191e1e0dd283bc25d0db138566778f5903f9385e6958d291a4e34841fe8de31c2e2acc18c8df1119e38545c44de18102392c4db4dd585ca37547838de0a0eb3b2c0af891b13613e2608d8f88a0e73dec50650718b4210fa837ce010c4215ec0fe506d98721dc44d8506b933e380a834c07513da1bba833c5411d2e2c42637cedb1cda31bc63c86b8986731ec61986bea0bf3b6c736905ea0cb254c3ab8154a0c73bec6d48311015a2eb2830cefb1b520c4459d8bac9ea303a44848c9914763d4282fca211cc61ae282ececf02a9416e7658c9b0d16070282ccaa51211415e172878ca0ab077c4de8b12a0a709547fc8920a0a335946b38280a09f0bbc574881302ba15cc19a86ff1c4e127a826c395180e3602825c1c516a541266a88edb1ac630145398637124a2eb27d3cedb1ac611bc31b4e11884e27e27d9c3b71f660a240df835700661c945308e11118e389c7d34dfd9b6236dc2818dfd06e93f3660b8fcca08f1284822c8910749410e76d8d630bf202b41888637175a41067b5800ea07f15ec7828746a07b00bc3ac8bb89fd3077c7f4503b9ffe331478550398d860c9a800c1df20013e3e6dd8a5b0d423e3c28f4fb78a763edc20e5037921e204c36c88c702b940d622b80dc9f1f36e47c78cc5198e23041ba8f07206711c417283669f1f3f147c750319cea303a710ce21045540b6304902c9edb3db45b7502f8b0a13e4816c713137e378278bcd7f14b6208c28f86a11e2d40ae7718282a053215c15f5027914a04f2812c25d154a0aac7ac868919de0cd26f6cded0c65408e1b4800b19a140865128632a03f367c6d186eea00b1d0c1ec90049feb01fc7fa4fff9ff6147c24586a116e6296c7ff8374a03b3bac218501b9bb6105c3d985310c660edc7e28deca0333bac607501797da03aa80ac62b042d404e2e88908a00b35946b38d691bde40142be4ff59a9e3a1c3a1866d1fea016a808ce1d0c653eb67d68334a01f3bf4459500d8dfe24d41524fc19f82296a805ca0d121e18ea804c0d30a0637543c6500788de01ea802cf2f0f49400e37f857310260bbc04980d917b621f44e68a3715963e7c0ca86850666149c0738deea0030dcc0354fff97da36dc2c288c11ffb26fc27c4ffb8c120b941b3847106e93f9678586eb0ace105c3d985310c660edc5128fe5112937be2cf8d4b02d53f767758fdc9ef719547bd4f7984063de27d8cfb1004537666ec87349c0f0b6c7034ddb9bb637ba7d9cfb306293ebe7d787769ff3376c2f24e259bb638927fbc37512ae11c446e4ff59e820c826eec6091bb93f7e7ef8a489bf7376c6fd4f9796e62fb41ba4f4784ba1b642aa842311ee260c25485fd1e8e3e5c1ae88830d2a1a2419a8f371e32383a7f9c3351fe31a244414fef884e1a127f6c9af1fd716840014ce39dea205c671823c9fd329640354fe78932049a7f2cdb51b76140c1ba8a5b0e26215c2c28bed16e53eb624f8fac9fc727342844fe18bea24d27efc8c1137e22da7eeccbd198200127edc0f91fb3060c2174f8d9dd23e327a3cf471c0d3f5e2ad870504c13f5621387b09f8b332c6da8db91b76140c4608fc514b53f4e45b8b73149227726efc60909f21c4c4df8dde9fa316146eec4f90e2626fc6ee4fcf975e0afc12a4fcd9dc6218a7c0cb211f013f2e2138b3e9cfb341473e4f0b9e160dd27e4c8dd12ad3d261ae881e9f1f3e3c1ba4f819d123b1c4e58f809f47204c7d14f559c0e3d547028f4911e53f1e1848b7e9f8b3c1c35087130a3e16144114fc390ae22527e0c51f0d413d167a28b0c9f7f3ad45284f499c063d2420e4e039d0e380a7deca2d094e3eee22b83509f730d740c2807d0e153ede0c2807d15a1379e76b8de69bcb3bb40a74ce997062f02672cce519d2379e26488891bce05e46f24fb59dda092a7d9cc011f630d1c7d7c1ab1bb7376c6ec82fe9f3f03644e68f9f146d3eb637f815d0ae63eae40988c69f5314541fe835d1f2b3e543854fa79026127c7d2c6ff0ae5387e70f89f100953e8e17780929baf11c46eb80d29f432c044b34f9f8dfe2b2c2b9819510263e6c177833301253e7631587ea9f372e6474d87c69f3323dc4c14f9796da18842bd8ad11f2b01f45068185121e18ec29d4f938a76061403e4f9188ae06ba7c7cdb51b76140c6feca5b1baa37f43504f479e8e0b6a7c6cd191ad635c41084f8b82522c227c4cb0d1f0f22b408186bd178d3e1649086329bb709cc0b98ddb0a3d3e0e1248d4c9f03025c5dc8f6d10fd3dfe6cf844c9efb) (q (ReplayFast.packedGroup 6 0x18cc574904f02ba387619a8f8f1c39431e51d8c9920bd4316161834d1ba9430e2e48a3710ce229285ece3f187e00447174f15824a04b40aa50899cee115c4b84f77853638cc3dc865f16c231c443987b9186e326c4d84c1b9dca05127a7c76f068215847a78c1b182e3dda7a7cf4f2111412e47b89830952412a7f3c0331ea30d5c0df90bb851239d607d8ddb082d3fde845876114193dee7bd8a0ca17f105c2984f89941a3e247894f078fda338e05d90b78cde3ece30c90738f3a374e6e984bf20e5422e0cc90b9a172422c8438fb2a1733e3c8454dd380a2220c23d8dd2a0f741ec441868919ea0cd2705c1fd19da382a83dc1fd19da3d626e9ce150669377e4118ddf0b093fc679b8334984b30947f88dd2984b33cc19a4f1983fa33ac705d0890af6382a6e9c1fd19d63d626ffcdff1ba5406e6638ccf2035423e707908f0d29383e7078f19184a305c7ba4e0f983e37ec5c44f75978a37aa6fdcdfb1eea043c563842c9eeb3dd44ff89c9021d3dd60008ae5085937ee6fd8f7500021c7c2164f7593fe0fc40874dfb821e06e42165025a04a07f2816cc971daa31ec57a8e5b0d7d3c5e01e88cea16b3bfc18f4df19e6e0adc67a8cf30fae2e9c5598df1171137566ea88db1baa385444180510f3a186433780bb0fda348485a83b7073e2c2478b8585205a2e4c6fd863317062f044528a37139a036412e86d91a363cdc15b8cf519e62834487863b0a7606140fe807d1f523dd438581690e8e0d748468e0f174e167470a8aa520f62422860ccef2112382c2bd81fc9c433bdc5a5507b96e2147447987b9194a41ea6eacd331ba940b681684f89bab385444180510f3a186433780bb0fda348485a83b7073e35fc52d8dd506ce37ec4f8804b16123c5c2c28d7d1c42215c86090b92182385444180510f3a186433780bb0fda348485a83b7073e35fc6ea8dfb13e2012c3198b831782229451b89cd01b2097455286d907ea0b3c5848f170f1a16146de86cd072a11d43d28f37056e33d467990b719c6385412e8aa50db23c5c2c284f91a363cdc15b8cf519e63c1c4df871305362c5428187a90cd22f54506890901a6243c85f863b0a763b4407487a7030a07f403e8fa91eea1c2c0b4874706ba423470787b9174e2b542ce88f3025a38d411e8c750f2d338e4608cc515c20fac2818a0d01a62424389890f217e182431d85a7162a14ec76880e90f4e06140fe807d1f521c2c0b4835d211a383c3dc8ba715aa1674671812d11e542e685c8ccb0c1e3fda85cc8c11e0e1c4c2818cc708b63fda860ce15110601443ce86190cde02ec3f68d21216a0edc1cf8d7f1bf627c4025863317062f044528a37139a03641fa82cf16123c5c2c28dbd0d9a0e5423a87a5218242dc85c8e751c2a097455286d91e2e161468d8f37056e33d46798cc50a062834389890f0c1218ec5c98b150a7606140fe807d1f523dd438581690e8e0d7484687671c1e42ec5d387b90b3a3d4273ac8c11e0e39d43898cbb0a05430670a888300a21e7430c866f01761fb469090b5076e0e7c6bf8a5b1baa0d9c6fd89f1009618cc5c18bc1114a28dc4e680d907ea0b3c5848f170b0a35f471088571b7a1b341ca84750f4a35a46b290c11c2a220c028879d0c3219bc05d87ed1a4242d41db839f1afe296c6ea83671bf618cc5c18bc1114a28dc1fa8b091e2e16146be8d791c42215c6de86cd072a1e946b48d65217221f46f78d111dce09ac64a8fe70e26140c663837508e2147c3508f14a18343044608cc5217a140c43e8def0e263444773826b192a3f9a860cf071cea1c4c2818cc7196e3fda7f3c6091e0e27f44608ccb06ea11c446e8fe6a17f35ac6b281951d063b042e24fe792ae32747f34e7589f235ac6b28f07137e1c4c42685031cde3d8472b8e75032a3a0c2e250bd9e2e16146bf8a5b1afa388442b8d1b19ea33cc6628ccb0a060dd4506871308e2182446e8b1512ae1c3c0fe8f750e8e1d9c7688036a177246c56a8036a173385444180510f3a186433780bb0fda348485a83b7073e35fc6fd89f1009618cc5c18bc1114a28dc4e680d9059e2c2478b85851b7a1b341ca84751a3635ac6b28cf519e61ea44d285a70a0606543898f9b0c123c1c7778b15118228340fe8f750e8e1d9c7688bdea16f35a46b2887d1a2236a413550b59a3633242818e15110601443ce86190cde02ec3f68ccd141a230485a8f0716121c4c2c28f16a16b348468f8d1d12f20e7c5e083b7114a315c0fe8a370e8e273406c8f74a1673b9433c50b18ec2108a843cccf199a332484350af9832305c3f7836905923172856ced7155942ae780889c9c03380418c4df39a0e342437750539af235f482984769eab39b40a08c9905213d1e67783350d12220c76781fd1e8e3d54558841c9e0b41bc0fe857b0c423c145b687471c0a312c47987a706313c4e0fe8d271a4215ec7898f051be5383670b8e0ca08b411426a4f7982363de2854cd0f1b5235843df8201078a3e8410e4f4d98be09fa6f1c3fd0a2a05a46f1908906821b9c0d18deb19e2347c6928f4d1711429e6798cf5211a3cda81bc7b300fa127c0c286ff0a7615cc81b863aa14b32cc6568cb90c72178a851cba70dcd42865ad88771921427e36185b8a13b16e4361897ea1373b5c370509992f22f0284bc8a5146d425663d82969baf375c1ba50818fe6) (ReplayFast.packedGroup 6 0x33428dac64d19a146ce29a8cb4a3632fd472951af875e394a8d6c29f192146ae2df8c90a3532fec83751a7889641ba8d2c17d1e99468e2d78f4ca34325cc7a6519f8d563d328cec6c71e99466e5618c5ca33306d462e51978bde31728cac05f1bc5464e4918e2ea323198c717518f810a38ba8c6c18f1b79462e1d98dbca313170c6de518781aa056a8c2ca0f1b01460e3b28e9ca303130c74e517f949a35328bec1f91a5945ee3a28d2ca2f32c1c69651778142308a8bac33f184545ce39e8e76a2e327745b9516f975e22528b6c22b161145ae4e680d8a2d315542115167942618ea8b2c51502d1381e5e38e069bff17746ff5163956637fe2678dfea2c33c347854ff59daa3fd2824cefb20913d4676a8f50a2bf2ecc77d8da9130e41227f4cee11fd140f6770903ca0cb3b3c832506d9d9641b2635cecb18d5418e6aa90629dcb3b5c73182410c6a1b8283ccefb20f1401e77a9006a00b3b9480250319dd640c28aeceed149d456e776894ca2b33bac00251579dde03ca8aaceef11cd454e77d8baca2a33bec42a514f9df61f6a8a6cefb0911452e77a807aa2933b941b051479dca15f28a2cee5127d450e7728a40a2833b3c5b0513f9dde0c1a89ecc95151144ee77386c4a2733c045a051379dae058289acecb136144ce7688624a2633bb4013512f9dae298a896ced70d1944ae7678952a2533bfc3005127997a09b2892ceeb0b89448e77f88faa2433bac4c7511f9dd6064288eceeb0769446e76780b8a2333bb451651179dda116288aceed0261444e7768232a2233b8424b510f9dc22ee2886cee10501442e770806aa2133b843564c239846157a883ceff1795441676b82b2a2073b5c0cf51019e02138a87fcef70c2543f677b89c6a1f73bfc3a650f99dfe042a87bced117d543d676889daa1e73b4420050f19dea2f7a877cecf02a943b67678370a1d73bd411e50e99dea19ca873ceeb0419439677f83daa1c73bfc3fc50e19dc202d286fcee109cd43767708b48a1b73b8416650d99cae276286bcee50a35435677d8126a1a73bec33050d19e02123a867cf0100c543367808a7aa1973bd440b50c99dea00da712cee70e9537e676582d09f7b3b844514fe79df624726eececb1599378e61189a6a0df31844f450379d9617da853cecb0e01387676581c09beb3b94397508d9dca235a7d4ce89012d38a6770885ea0a73bec02d4ddb9d96080283fce6d20fd406e6b68ef1155d3d866b78ef311993d5676d8f5498673b546194f4d99563d3270cceeb1c31425676a9094a0a33b848284ce59dae3392701ced51c0537a676d8de89f373bac7cd50679dfe419a742cd131d0938be71f8e2e9cdf39bc7b04de19dfe3782848cecf2121322677d8c889eb732a47ad506b9ab241aa7f2d01b1fc93f166638fc49bf737ec2514f599eb2376c47f8a850c85376e6ed8209168e190a6edc545027223fa7accf591bb6151451888fe9bb7082405986429eb323fc0bf86429eef3bac6568cb1083e38ec3224e0d9df60f127a8cc7b1cce2f227dcc195159628da70bc5a10e1941fe76d807905aa1ae2704cdf10d2a38241ae81fc9fe33b5c4ae4f179dae164a7fbcff7084623dc4c184a9038a07f45a98df10d2a349c6908c4f18aa0c6478b87469f133e244418a0d04ba1a2436c8ff120fe243c15b81690c76385c29d8fb903f93cee7438ed5056a3cea85ecc57053602147198f15217a41944e089271ea238347bb81fd1e0e374c1cf89f11eb2376c41a4f5997062f044528a37139a036428480930dca3d64441868920a60cd27bbcf771c52220c0fe8fa901b2273451b88a517822e0c6ed88349f530974612907b0d121b647f88fa902d24232706cddb076e20d46958f890f663fdc441849f0846383437f88f701b207f42b98983139a204c2548a3705de0714452809316a62f046fa897902d227c470e8f4f1fee108c47b8983095207145a98df502d21b9c8539037066938767bb86e51bd60adc81b8e1c9ea33d3c85c8f511cea2e4c8638e33053641947778c19009641bc7bb86e71c52220c0fe8de31a5234ac6b68d6f1ae228347068b891fee2e9c211869511ee37744c1835d09521c2c0e2807d16a606146fa853b02d218ec853908d121e0cd46f586d90ba233f467c815d1fce24244638093102611942b9887d0dfe2a4c35990071f7a17226f1cb93218e41bc7bb804b1c5207f462b8c19076e378c85c8c4b02d23ea42e889091fee108c47b8983095207145a98be70e5a236c18c4de3a14e378c19a815d118e204c2b986ff093e14c46ed84169bc71b6455289091bc63d3c0fe86e7183233b45c48ba70d2a312c506890f0c7614ec0c2807d0e160d741fe88cf11b60c6281bca0d1c2e0d746ed870b106a40da78ecf1d13f1378e6f1835d0e1601f40c2853b0c76243c506507f941a37d4487907f127938a671481fca0df012c837851d009541be625831920de07c44844e0d941a097434486d9066a243c0fe8df10c761a5429d8fb91bb9413e6029025884e2322837d0b91ef641bc4568bc70d7a040c5868c570ba240948278fe7154a046c506504f81261b948278aa503fa3ea40b48a0d121e18ec29d818500fa1c2c1ae83fd119e1a546f8833502ba231c40985730dfe127c80d8e0d1bf23892706c3b71a563832827c11b14193f9e7f382ef102615cc37f849f0f66)))) (q (q (ReplayFast.packedGroup 6 0x3d5a983cc5918a23c6c70093059a3e34747ab8f74a607315c62c90a31e923c6a781cbc500ee3c0a82fc6e91d96329482f904713613fd677d8ff49f0336947c04f439d963b547a1516380ee16d45478b89090a458a6ffc0770b6a2a3c3dc80571bfd4c067368edb08d61ae2821cefb1aaa410a800c5db1dc24002795cecb1b523caa79fcda71aaa3cfa97fce410d86216c3f052fd9c82040453e87e0a5f739045a786a70fc14be63278afb01d94bde22b852101d94bd672086d109221f827dfccd3129e161c7df50d9929e208486c52f3929e237c07652f19c8209e43f052ef99a60dac7df52ed99a603247df52eb99a61e4c7df52e9848a436289ecd9d12ee44f2973c73701d941864c38d5520c142964588c3f21493cd66ac8ed51d5e343c7438ecb0faa16ec51a8f35064141567438ed50bb64152972cd151d9a0de2971cefd03954b8676f8d6703b54b7e63d8ed510dd4b7663d8ed517913cf66538edb1e794b6e76f8158a5b33b7408a502b996640aa96bccad1de2101a96acedf04ad4b4e7798caf0ba94b467798caf0db94b3e76c88a8a59b3bc46b686e2a5973b346238a08a5933b346238330a58f39b476d886aa58b39b476d8078a58739b476d84a4a58331ec76a8bc8a57f31ec76a86bea57b39b476d8290a57739b476d86b8a5733b4c51f4ee99dd235c432552b79db6358c31b4f7f9df23dfa95acef31ade1442959ce871daa27ea7b3ced51ecd4ac67438ed516253d7676a8e871eb94abe76a8e8706414ab676a8e870c813ce66b08ecb1e713b8e6b48ee31ae623b2955cd691dc635cc1864e7d9886168433b8e7ca55301dc2da8a8f0fae458a742ce3d129e22047424e2d9886253c2368e7c989331247164ebb9dba359475d4eb79dba359475b4eb99dba359475c4fcd99663f32953cc95112206dc45052a5992a2d3c2f888a0a547325436886fb11414a8664a8ac511414a7e64a82cb1141449e72b86c302da449a94ece570da229c4893529b9cae1a648934fa98b421b5c7d45299884e0aa47d45297929e21fc7d45295897a3ea2949c1971f51422e506821921161d8441f4f79941a3de410c50b1941a422c8584f99883a3e6425485fc9c0f107470381030d793d260fe8f490e8d40fe81f81fca097412c0fe529183fa0d741fe528f83fa15ec310528d863223cc396859c9c0b0c6447988cf1c094a2e18c872d02d1405e1ba901712ad40ce81983749ef70dd420183889f5f11dc025892113e142fe23b83b71f5e42fa813c47700963ebc41a4f859f0a11da7c5cf8b08ed338e1db85c919c62e0c0384fb1876e012c7d885309fc30edc2b390be99d333a41db4f079e0e0e7c1db50bb832a0a9485d8fe0a16f42dc16781949f670a948138fb2a1070cd448490831ef53eae19a8fab02b94a2601e8746a50f140c0698713128d3f7e7ef85029ffb034c4608ffd128d415e82b80d29ceb39d435985c8a50b219c2e4528390fa2f6c06c5073a0e60fd443e4fe381263f8c6e9502994b640a412a4dd994b6255c6ec86a09f873f0c52d528194b60174054527f957609527fccff904a949f60258567106949ee0258a2513e1404e4ab89dd01d542e685c9012996b22445c38cb4992322443678c909bc722445d88de29c5f22442b48e2ea4f3224425d52779122135293ac89100b149ce4488bbaa4e322444c2526f8d861edc65a4e538d86111c729526d8d8604ac717526b8d8600b2934c6c30fcd499e3618094a4cb1b0c17552638d860a826dec183131a36f26c0c1830ca23602930c1831821497e0c18726a4bb060c3ee525b8b421e6c0ad52598b42086c6c04d4d8b4205346a64e778b4223a473b52578b42012292ac5a10791494e2d08512a4a3168428c524f884e0ddc0ad524d884e10f46c04c23884e1db4611524b884e03d473b5249884e0f7a923c42713c949162138902a487109c0715241820228647294c5d820226ac62e4f4d82020e5c7a6523f82020d24717523d8202076291dc101051533465a78a0719a148e65a780ff196948de5a786591ca548d65a78a9d192139be5a785c71cdd48ce5a785eca4632d3c22f522f969e0aea916cb4f174548ae5a787baa4532d3c1d44e9d8c9e0abc74e52278c9e252c6a64d2d8c9e18c469652258c9e133461152238c9e07cc73b52218c9e251290fc64f05e948763278aeca437115c3668dbca433115c2c8815aa42f115c4788d2ca42b115c48b8c22a427115c302521188ae08a2907c45703cd483622b8b04a417115c405520988ae141a903c79512fa32d2837c795082241ba902c79505923172901c795078e378a610c79512923082900c795133147fe3ca8b5ca3fb1e541ff51fb8f2a2a1a8fcc7950f3147de3ca8706a3eb1e5425b51f38f2a17628f8c7950ccd47be3ca8788a3db1b4421b8cd0a3d71b441d18cb4a3d31b4400c8e52a3cf1b4437c8c5ca3cb1b443c78c20a3c71b445418f4ca3c31b445138e2ea3bf1b445f851dd8da21f628edc6d11645476647982f70705475e47985150b3947564798b6d1c093d3e5c487b9090a068a851cb890f72428c7a751d3929e2a6c6de51d1929e004c6c051cf929e2ca474e51cd929e1a0c6a651cb929e0c4c69651c9929e1eb473b51c7929e26728e2c94f0a91470e4a781f4a383253c3e551bf932239ba8dec8791cdd46ee4268e6ea373044466851b78426) (q (ReplayFast.packedGroup 6 0x3f6c95753ef9fb2234a9f1d3bf27724cc49f14fd18c1219a41f58fd0a7db35fc7e08ddf10e632946fc53eb9b523fd29f4cd7f1f82377c8438df11e364fa47a48f9320161b6412e916b212e4f9467453e990e632940af90a6a7cb35f46bc93e4a7cf34846be8d7920161b6412e916b212e33a49f2cff91f094f8e6908d7f1bbe3f0480590110db24f866748f719ee209729efd3bf277237c462b931719e24c8499892891cc621cc5c9916527b2329495d8add214d4f767c99290a7b7346c6f88f1b1e92402c7c94f6d9eda44229ecccf51e6e33bc6ffcf4f1832307460f8dfea7af38cc9de53d59c2a1b649ea9058a7774a448058f92a7ab317c6f88d7f1f82402c6ef8f9317264a4470490c723ad4f366978d3318be348467a8d7f1e6e236c3d380e9267e421c7e08ddf10e64f349ea93cf19d2425c8b5825d0db2402c7c992911c12459462993bb1e9d4ebe7fc8faea7ab35fc7e08ddf10e6208c8438d211c4e317c7778cf51ad6359479b812d17a602ac9e98dd727aa3e6c76093af250a425c8b5825d0db2402c7c992911c12459462993bb1e9d4f566bf8fc1025a377c4398d211c4e127c62f8cf51e6e3ee48b5825d0db2402c7c992911c12459462993bb1e9d3c766a88eab148a1dec85a8f1d27314f4e6908d7d1ad635946bc8cc719963fe498d8f85266e338c6a4cd491f354f366f891d72162412c68d928917ce47649e653d19ff23e129e7cd7d26754f3679b8cf518a63d3c9e2cd7f1f82377c43993c5190e057c85353cb867a218486b53c99f8e494c6b38d6519de41449e3d109070239ea9e2cd7f1f82377c43992eea7873e4c83bd16b20ee402a99bce27093e385485b8fb9266e33a26a4cec1275d4eee64d815f214d4bbe64d815f1bb94cfe9df8d7d1af24cfa9d7c4751f76054c9308fef0b123acc67a8eab275e0d945228dd50de24bbc6a493baa75f3aac9d790b51b921bc46ea53c1a77e35f493f927aa77f385484c8f07212e4cda9dec639231d4eee74e92f79c824bda9dcd16d1afa35fc81453b7a2824ed6932897ea7670b8c95653b19b5a02447d453af9ad6359c88a53ad8cb626d48a553ab9a4a348c8e453a99aea3e129d3ce3522554e9684386eaa747328c653938f1f6d4e865e280771bf6488a9cfceaf25594e769af8b7123ad4e6e5f49102a73317e495b53979a3e347473b5305a3ae4c14702539595ae4ab29c9cc5118ae3d24700539188d64af29c7d0b92015382e693921a9e33430478c8e0b23914e36947903f23aa346c5988e00a71735549c4c74322a545764e182351ff53d6615a8ab123ae428a964cfe3212e1ecc674849f1f123e947d1537396e229d49c3cf491c013dce947903f1a3638026e9cdd3002218e47b94e2b9c56374a9c2cb5f25c54dae6128ff3211e420c9b5934720f63d5c6f58f75270a3d147c35385986e3fcc9479385251e30dc7f993870e22353c76a928f265630dc71f8c151cda3e2462584d11c6e40fc276937310e61fbc4348bc31bbe47d48ff922b23c64b149618e551cb2398c76c814102a23de496491d5246a265c5588f4719be4dbc2148feb19a23b7c81a89af198232fc7ac8ff1225a3f047478d9924fe446c8108eef16be4574671537389da38dc26887111a9e3b547838c371c7e39b489a8df915ba25449618b9303020e942db897f1bbe38bc64891df23c6499466f92a70ff64b5c4fb884726e247547568ab11e8e173c9b784291f2240d49b98cc3240d4dce8f48e591ef20f5c896901f1b323f0453a9372a70f380468d903f0ac628ec0af92c3074a421489a5385a70a30dc2b18a3b02be4b0c9ba83a4a70b40fc68d8e0109a23d147038e61258a0e94938937aa65b4a4499653839cc24afa9c0d36d1c054dfe7cb8fc2a6fb425c7d981571fc54dee8429379a57e4dde45d9134a6eb421489a5373a4fe49ea9b8ce6321dd4dbe7a385cf26db4854214536b9e8a3e1c9478f1aa6d31a2c8b15367a26a4d9645d93639cc24afa9b0c1ed257d459e78d91671f264d7c68d8f48a6bf4a447a5535d997246aa9adcc9b172621cc9acd13515ba4b0a9abcfa522d64a0c9a993411f714d565c9818d1cc24af406592bea6a73e948b5928300223ee29a5d29126954d466a7934f9d5e3d729a6d03f251e312c700534b9c0a4d0c8ea53499aa63abc79d5347983230749a2cbc525514d0e6258f489e0f4264783909722d63e22737c7391cdd4d0661f8e3b231d40be304902ea67f49fc7c5533d9e12332c786533b9ff249f299ccf451f0d4cde8b59328a66b255488c5333a662333c6668cc922de3f0c7bd8db31b6e3f7a998d309199e3e5a997d29118ae31449965311996632b49889282a1d332b465790eb109e43a2996d1d51c0a346c7a4532b98ae40fc6288d1b251e3802994c25d1fe61b64993cf95261d4c966f891d0a6334c64788532398a2380498b8c5725123d2c6f88fab1e921b647ca5321a62e315c94491d523ae3d246f8931f9f263eac98a531d999a332498dd05720124c666d88f0c99e342e48058f9318ae314478d930da61a3d22851d0a319e21ee43eb81a299e333b46788deaa62f42c482553158db2402a989cea725654c460d48c8f15714c3e62b8c511c114c369488d1b1e95316662d8c591bf64c2e1478f02a613333466486091fa14c1e9838c5918ae31449488f491a4a348c68d8f751e96) (ReplayFast.packedGroup 6 0x3c7634f8f1d251a3aac0558dd6a78b42c482593c525113c76858904b17ce389c24f90971dde37c46b58d651a7a34e469f869f251a04b45e980ab1f724a146eb8e231d82226c3bf90151e4e3e6c78e8dc31aa24ada78ecd7f1e3a474aa17d0a72162412c4b4815f251150b63a19146a8574f34a149415202242c48258be71f1e389c24f8d7f1f82425c7778d6b1aca45949458c4b251234f469c8d3f0d3e25a48ec93cf025a2f4c0558fb9250a375c7118eab1d82354478e889b0efe405479391d3256e370c7cd50618c1e116c517931aa42f3e4c9f3887304be429a9f8cd671aca4fc4888503790c24352853d0a7190e40da9f3d3bf277235fc6ef93311f82402c80886d904ba45ac84b8ce91b6a36e48175051a77e4ee49e69429282a3e5c7778e151be235fc987929126be4c9c8b28d271a7a34e469f93d9187241449e69429252245949ec8df126be21cc64d8f50a0a318246ef8fc1202233a484b916b04ba416434f896923ae4f047188bd30156414467190571de2388c75591e311362f0c80a8f51192632a495b83cb1f9150566f88d7f199e4cfc9fe8f8f1f8233a46ef909710e645ac12e86d920163e4c948935f22ca4f6464d8f51987237e2a14d3cd277e38546f88d7d1afe35e499f90871f1e3f046ef9429197a330c9fe8ff919d2425c8b5825d0db2402c7c9935f264e508c6558e310b4605c47d790591ea2398c7788c8b235d50a699f90871f1e35fc7e093cd28523c448198dfd1e1a50547c9900b0db209748b5909727ca33a2645cc8b23394fe60a092c2a2bb35fc7e090331bfa3c346ef8b931cc6326483f54159afe3f046ef8b931f1e389c24f8df126be4c9ca1185a302e250547318c9920fd50567188fa51dde38546b58d692172416412e916b212e503c9e7812d16724fa47dc8fa325061daca0a54299afe4cfc7e090331f1e421c9e68cc51e1a5004a148f931c2a35f46bc932702e242e482c825d22d6425c9e8940ea85342c48258e27093e3bbc6f88cf519e6402c9c786d902e20bf40f8825d22fa501c8b59261212e33a49e7812d17a602ac7dc92851bae3b045228eab0ef642d2a00cc991afe3f04858904b17ce377c5c98df128023bc4a1492c52586392c7248e632376323c8ce8f4b251a28ec1389288a80335fc7e090331bbe2e4c7c790871be25004210915d2162412c5f38ddf1726389c24f8df119ea33cc8b5909719d24f3c33492c51c9639247308e6328463e649fc917b04e24f9c946515d84ba1b648058f9326be508c7188e63258a19a48ae8cdb279e37648ce8ce90f7e310484b9072a80335fc7e09033198a3c34858904b1bbe2e4c7c78e27093e3bbc6f88cf51ad633cc6b29401242e42c48258be71c4e127c7d28ddf172637c467a8cf31ad2359433492c51c92398473194231f263e6480586d904ba4fe4073917b04e24a349f49424a42f4f3c39985a3264e485ca038f9308ea129c731900b1f364b1436c8f0104ba452c8b58265212e3ee44e09284a80335fc7e08ddf1f1e421c674909722d6097436c900b1f264c9c2d18f5128013da639c941ca85335fc7e09033198a3c34858904b1bbe3e3c8438df11e0219a48ae8dd9285242c48258e27093e3e945c98df119ea33cc7b48f9320161b6412e916b212e33a49e785a322f23dac830941d1e96431c9444f699ac237c46b48d6526be4c9c71885a3233a4f3c6218c4119d2425c18890730f7e36a45378f6922a550a6a118f9320161b6412e916b212e33a49e794278e66168ca035061a0c24a0aa12cdef2505508e6f89291264e09c48eb54219cc6326483f541f8b464c9c7c987b3093e3e949918d6d19d2425c8b5825d0db2402aa0ece3118824672a0dccbb23755066724919ca82f4b1464f900b1f6d4fee7e3846327f550562dd9002a82736e46da90332823502478853279be2503478d4f519c2a503c84b916b26523e24138900b27ba3d42a07d40f1a4e4c9c674540f9be23c6c8058f93281b3d24625935ea817402482b9409998a3c32a03cbe7251a475c6259288a7ef433495b4f5199d2425c7778df11ad635a46b291d71e9604b459c8e31266e4b247cd8a5524a24fa483985bb1bdd4fa66208b7523394f9e077919d191e46eaa02cc9914764b0aa01cf0d1e11414670a93291f123bbc6b58d65025a2f4c99b8ce31f36388c7dd8474a79b348462f8d33279a414428e838728064cfca028f92a0a34f346908c5f1c2a37c46bf90512162412c68d92911f264a2462b93e6a0a345949ec9051267e346c69093e8a0a341649c78cf104ba3e4c8b58e09212e33a48088fc11bbe21cc64d93f2a7f345ac7d28eef1ad635947ea8fef1f363ee43328a2b1f464fe46eb5405a10e4f9aa01ce151be235fc98792911c12475ca018eef025a2ce49ff933f1c2a35fc7e08ddf172650146bf8fc11bbe2e4c0c68e27093e3e948608d671ad635948b58fa31f723e6c52a8fc720a2166c3ea91091dee3d447db90c7271d41468b58d7f1f82377c4fe8fa51ace359482891110b7614f42558ef727ee4a0aa02c25d218e4162a01d3c1279e3f046748ddf212e2e4c8b5825d218e4162a00d3bf1afa35e47fc8faea7ff4ff49878e1519d2425c8b5825d193241629fecd7d1af24f429fdcd671aca44442cd9108a7f3359c6b287d5146a44429fbcdd9201a4fd665c88611ef94fce0af90a6a7e3))) (q (ReplayFast.packedGroup 6 0x45e48b28fc71c2e3d3c6528c39285a3e8c8869109174a3bdca1953fb9ff64a2469c8d3f27f634ec69f8d3922d6425c8088f8f1c4e127c7d293cd1dce3bbc8288be71ace35ac6b48d6523b234ec8b590111f1e389c24f8fa5271e4f347738eef1afe329461c943507ba0d8ca1692831bb240345698da91aaa1d0ca149004a3b34f648ec892708aa3ee49428e23015e1dfc70b8f27228a3e6c806865b04864a0a9fdcfa3279229540578e23250a4c5c9fd93d923b22704a0e8fb8a7a7097436c900b1f264a449938a751ff54fee8b590111f1e389c24f8fa51afe3f046ef938f279a3b9c7778c39286a4a0ca1293e19de2196c8ce8e391f714c5e6b38d6519de4c5aa14cfa105ae454a7fdcd7f1f82377c5c99033189a37c467a8f3722ca475c7a78e311cc6329461c919d258a41fc66d8ffaa86750cc7cc542d9afe3f046ef88731f1e389c24f8ee71ace35a41ee8363226a37648068ec928594e3e9c79428a86f05c499154299be24d7c83b8f92a7ff1e947979144a877452c798886ca71f4f349df8e151afa35fc6bc8d21271e333c99f93fd1ff233a47e090971bbe45ac5c9825d0db2402c7c9929122ca50ec28e838701d23ebc82c81e327fd4e3e6908e151be24e3c8089429286e50ec074905919e24f829c7cd211c4e127c7d28d33279a3b9c7778e151be235fc6b58d691aca421c7e09429286e50ec28e838701d241649c7825d1f2645ac948909723ae33a49e78ac9025a02ac7d190031f72375c3878f9b1bb24fec52a53ff9db637c494891d71cc64ffc9625437a2ca4a447c98d211a3642c4825928918ae402c36c825d22d6425c9fe8ce8a87750a49e68df127b250ec9af8f9320ef4cfc9fe942b212e41daa1dceef277e38546f88d7d1afe35e46998d2f2876421c7e0943710464ff47fc942b212e45ac12e86d920b2402c46d87a71f263ebc94891d7025a2f4c05593d2a86f34bc6998d211dce3bbc70a8df11ace35ac6b28cef210e50dc6bf8fc1210e3484713849f1f4a34cc7738eef1ace35ac6b2916b212e33a47fb916b212e3484713849f1f4a34cc7738eef1be235ac6b282e115aa051c7d193cf201a2dc446d93c9271e295435d8f931f364a447dc91d7069627046eb90c525093fdea1282f901ce3f547f78f9b1f723fdc90f8d211c4e127c7d28eef1be2359c6b28cef16e2236c9c78f9325224e7449393c71f453fde9e789b90ff628ac7d18dd91fee375aa1bc25d0db2416480588db0f4e3e4c94891d7286e50e46bf8fc11dce3bbc6b38d6513721fec0968bd3015637646eb8d491fc64f142318f6ca8734f3ca159097278a0be4073921f1faa3fbc7cd90b7124e4f1c964543b9a6634847738eef1c2a359c6b28cef202250ec80890b120963484713849f1a66346c7738eef1be235ac6b4916b212e33a462b8cf12512236c3d391d7278226e456a9438a8770974994905919d2236c3d39097278226e456a92c9278a4c5e17c931701cd50e609690029a933484713849f1ad6359484b8fb91a924a12a1bcd7f1f82421c7738eef1ace35ac6b281c905c22b546ec93cf28564b249e48a5510923e6c85b834b1382375c6718eab0796118c884906721f20e645228ebd23a53fde2319108a8534f349df8df11afa35fc6bc933f27fa3fe47e0942b1bbe425c5c9916b04ba1b648058f9326be3824a148b711fee3ebaa1acd3b1a7e45ac7d28ee71ace35a46b28cef05c22b540a38fa3279e403490bca75228a071c16e9317a43e3f549e3d3c722194f166b48d651bde41ca709cfb72867398496050c5a18a120c8a54f1d90e6329461d815f22693fde0f19404a84b35a46b29424a8532e4c6f892911c12431c8eb53cda79a50a47fb8f1d1fa245949488f9320161b6412e916b212e414478e8c4b22ca4a246938c5127ca33a27e8cc51277e4ee4a0a8f971be235fc9ec8ca518723d4443987ef10d22f0c6ef93e724563f047c99291264e33448eb8a7527823f4496292c31c92478c0778141204533469158c511c62398c8f192c520fe336c66853f19afe3f049df93b91f2e3e4c9f38b9327e237a49628dd91926327c7cc8ead174a50ca9f8ce551cca39846eb8f99146a353c5d293f0a83b3e6c778865b283a4a0a78ed3cd1be24d7c7c98f1d279a3fdca14941520a24efc9dc8f971be24d7c7c993e710e62f9c94593d922d6384c84b4f1d84ba1b64805542fa2363a6c87c542ba10e3e3c6744e13994a2f9c9458df11e96429c9f98df9251230dc693868b1c264f946745051a162412a7fbcff720a250ac7c9525da4ba2b4aa15c25d0db2402a7fbd3bf27724f34a1494151f2e41447c993e7162a3bbc6f8916b212e3fdc8288f93271e50a49df93b9279a50547cb8f9327ce45aca1593d910e650bc64d8f50a85f50a49df93b9279a50547cb8f9327ce45aca1593d9202242c48258be71f1e35fc7e088731be23d2ca1793cf1e3a4f127fbc7b3281e3fdc24f90b9195e31446569087262e3e945f393231a7a34e469f869f12d24a349e08bd301564324942931d1e02388c755889b202a354495b4ff7a2d6425c9df93b9279a50a4a0a8f9720a23e4c9f388731be233a46938ff72162412c5f392172162412c9df93b9279a50a4a0a8f971f264f9c4398c4b251245949ec8c9b1ea1485e7a5928b25124f646299217051e30dc97754338cda4fc2a18c1b122a5) (q (ReplayFast.packedGroup 6 0x44cc84b916b04ba1b648058c411afe29d49e08fc11bbe063470993cf1c5544ce89991d7242e38c4731849321de42dc45e88e123c54f3e71c88e123393c769f68c4b1be23c6c7a490771f2533c6345906ca81f169c80c53eda7ca4a2c9ec8df127da503c9f2928b27b24fb456a9077194a30ec9c78df11afe3e4c948935f1c1233c47c98f1d1c1133c66ef8fc127822dc48eb8cf11cc631dc63892bb276a4242678d13520be01cc63992652121503e85c940f15aa30ec9c78df11afe236c3d393c11f8250ac6ef909710e60a6c8b5825d0db2402c7c992911c1233c48eb540fa6be41dc7c94cf1a12231c464d9134a79334849e453eda7ca4a2c9ec93ed283f507ca15933ea83f425c8b5825d0db24cfc9c78df11afe3f046ef88730536402c7c9929126be38243d3941ea7db4f9485c93e525164f6461d93e525164cfc9f693d8a61f37c4987935f1a4233a285cce151be242e482c8cf104ba45ac84b8ce91a42503a79bd42b1e6e402a945d05117ce459494592911a42346c7c992892793315c9e4543ba01a15fc7d154219cce43baa13ce3127d14f0e7608daf0de24bb48aed015256d501e6a883cb0472389e95b8f1f276550067ed8e28988f38cc61acc3f277933be0fd909099eb326c14d887319ea33bc8538df9212230d43458c37188e458aa0fd1d7214e31c484853cda12230dc0fd828ea023453c7a093b2a71f38549c78c5120224f349fe8f71271e317c9938f93283e4ff48b5909728564cfaa0fc25d0db2402a7b8cd2702e23dc29e6d011271e317c62893bf1c2a35f46bc933f27fa41dc7fc8f93264e4f4c9e68faea79333a48a5d00b1e6f425c79b86d8a7a7349c4b48f7199d23dc482c4f37a2d609729e6d3cd01be35fc7e08ddf10e64e3c6278c4d19ea3cdc94891651e9e30e48ce8e3719360a3c3459134a0234e3c62f8cab279a4efc6be8d7f1af2404465e8cc3267e41dc7fc8fc11f26377c9938b9327a6508c2d18e311cc63ebc8d781e319064b129e9d0771f264a448b2938f18be4c9c6bf933f1f82377c9fe942b1f1e35f47fc8c4d18a24f349df8cf51e6e35e47a78ca527a64b248a58ee71dde4f2490b941ea297452c7d7541f828e3eca808d01104ba1b64a0f900b1f25507e64c938f279a507ca0093c103c6389c62f94231cc64b149038180a0234e3c6289011279a507ca0093c115924b240f187b3093e3e9471393bf27723e5c62f8ee71dde41446f88d671ad635a46b2916b212e33a46938d6d1b6a36e48178b93280e392464c92c4a80f4fa4a12900301ce04b47ea940702ce4432a00d0111c4e4e3c62f94012856457484b93c32845507e80887b3093e3e9471393bf27723e5c9c78c5f18a24f347738eef0b46507ca1393271cc63e4c9f3900b17261b6412e916b212e33a46b78db51b7250847868f0919323da496294251e0250ea808ce27271e317c9e68d7f20223f04a008ddf206637f48ae8b931e1a509c9e781e301be4fe47248f54a7f3467464393f8a84f4144a138df09c4f4efc9dc8f97271e317c6268c51279a3b9c7778d6719ea35a46b28f371c4e3feca09825d1f121b6467493dd1e9e424c9649149271e314471393bf27723e5c7fd93cd28263e246748c5f04ba1b649ee90932592313479b8cf51e9e45a47738eef1f324e3c6288e27277e4ee47cb8ffb279a504c7c48ce918be097436c93dd21264b246268f3719ea3d3c7738eef028e3ecc90b932720163e4a7cccf9925224f249935149a782078c06f8b550ff650647d986091bbe4f9c7e48f930e864c9c69c8d3f22920b747ea8fcb2212388c2318ce31006415a7ccd09720e630e46b38d651f264f9c439818d1f324f1407393171faa4d948864f999de2196c8ce8e39216d4d966528ba5226a4d947cc53c999d2425c8398eef1be234e469f8a7523ae4f2498b80af278a388c32d8ce3138242da90bcd671ad235946778d3f1a76485a849d3cd15924f0484b938f18be31349e68ee7277e4ee467a8f371e9e32941ee82e106c64f4c8398fb31bbe4f9c7e48f931aaa36a43a193271a7e34ec849900528522b4a9eed16520164f72a09c7b3093e4efc9dc8f97189631346288eef20a233d479b916b212e33a46938d6d1ade36d46dc9413251240bc8b28f4f27f64f048a5c1e301be50629fdcc39194a2e4c4398fa51dce4fec61c916b1dce4efc9dc81c9028e3f24806874321263cbc253914b1e024d6a9fdd4251e6221b48a58f0126b13fee713938f18be313462893cd1dce3bbc6b38cf51afe35a479b8fc12856377c84b8873031a45ac12e86d920163e4c948932722ca3fec69f8d3b1e9e329461c93d32592384c4ba8f2f228a3ecc57591349c2743046b38d65221a44245d28ef71c254f4e61c8873189e313467a8cef08c244d434591631c6e463a713d38f279a35fc8088f8f1f82389c6ef849f1f4a4f4c9e78ac903c6037ca0c93d922ca4a447c9900b0db24fec9c78d7f20223f046ef93cd27a64f3c0f180df28324f648b2929121623b6c62f8ee71dde4fc489993c902954fee7d1825ca8332e4c6528c3928324b129e9d011271e317c9e990111f1e389c24f8fa51afe3f046ef938f18964f347738eef20a22f9c6b58d6522d6425c9fd916b1f1e389c24f8fa51afe3f046ef818d21624e3c62f8c4b189a4f347738eef20a2359c67a8cf31aca3cdc53a93272512) (ReplayFast.packedGroup 6 0x35f46bc93aea68300449a053f1a01a4d6e4ad8e1ca7f7377c0c68ef708c64b04a14ce691bad4d963068e1ca62f0e348ce4e23883e40727cccef11f7d45a663d818d2356093495f51499d1e3fc2849c99f255d504e27e8ae3284a3fee91790d4a7f33ee48b552179cce328c28092c0a84339ac215829b16ca136c8948e5121dd384e73392bea267328c06892c0a7ab39a445f92c0a29747f464d8861237e41e44899022a7db02ac87750e9967243ba62cce2f23455096307845b20454f260c493e38cda383279bc60f0932435267accad19660af26b2ce471c8a46aa8dfc95b10c242327a6cc4119324b149618e4b1c9205047a6919f204632ec8df4d6b9dde3e6a737c7391882392c7248e6f2341414673192ba9e3b238471c91e29bab3c849595431867a218406d908ca79b08d44e190229acf39b44398b931bba2b744a88d66a63340cc1f5866926314c3e64f8e6120fd382681981b1015a50429e1d0330ef61bc4a08533792263c32a1dcfa5287645aaa0ad00d1fc5418e6d393ff9d7a3efa9e2c95b1bb94f4e3d48cbb17aa4f4a9e0c33d21ad40168029032a7a739c48dd5005869a0b0ca084f5182823c3270ace151ec54f3e62093ce9c9f310464c8cab17261ce465d919d1c9e39248d5815125753f469b180cb25754f665859030a7bb27f40c68f7d05d24b7a9efd3df2065507e8b58ee7136a40344ad90a6a7bf13742f59410a7b74aec9c7cadd22693dc661d82e11bf1359e95d8e47235538568168fb6a847326c993c15f22694f96766912c9be33b9c3fb90f11226403299fcee71bdd35fe2dd8ddaa0ef41dc6bf933f1be231449f28c5f1f264c9ca118e151ace3dc4718938f05364dc299fcddf1f824cfaa11cdf118be359ca1190771f2542e68788c7521214ff605681b10796502a6f8cdf127fa4d7c83b8f92a7fb4ff46b3838701d242e49ed933ea1830db464853db9be235fc7e0942b1bbe425c5c9916b04ba1b6480593db1f26431c94891d69ad3326473192c49acf4e3c9df93b91c2a37c46b38d7f1ad24f9486093df18a2507c6938d3f1a7633a484b916b20e6097436c93dd20164f647c992911fa23b9c7a88fd121824f7c62893e5283e349c674909722d6097436c93dd27b2326c61c9073277e35f46bf8d7914ea4cfc7fc8fc11f5e377c5aa87fb10e63ecc6ec900522693d468eb8e311ea242e49e98d5127823b9c64d8c39212e359c6b48873233a44d47788aeb278a4ffc7d953c19bbe3f049e08b550ff63ecc7e491451b521d0c4578ad31f42418c8a981b123a53d467188d7f26e20a6c6ef8fc1267d3f469ef941f18a24f946938ce9212e45ac12e86d920163e4c94890c118be4f749ec8c9b187241cc69e938f277e4ee470a8df11afe3f447a8941521724f4c4398bc300e63e5c6a8869f0c12377c93291d71f8238c49e090ef23c60e340778e551cd63bc499b8f092786415aa0fd3df189637c478d8f4920ee3e4a945cfa721ed401661c8c4f189a3b243459005051e3bc471b919ca7bf37c49ef935f20ee3e4a9efd0c127be4f9494593d9271e34cc46d87a7283e382483b8f92a83f4f7c9f2928b283e4f62704cee71aa2326c9df93b91be235fc9488e09261e475c0af909720e64f144698fa1279a377c7e093c116aa1fec7d98fc91b52418c3a194311ba94f3662a8c5310e60a6c9e69134a7bf37c49ef8d1b26be41dc7c953df9be24f7c78e8ee727ca42e4860928b27b2326c3d9849f1f4a4e3c8288df11ad635946908d3319ea34cc78e93e52172430494593d916e241dc7c98e09261e4cfc7739097278a234c7d09073277e35f46bf8d791f82377c5c98ff91f5e50145aa87fb1e023ecc79b8dd899eb33d47c993e3279221cc14d8b9325124f6c8eb86d91cc6097495d916b284a2b7484b82f901ce33a49108fef21ea44d49b89091186e38d462c9337106e43a47cd53dfa6be41dc7c950e9858e4a1267acdf1252238248eb8c5318aa057c51d90c712fe417c93293cca7cf36a49c44f378e8635546d491529e3b4f9485c928b27b24e3c8288be7277e4ee46f88f1d1a364d7ca0a8f931f2e3cdc9f38cf51be2346c9af8f9327ce2c54693938f14ea4f048748ce9212e45ac12e86d9201533d667a928c9e3b4f9494593d9193641449df93b91be23c749f290b90f66127c7d28d2127be34849f2938f16e24fb49f18f37162a4f048748ce922954f7e9ef8ce9212e45ac12e93d5267d3c769af8f4b282a3e4c9448f9727ce21cc9f953eda51635fc7c98e0927da377c7e0933ea7db4f640af8873214d43069f2938f21823e1c6f88d671afe35a49f68c511e3a349c69f8d3b19d2425c8b5825d0db24f7480593d91f264a4489989690d3e475c7188e131dce2b540a381c905c24f047d98dd925923f048a28d5f1bbe071c14d8f6f284243bc7db8e551cba19b49d98f629c274fb462f8c5127ca3c746938ce9212e45ac12e86d927ba4f646f8900b1f264a44899869f23ae38c44b48d3d18824e3c9df93b921823e1c6bf94151f2e384c3048ddf1f824f045ba91a523c649945e1942121de3d447db8e551cd6397465490571ec6501c7e44e1390e6326c7a851339e3a4fb462893e51a4e33a484b916b04ba1b648058f932522317c9ee93d91a7634fc620938f1be2359c6b490b91fa232947738ad5028e0b847d992c9228a071c16e92211faa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f043759487206a0f8476e8f89184a385ca4290911d9a27cc896944f19c613d4771904d1b5a09aaa43d2c91e8e42dca4390911d9a27cca228ce31d225222a4dd03f1e8a3e1aa4bc7111d0e343c6a985bb0dca376c6048015043a3ccc79d8f671d26514ca4b5499a1de450458f92caa92f077c0178d80a92b4b249be85db26da4c4aa49c01d25455206428948104d552463fd8df8a6eb326c81692bf259622ec9ba86d2a91f2954a4451179e4e3a7c88f8e911d8a3fc48e99035243a031420d889b222e37266e492b69c4b494492c8dad07e6214413587411c4952367939453290e3f04375548b9cce4b045199064a8cb3b9c2ff9464a913447c5029124a90f3bbc59c911f1d8e3ebaa42cedd19d23bbca428eef1dba3c1c09689c11f5e338c01789552221521685b911f1f363a447c68a5f1fe1520e81a83e11dba38cc7c48ce9184a385c83291411dde2c7c7668ce3288a44b474884f5223e413485b8dad083e214413592c9290317fc771547f9cba18d48a0547d986e417c81f8f451f0d417e0af8a3b20bd51ee88b8a05226151e6733902d0c6a48a45719140a8ef51cc6715475944218d49db54738b7625546ed8c23984600529dace63218e4ed48325465a1ae3eca9dbce63276e4aea8ecd1d928ce51bca328ff3211e4ce4a308387214551c67308c97205a4274980546f9fe6517ea2f91d4a8cb4764a3391d91fe651943d39338a6b3337c1c687fb25b2499c950536989a22e4c4398c39189e326c9b49358a8db30e464d91351bf225444dc946b9c6e38fc65591df23c63d1c850946999be4b5aa33cc4b1fe64e22a1ec9b927e551763e79444a8ab38ec7a35465a8ca3fcc8418e17211e41ec6129455178a30dca2e8d4f287e51442b1903f1e8a3e1aa2ed3391a2239fc7598bc5186e38fc60c942d259206847c48ce91cda423c64d8c2528ba158c81f8f451f0d5176a28945d287e1fbc4348bc3210a3a1c756871123f647f491594572056512c42584291fd63de48e18f3128a626bc3e7911b1a6638ac5db8e3b19c6478476e919902be513c7d98ee3013609ac6f78c951dce48d41b6908ca8bb2f1461b9423207e3d147c354559bd65184a1a52f39c824bca9e4cda92791513e0ab82d924294ce699c921ea8cb51948418ff31f12385ca168ce9289e5154a2e8bc5186e51442b1903f1e8a3e1aa27d0831fe6326c9b58f01289e2f1461b94510ac64e22a27d43f15621c446a78e031fd6353c3888ead1fe63e2483d8c25135e0bc41968a5522f22f145588e0310963cc4a278ddf172621cc6888c371c7e39b464d8ed11a6637e489a8ee715ba254495d91ab1c9232548c78edd10a1513ea168f071562380c7b783851d663444743884b28a6513c7998e7f178a30dc64d8ed11a6637e44348073245649a4a258f79287a182c3f891cd1b5e4632a1ec7cf1d0e2ac4701884b28a644b43e78ab11c063dbc1c2842924163f64799884b1d0e513ca1e83e5239a36b46d791d116ae4632a32cff320f6423c6128deb28c250d2a31cf53243d518678d945fa6724a3aa2ed43f28b7353ca2ccab10e22380aa2bcab11c0551567c4907b184a212c5b891caa7133d4c81f543f9e8a381a7b6c41f231d514e6d18d9d239950f688d8ee122ee50f45e2911b22ee3bbc76f8b63019e436c7c68edd083e42dc8928ec723a150f66cc8b5f25c147668ec8ff3287a514c7a28f871eda1a7ca1f54539a36487c6798f86a8932f148b154479f1a44927a3c41f23c14dbe6d483d91c19513e77389b906c60f7493d8fb327ce3f247e153af92b64ebaa1fcff3187231347c4942d19d2385c84184d1287e420c2688c39189a326c7f9908f20f6513c64d936b21063fcc7a28f87211e41ec9b79435251e3c6a9b7cf451c0e353c78084d1193650b47838c251eea37ac2e784ed0e222ac49b78f47109610a47b78feb1f2240d49058385135e511c6ef944928963de41eb901f14ea3c9c8e28e371a9e3ab47708c391fe244b47488e8f1b32446c8e88b5f1b5a3e3497094531dce26e41ee93891f92122c6a454539bf22f0c8f191e11de23b7420f9125216d50fe9648c9b1fe6423c83d944f1e8a381c6a78ba51f0e326c847907b184a4a3c78d94351bd6173c276871126de0dcc9be943f12b63de489a90472895513ea288bc522c61a2c0f69135289e4d8aa28cc9b26ce2b7406591352706513e84f8072a89b1a2c89a53699872313464d8873288e4da489a544b9cb24c02a24ce371872326c1d285b7210a38bc8ef91e31bf2107c66d89b925ad511e71b8e3f187232ac64d8873233a463c89a8df919b6107c4a889b907ba4b5c8d592a7088551161f08ff0a8873dec7e75441831a463c9608edd1dee443a9b3cc371cc2326c95d83a524e242149b3543f974a353c7018feb135e10a481a8f9110963ab41eb8ff1203e3a44747911b23a22d1409b8dad252d50f67f994331e8a3e1c1388f6da51e47526a4d27b0dd649fc6ba8faea8730dcc90a53c7a05a3de29ceccbd198646ba90fd28f1c01431695d8ff7909e4af2a0ecd531caa398479d8fb6a86b4d1c7ab51d99fe637daa19cff3211e428c78d8f451f0e4a3a851d347214550b67a9932a9c2f1ecc24f8fa520e64a0c84b8f8919d24cac7c38ff31e8933ce7f98f449af33b4483b53af86c638726bec18d10e6326c9ee92df191e22ec70e53bfa77e) (ReplayFast.packedGroup 6 0x4c949708dad1dda473463e946b117a21ec9659140a4d33fcc7a28f87251e3c6c627907b286a4dac8519467184a37ac2768f75187a38c46288e171c0e325c73392691fe63d147c3928f1e36313c83d943526d6428c0b89466a4d3420c59894711ef20f5c23c83e124d24b2497a8f4719ba2ce49b88ae3245248ac7e8515782a24282919ce3119322cc47318e3f1956512c2db897f290647aa97acc97030e16dc7e84cdd987a38fc6268cab23be478c96b8cc719ba4bd48f452699a1e354c2dd86e51bb620f46048f91241a50e4a278f31203e3b8c7ff8dad23a13ffe61e8a6f0d2e3b747788c58a8732f34a1c5043917a43ba9b5cff328ce30946f584ed1eea30f471f8f451f1231446748e311956385c3b88c9b28ca381c6a7871126d639547318e5d1cd6420c7bc8479208621cc8ce918f226a37e44ad8951292a46ac4dc83dd083e4ad2821c4790e22353c64d877109da30f46288ce9208611e40e184ed18a233a44b48e31187a2f0c8f08edd0ee2478c7788c9b195638fc3f7807324ca21a491791f50e22353ca328c15189631447678fff071a03bc85b92690c1a256c4a89495246a3b844dc8b39254642449658eed2466003c41c8c051fd647147939025248e3d747c6912d1f36062c8ab5233a56e3c046448ef71eba212c2148f6f238a3c9c81a882b1f1a44b47cd8a9522ad49a691d80bf00e649a49328c9b1c7e2f0c8ed8869246648c491787ef23fe47dc8fa91ef182a4b644dc8b3921224b2c9378cc1197e332c95c92cf23e232041b69101008a299487090d521fd4406878915b220207747be51f1a47602fc03992690fde47c45e18869246a08c495188ef061e438402290f09fff478476e91df1bbe18246a78f0724f63ffc3888d4f0bb64c4c2148f91242a407c1b98fc11c3d3ffe9648f47216e4b5c6628cc71ffe1bac7d78d771b5a3b1c7e18f97291e415a821d1351bf2256c7d9949513720f747738ddf0c12070c3888d4f09da3c1c69f896924ba49ec7e191711f9236a482194071ffa415c6658f96a6d73fcc7a28c251eea51947038c9b0ee230f471f8c151bd6519c7c48c5119d238c4655936b09da34e4898536ba1064dac6e491351bf22b744a89051074a16dc64891e319be524a95accdf254e110c96b4f0b9bbe18242458fc11e1645c46d98db719963f7aa47cbd91eba43a67b792929b9321a4712922b289544c63888d4f19361dc461e8e3f1c6232ac628913112b62544a4a8dc9187a38c45e1807321d251aa6e4cdf928da26e445e90ef08c2249c8c98e2f246a110ca3491a2a263326c3b88c3d1c6232ac89a948d00e543a693290e8a91b38fca41926ea077182481d5483997a330c729525d9b3e368480f925d183551963b88c3d1c62399ca32902d030e48a48ed91e323c221a4571946d21de27dc96c54659cce326c3b88c3d182a38c46258e25226a22ec95f8a91245247d457194989c4b38c462587ef00e647d49329498a9373fcca4d4c23992e399c9b0539b9cba10649cd5487a90e4c4aa3ad2b3290f0e04956547d9e824ab2972cf171fe2035c972549ba936346c700928f19e63e1aa4dd08f23b241ec612933928c250d47ba8deb293651f4612907b211e5184a1a8deb1eea38cc70b93391a223acca438c2520f6423ca3094351bd6354c7ba8e1726723444a168f8928ea1b9467d8cfd25923b44699851d11ea51c47bc8c231932398c7198ce91e0e385c8638a3b276a2e4c0c083a5276e2c7c59c89271bbe47f49388c7118ea338c85b93632582485c1748ef70ae2203c6a490d709163ecc7e48da90e86414c34e8a7304de3cc442886970122368482684f5249d308e81f8f451f0d51d670b8d11285a3e24768851d28e23de41f094751932398c49d8d531c6633a478390c714764ed45c98181074a4edc58f8ddf23fa49c47668c7118ea338c9b192c105d251cc9648b39242e15c44078d4921ae122c7d98fc916c6308c79c5475a07e3d147c35487a87e3b446999487056a1c447438c991276354c7c4942d19d2309470b8a3b276a51d49db8b1f1ef23b346718ea128e63cec964884b0852249c8e18f3128a6485485b8b6309fe3b8c8268dad012209aaa43d03f1e8a3e1aa3ed08301d24ce2a4dd0a3293651f48418d51186e326c7198e171a223acc7c4942d19d23c1c32f942310e621a45e180731bbe48a48f092651dba51fc7bc82d307c23a7c6998d2f11b6521c67e8cf919ee389467b8cfd28fa420c719865f186e508c039926528fe3de474f82d31786478476e886924521fbc8fe91f902be354464d8c151f1250b46748e171dc2176ca1f8e67257e4b04832914105d23bdc7778b1f18ea4b54a329109073225d47938f3123860f847c8901f290538969648f47216e522ca1f8e871c4a3a1c1f082d31aa22ce4a4685e9203e3f046a44e25a12227cc6718e251d3e3c9ca299117140a44947488ec51fe2474c81a921d018a106c44d8dc92261389642585e90a16210c956901f288a44b474884f51c4a523aa43ce3328fe3de474f83e105a6478476e91db1aa23e24a168ce91e0e521c74f83e105a63b746a88f8920f6399c960906522823bdc5198eef163e3b3496492d919c63bac4aa91110a560e644ba9015243a47147dd920f289e4adc8968ee9266a371495a5487a87e3a1c989884b08523dbc8e18f31238a3c9ca2990350a56)) (q (ReplayFast.packedGroup 6 0x1382a03ce3310d22f0c039922923c24994a4550039dde24ec6878d5322d6425c24f8fa51f461b942dd8ddb200620f4604801513823eec7988fd5250a1a5c4aa8dad222a442c6c89324a9131ecc24f8fa51f561b647198c17182a47648b590972936385ca448c51189630f48058ce91f26349c6948d2b1ada35bc6b88d731e923c6c85194350ee2326c6f594070f66127c7d28fab0db2522480591d922d6425c6288ce91e26305c6258f931a4e3d2478d90a328ca3edc6a78d2b1a5250d46f587110ee23e1c6dd8db91b6a35cc6b88d6f1ada30f462f8e33182a3b3c70b8ea724923a9c6a787111c663b3ca43884b08523ccc7988fbb25163d9472e933f0e3a43bc8a08eef1d9a2c7c99a9284a4934b249248ea71a9e1c4464d8771187a317c7198ecf22d6425c24f8eef08aa136c4938b39250a3ee47e580e725164cfc7b284432346397496b8cc5198e336c66f947722d6425c84c916d25023dec1498c9b205e3e5c7e18ffd24f61f7c8af9007275a405c773941f201a21847fd8868a49347fc87790911cba3b347b18f6525163ccc8128fef24923d74a22912d1d223a3c6c8924d1b0e2f6489292e31f723bb47a3937aa80f41647318dc9280e44d4877914115ba256c7778ecd163e41448069285074a2d8c88c933f24a202ba9bdc87b259547fe38e88bd210a51b27e5cf331f964c4c67e8cf922314cfe64d90851c5e37e476e933ea9131ecc24f8fa51f561b647198c17182a47648b59097293652243d9849f1f4a3eac36c8c1723b245ac70b91ff26f6315c8058f93261a428c7688c371936127c7d28fab0db2402c7c98ccf199238cc71f8c1722d63ebc61b8c9b199e33247d28e331c7e305c8b58d1f1a3a50d46f592b90e22344461b8c9b1d0e35446b18e330bb6521c42584291ede3ccc8e18f3128a614ac8fb88730536463c6fc91351dba3b9c4ad900d02ae513c8868ecd1dde42428fbd097213245b49408c051a22333c6568caf18c63a1c6a88d6326124ccc8fb85f90c1647c48c551f79d4e354484b90991f4e4adc699927b1e0247dc6888d1f186e326c8428e2f1bf23b743fd9375290147de1ac90c90ff62d548fb9016a5733e8c95c887328ee37e489a8e4507ba25448d5926f25414ae664d916b266630dc6568caf212e426495c910111b649ea7d7d3931a4a348ca1a8deb21fe3e8c7d7887328ee37e489a8e4507ba25448d5926f25413ebe61b8cad195e425c84c93331f5e44044b4927aa3ff1ecc24f8fa51f561b648ec916b212e47fc674849f1f4a3eac36c900b1f264cac7db8ed1259d522682c8e631932522460b8d211a4e38048058f9326be3d248518c3720bd52266748c57199e402c7c9930d21461ba461b940721de450458f9493226a2b7482892070301524e64c87ef10d247d49159301259544c664c93db90e62e4c9ed540799322b8c38e922b210a4f6a81ec5db207a40049924fafa1322ce44b4927aa1ff1c4427681c31936354484b909922da176ca4384291f22407c69c944f287240344ad913510e64cc48145101937237e48758c81a47602fa7bbc41f1eee48fc04451f19b5e45fa8fbd3eb20194dd66d49016a6f73a9c6a88e33182e3b3c84b87b3093e33a46908d271a5234ac6b68d711e2638047c3900b1f264d7c7a490a3286a4dac61b865f1bd62f0c03991e10e22499476e947f1ec63d949458f33204a3fbc989948719f24b24a228f471d223a3c8928fb8a61b4c3478d53039dde3c9c8e2916b212e127c9428f8d13823ee47cfc65b1f3d4b3e8b592cf212e315c66791ef2666399c64b8e33182e127c9818d1b26be428c61b937b213243bc59c896924f54c0e62b8ccf23de4ccc7338c971c663e949918d1d260630dc95c937b21dd4b3e8b58c57199e47bc9998e67192e315c60b92cf1a364d7c8518c3726f630dc7338e33182a425c84c914121de2c7c9ba818723b647844b491f6a59f399c64b8c57093e3e949918d1d260630dc9bd8c371cce38cc60a9097213245048778b1f26ea061c8ed91e111b647da95cd09721322ce446d927aa3df399c7198c15053606348a090ef205a2c7c9659239153d4dee571871d24524dea8fbd27b025a4b628ffcd511c66305c767916b212e127c7d28d211a4e34a46958d6f1ae23c4c7008f8720163e4c7db8f4926be325c7339435214637ac9b58c370cbe21a45e1807328f248a48f092651ec63d94a45906522823a7c7d18eef163e3b3494592851f964cd2a4dd42d19d23d4c789528b948e301494553cb8f164f2a9b5cc9b186e057c32f9134a64f326c61b9326a3d332f466191e8a3b347649b5949a9fa330545988e631c62312c9b89141163e249c59c92cb19ba21ea6eacd0f0b761f546ea8ddaa547397420c9140a2af308c9148869192e33c2a3bc8730536463ca35cdf908c243ba934ce792625521e7539486a6d7385c7f98f451f0e4a3c78d8c4f20f650d49b590a328ce30946f584ed1eea30f471f8e31195631447c4926902e2420c7318b31193251ac64c82b50e22343c6a985bb1bb600547998f3b1d423de423593b71d9a300ca3b546ba59251ac59c937115c622f491591e31bd24aec07792a322ad51ae64c8b311cc648cc7bc8479056a1c447438d0f1aa613b461e8c151c62312c7bc83d71d423cec42584291e663e4481a920b242a005480f9445225a36646ed8e8b0fee) (q (ReplayFast.packedGroup 6 0x397482c8fb71ec63d9438882b51e763cac2148f6f1e662ddc00a8c051bb64adc77387f71e02433480694971d9a297c8489285247a285405f90f09e8f3c4c6b98d711ada30f46558d0f1aa638cc71f9097213243bc14d8ae30e3a22f49148e2f23d23d1c76e8fb9267e3e2c6d68ec704d60be40738f6f1fde4a648928ef71d2a3cec8bb8fb699a330f46558fa51f5638cc71f8cd11ada35cc6dd8c4b1f4a3eac36c900b1f26349c7a48f1b1a5634a460b94351bd63ffc49d8f131f0e36e46da8c3d1a1e354c719909721324eb472a8e671cba3edc7b18f650e220ad479d8f2b03e210a47b78f3324f62ddc00a8c051bb64adc77387f7219a40349248e33182a107c7a383d1117a21ec86d9091054e4b2a924cfb924922b049195249a4923b34848829b117a40bc8ef91e325ae331c9bf53ad995638cc71f90ef053622f481791e91f2e3f0c0f8927a99a341647318c9926e22b8c45e91e919a14ed678d93f718a2312c8058ce91f26349c7a45497a06a44b41b29248a2ef325c960533f9b6a36e48178f971b763f0a66ecc9727a949269059035242a44b46cc92e09fff24ec61e8d0f1aa638cc2dd86e51bb620f46048f311ffe37bc6d68edd264a4784a1c88bd1d9a4242801cd2b1a52305c625849f1f4a3eac36c900b1f26349c7a48f1b286a37ac6dd8d731ae235bc6b6916b212e4264777900308aa249c59c92851f723b44919c6d91c6648cc6958d29182e312c8058f931a4e3d2478d94351bd63c4c6dd8db91b6a30f49248e5d19ba24ec6b88d6d1aa638cc7538711056a3cec4258fd91e4e4cfc7cd84ff1dba45dc8f08ecd117a450266ecfb719ba39746558e331c7e40b47e1818d030e40bc8f48f9699bb07c493d5233a0b2398c9198fd119ba22f27d7c7b3093e3e947d586d923b245ac84b93f71da2385ca448d0f1aa61ecc24f8fa51f561b647198c1723b245ac84b949b213245b47d790591cc63264a4b93b51cc639b47198e3f1a42349c700900b1f263d2486385b723d247aa9dacce9199e4cac8058f871f26493449d93b5182e402c7c9924d26563e1c6678c991c6638fc60c8c15212e426422a84db124e2ce494293ad1cc647ac97a53ad9f6e4eb46678cc918ae32647318e6d0a3a49ec999829b1726450498092cb153e47d497d929b246d4eb69c993ad04b61c4449d8ccf1aa63a841eb8f3b0852168c7c8903524f6407c8968fc306ca3f2a9d6cf6328962e4c99985a324f54ed69b8925105362b8c7db9309266648ac38882b526024aec9628f631db23a8479d84291e663e4400a901f1e72376c9409017075624bc93d54978f66127c7d28fab23b245ac84b949b1f5e416473194890db238cc60b8e171f46525c6908d271a5234ac6b68d6f1ae235cc6dd8e01286a402c6f58f9320064ed47a4549799d2333c995900b1f264934a4b8fb723d64bd2a39c6e51a1e297ca3952879af636cc6db94439fbe510a7fec609199a33247fe8db1250d44666d691d0a7ef44546748c5720163e4c98651159a423e549af4fcba63a3e5aa4bc93b292d3ebea4487b3093e3e947d7817101d24c8a7d7ce172912343c6a987b3093e3e947d586d91c6638fc60b91d922d6425c84c8ce91a42349c6948d2b1ada35bc6b98db51b7236ec7898e01286a3e1c8058deb1f2624ec7a48faf1a56305c69494351bd624ec24f8fa51f561b648058f131b7636e46da8d731ae235bc6b68d631a1e354c719916b212e3bbc8018455124e4a147dc924928f23edc7438ea70e220ad49598fcb1e56212c2148015180a25b40f88f27267e3eec6ed8f9b09fe2ccc88a917f0b02182c9fb4faf9f5e24ec8058f871a1e354c84b849f0dca16ec6ed883d181200547978f311e661a5c6d69325179a0dcca1c9313228a3b347db900d2122325c733947901b62b8c9328f632452297c95f9285019644627d7d2c91f5e3c4c7c38e331c7e425c84c849f192e399ca3c90651ec63d9414d84fd15c61c7445e92651d3e377c91492bf242e032c45d93ad22be36d46dc902f12763b3467c8a5f23523cac9429017202613146638fdea2bf457c64691e9240d3ebe7db8ea70e220ad49598f2b109610a47b78f3303e240d45bb8015180a376c77387f7201a036c7d780db13e6026c153909109fa47f483781d521ad3ebe9428faf191e321c6468c2924e63b647b28e5d0c6a51fc14d84fd117a40bc83791e9067a3e5c7e1927aa4e7036c81a92b71e024334a0f829b09fa2b8c38e88bd205e48bc93990db1dbe48547668a5f1ec6397449c91e920de0cf44b2927b21aa405c8b74faf81b63c9c7898f871b7236d46b88d6d1c66425c84c8faf1db23d9431a947f053613f4817906f067a35242458fc51f2d3ebe95b90cd1c66507c38e88bd1c5e3d1c76e8fb915823e6a928ce331cce43bc90384fca49b4dec9c98d251a4649329bdcd1f1a3a4936a1a8dea9ff71c44a43541fa8fe42447b18ecd06ca44b29d6d16d22de3f3c803cd751f15457e6b88d6d1c5e3d1c76e8fb922be0be4073921d1fde51147488e8f2249457e6dd8d731ada343c84b90991bde09ac3df8dad1f923f0c7c55119813646a2924c93b1e263e1c6dc8db51ae235bc6a98f631eca0f8474f8a5f24924cfc28588390efe16a48968fa7256e44641b28cfd1e56433299fcdbb1ae235b479391d101223e6a924ca5f09fe13d488c912d24be) (ReplayFast.packedGroup 6 0x376c6048f310d2e36b47c5502b9f6e1c447018dd51e663fac8155287a5ea34ac69491d922d6425c6908d270f66127c7d28fab0db24ed4a1a8deb20163e4c7ab8c171e2635cc6b694892936385c8518c37250e47648b590970f66127c7d292f51eae34846938fab0db24ed460b90a31a5634a4a1a8deb20163e4c6b98d6d2912385c6a8917115621c44701884b1e62452c768926aa29745ac84b93b51da236ec84b909922da401c9408db51b7240bc6a88d2b1a5250d46f58ab10e22380c2148f2f109630dc64d8c631ae635bc3d9849f22964b247e790972132401c91c88689f9f44d46fc93af1d923b9c1ee900d1836405a8b8d2f51e263e1c6dc8db51a5634a48ec916b212e52243d9849f1f4a3d5c60b8fab0db24ed4805943521463e4c7db8deb22e240bc0c6902d1ec61f3c1f08ed110e630dc64d8d271a4245ac7d29327226a37e47a48ee71f9e38028b8d2f523b21ecc24f8fa51f561b648b85287a0b24a64a2892871f6e49ac6a78ab10e224fbc70152879b76425c84c916d200e4a046da8db9205e305c8518c37193634ac69494351bd6402c7898f8718c6349c69087b3093e51447db8d4f15621c44701884b1ede3ccc7f58385148e26bc8a592c9250e21a45e1922b28aa512c7dc8f631d021f3c866911aa50f44d46fc93af250e2b7477383dd201a16dc96190171e024f9a6f8cd99225d50c615c8343270d40ae39992c9002a26bca158ddb0c0624bc99f87f7201a48e41cd803f0f0a40aca1890cb1be2465c0778fdea4931ecc24f8ee70fee16ec80692c910c2140464452998ac613449c350cd8dfa43ca935c873186e326c9938df91e923b9c7008def1c6e3b748c74c1b8e86306a7e9cda90a5a414a8a5cdbb212e42648038db51b7240bc7cb8fc31e6235cc6b6914b1bde1d647c550079b7636e46da8cc719963f4c80353af99364eba9f8cc9b1dce17fc9f85171a2d6425c84c8dbb1a42349c6da8db922e2401a7e7ce371f9e3e8c0d092a0a00f45b48148fc3200d4a866b98d6f1d92256c8068157244a071c8a2514b986e326c60b8c631b76425c84c916d0f66127c7738a93031217fc6fc942b201a1fbc43491fb245e4a04815914b202d45c68058f9322e23e5c6638ccb1fbe3b440c68873186e326c99391351bf23d2445d89511c024afc96f8e371cd235947e78bfd21fa49ac95052f5a3b245ac84b87b3093e3e9467492f5260d52268ec916b212e3d5c3d9849f1f4a522497a8fab1a42349c86652e59ec63d94904d209206a4b927d7cdaf23994e9e49393a6a09f413c7f8543781d250da9b9d0ef163e4502866c6d91f2a4d2a7e7cc37193621cc0c6918f1bf244d411b88bb25bd4a1e61b8c19182e508ca3691e6a8574264a158d48a6f3326c0c38bc326f14bd68ec916b212e1ecc24f8fa51f561b649da94892936385c6748c17093e3e947d586d920163e4c99792f5182e127c7d28fab0db2402c7c9924d265e32b4657916b193630dc9438fcf093e3e947d586d920163e4c9978ed1093e3e947d586d9193630dc866905920163e4c9959097213251447db8ead1a9e2ac438892b31fd626bc99f937324f64ccc4398faf1bf2392494c4fcf9f9e49247689100a4933e947d586d920163e4c9978c3724923ee413d9087212e352484c4fcf986e326c6568caf093e3e947d586d9219a41647e78c3720164cac5588fb71da251427e7cfcf26563e1c8058e551c92398472c8f771f6e3d8c7dc8d4f0e224acc3e78e8127593f3e7e785df22013f3e24f8fa5212e42647688c371f561b648058f931f5e4ccc9b9927aa50f127c7d28fab0db2402c7c9932f22d63e8c7688c37182e3e947d586d920163e4c926932b212e42649438eef12de29fc3d58fb91f9e38ec61b8c9b199232b46588e3f1c963914873832316321d4c81c9333210a49ec6fc91350ff6254495092349f9f3f3c7568ea91f6e514482c4fcf834230dc7d28fab0db2402c84b909922da3ebc999927b1f9e425c84c93331c76386461b8c9b2656333c6568cb11ef63ff473990e716321d4c91490851bf244d45aa87fb11763d1c7c55287982e3e947d586d920163e4c92681a1186e326c995928710e63ebc6fc91351caa3924773895b231e403476e8157221a14ac7b7900320b239846685287999e33346649097213245b4943909721324c2460b86d920163e4c92681a1186e326c9958ccf196632bc8b6928120064164a288fb71d5a353c38892b310963dbc295903d1dce06242ff91bf1bf14bd69c990a29fef11ac7fb9300a3bf51c4427909d992e11ac816909d25794e4e1c38271272548ce6678ffd1ef5492671d8f76a75b3fac4d7911a9d2b3e3488e529988c2463a9b9cc5718a24dca99fceef212e127c1f38665250a3ee45cf923d9d02446a866d00b1f26400a7e7d2811af63f3a7a3d00d202e4afc6d68ff51f6d33467db8d4f1fff1c4495951bfa02e40343f791fd237d400e3d3869f27253ebe7d5913120b21a7c3d393229eaf1ecc24f8fa5260e33a46948d2b1eea50d49da8fab0db1445688a8fab0db150d6a1a8c1f1ead4c1e9838f9320163eac36c54899da21ecc70b91d922d6425ca4d94891f5e314467490031a5634a460b8c4b093e3e947d586d920163e4c6938f491e3650d46f5893b1e263e1c6dd8db91b6a35cc6b68d0f1aa63ffc9648cd11dea3d1c72a8e631cce)))) (q (q (ReplayFast.packedGroup 6 0x127c7d28c171f561b649da90a3237e326c62b916b0f66127c7d28fab0db2402c7c98f492646318c8ea933323b23d1c79f51bfa8be45ac84b87b3093e3e947d586d9213233a469090071c02402c7c98f49237e45ac84b8c170f66127c7d28fab0db24ed485191d9187e526c64d91f522d621a484b8ce9212e42648039238a3eb411483a905915f250aa8dfd16b212e33a46908e010db2402c7c98f492696305c8b590970db24ed4851936b240e1fba8eec639196632b461f91dd1fae2ae293ad27507493cfe61f9097213233467688b711bf22b5493d4f4790d2333c91c4c639c6645ac3d9849f1f4a4ccc9848ccf18ae318c8ec8c3f1e8e334476887b3093e476461f935b201a326c71990971f4a3eac60a949b213237e456a81c924f63cfc8f085b7117a21ec46d90591cc642ba668cfa305c218e49368bab1fae4c42857d44b293136f681694989e7f3b9c84b909922da3b740088fb91f163a0c249811f1aee3b1c88f928114aa054c80b8f6b1e7e36f27a3d2070fdd408e1f5866920453e2656a8af92855497e3e78ea922d63ee47408fa51f46068453f911b037a0f54793925f223a3a447b2945ca8bf309483d8ce3286a3dd4a2f8ff31f12305c8518deb23b24274841942d19d249aca1f8ead15621c446a792b31fd626bc9f792c91e8e18e461f8869178648ac8f08e491bfa42ba7a3d045207e3d147c34ffd84824aea81cc52b22164004658c02f23093dde56a8ddca0ab3fac82a8f5d005e4962880ce6d0fde21a45e1922b23d241fc81150cd9a9e4acaa2acc7727114fbe64d93391cfe4fbc822903f1e8a3e1a9f7cee110d22f0c9158fcf1c56446c76887cf28963de27e7cc3f002238ec8f0526ba08e40fc7a28f86a6b7326c0a3935aa13b1e9c99c4faf90963ebc8b050458ac64c9a6fecc9b1476452e2b192baa08f398464d8a3b0ac64aec823932699c73fcca30545f9fe6517c60b93672146338c7eb91d899c7338c7c38ff31e89338e612907b26ce50d46f58f891fe650b46748e3323b230fc84386eb207e487c9b5865f20be3acc5e18073210647849328d511dba18e4008947f259242dc7bc8e8307c20b4c74f9231287e3a1c2ed8ffb109610a47b78f331a66236c69891c51e4e514c81a852b180a521495b91d3212236fc4f9911f0dea338a7e6c6391c5d45864258f3328a646328fdd11f224a1bd47c6522f9fe63d128d6cc9b1bf244d420988bb235a427c95f52319d3e0b4c1f08ce9187e38cc9b58bc323c2004485b8e830c724b2476e8d5100e649948ee8869246248bc91487ef23fa47ec8fc815f0cbe326c7838c151cce4afc960906526e645041748ef71dde338c96a8ecd18ea25548b08c3f15aa02ac86b90fd1f9a32e486a850d057945866a4811f1f4e003c41c92551f8e445c8888cf7203d4d9e7f99460a10f421c7c78ce9212e45ac9b38d1b1fe6423c7a28f87251e487c78d91611e16452c8518271210e3e3c674909722d63fcc8478f1b1e16452c85191d923aa3c2c612907b286a3dd471b8e3f19563fcc7a28f8718c205c46fe5161a10e3e3c674909722d6309483d8f1b286a3dd468d8ff31e8a3e1c90f908f1e1645848228271214545867858d1b210e3e3c674909722d63fcc7a28f87243e309483d8f1b286a3dd471b8e3f23b2423c8ea8df121463c2c5c98cab1da205c47b490831cc632649ce907f22c14d9e9b390871f1e33a484b916b1e16519c84e8ff3070e4ce28a5d09722d6309483d8f1b286a3dd4822ce3723b2310464d918f1da24f364398c4127994926971912c9be321cc71b8c410ee2326c8c793cda33a27ac6fc509d97264d9c8438f8f19d2425c8b5946728de3fcc7a293391f0e40fc86380e921054d9e78590871f1e33a484b916b1fe651848479367214543668e98d7721b13cae61d82e118d54d9e8438f8f19d2425c8b58ff31e8a3e1c81f8c2520f65184a1a8f7510e63b4499352879f42414a97ad13518ee4aea99eccc7267940ee2b192ee9e173c2c663903a9c2f38cc61f8771231e247c8ce4dfda106398c9c68f69273a37f2a44cea71eb947668ec916b212e5224a4d8e170f66127c7d292f51a42349c6948d2b1e263e1c7ab8c171f561b649da900b286a3e4c6f592871caa3ab47548ea31f6e41647b1846b26ce428c795818d20593cae445893b1e56318c6dd8db91b6a45ac84b909922da40bc8039281202e40b484e93cd15214d9664d90d31912323c9b2502ba056454a84ace5b212945c61c38271264541a63849068a057410495b5367a5324d9a84acaf521294a1e97a8d2b1a5247648b590970f66127c7d28fab0db24ed4a1a8deb20163d5c7898f8718c636ec6b98d711ada5224a4d90991c2e4a1c6a98d0f111624ec815818d1726043417e9059193245c464c8e6126c6032c76892baa2e33edc3888e031baa212c2148f331fd63b4439992c91e623c9c81a8015135e512c6ed8f631dce1f3c90a8edf22e24cfc86d8edd083e09ac7dc8dad1d0244948e88e911be145c67c78d48a05734ac69490970db24ed4a1a8deb2016526c17e90591da2425c84c90071b6a36e4817888b12763cac6dd916d2502405c7bd8d0f1aa6306460b8f1318c61ecc24f902b212e42648038db51b7240bc7958dbb22da4a0480b8f971f86343c6a98d731ada45c47308c9d18c6425c1d5942b125e4b148229248a2e3) (q (ReplayFast.packedGroup 6 0x4c8c6748d291a563dfea1a8deaa02744f48b59097293642648b687b3093e3e947d586d928be404c17e838722e21ccc82c8e0119d250ac6da8dbb200e402c7c992811e923dec7bf87b3093e3e947d5909729360bf482c8ed1280a481c0c05013a8be404c49d8ed1227a45ac84b949b213245b43d9849f1f4a3eac36c91d9187e49d46648ccd199e4cac9849323266650dca21932120164a046868d330a3a41647198f7b24f6398c7ef92511f6e0ad43888cf51f462ce427991dd208549d6a2f9013227a45ac84b949b0f66127c7d28fab0db233a46908e0120163e4c7a4934b24ea45ac84b8ce91b7642648b6900725021ecc24f8fa51f561b648058f131f0e36d4817893b1aa63b448ec81f1285645bc64e8c97202e3edc15a87111d4e4c4c7998015180a37246ed8d411a964ae28b7d16b212e33a40f8942b2132401c3d9849f1f4a3eac36c900b1e263e1c6da902f1ae235bc49d8d531da247648b7916b212e33a40f8942b1ac636ec84c916d200e4a048058f131f0e36d48178d711ade354c7688c3f0f66127c77388f518523edc3888ea726263ccc60291a91c8a39747b292b71e02504c29c8ee7187e38fc29e84ab2422405c8068c7d197221848508b3521a9504e96486391672504a8d4cd5311ea45ac84b8ce920163c4c3d98ed11ade35c484c90071b6a40bc7c38dbb22da4a040f8942b18523edc3889313085224ec8d4516fa2de3edc15a871126263ccc00a8ddb1a82352c95c5275a0b239b47318d6b218d33d66a98cf51963376c794c0151e523ccc7b381df196133d66678ee70a7a405c65c892f19ea49d46b452519cc639b4719916b212e4cac7c39309199e24ec24f8fa524a23f146b5947121de45049b98fa31ad23d8c0558ecd250a1b94780892f07c248cc4aa901720c645d27e6ce33187e3f32814cf9703be40a26e4ce331aa630fc773853d259218e459c94131c5e3c0438e92b728fe3d9295cc71126263ccc7538e3322d6425c6748dbb213245b49408f971f863c4c7c38d711ada476461f92b90e224c4c7998c050852484c81a8f9110963c9c7b78ea71c6645ac84b87b3093e3e947d586d923b230fc6438dc91cba3d8c7b292b70dde36547488e8f24e6424438e8e2f1dba44949a94dc99c66425c84c8c3f1b923ee4877871d1c5e3b747c5802f1d8e4a5a95cd2c90c722ce4279919128263c04a129049202d49ce76689f324e5321e7778bd320722554942516f9c6624ec8b59097093e3e94733925128f23e8c7b186e507c23f148a0937321de3b34942916f12aa321a7e2d20709f945be7778bd3250a297c99a54139c6638bc38e8359212231d487851a99c66425c6748dbb213245b49408c3f0f6646a47739097093e14f42559017201a32e4430941322824dcc7669273a50a255490a4c299dce38cc49d916b212e127c7d28e6724a251e47d18f630a7a12ac1f09017201a32e4430941322824dcc8778ecd250a3bbc4aa9335190f489444d50139fae4762a21cccf199a33248b68d7b1b66510a8d4d2c90c722ce4717871d21dd494659c9250a2bf398c64f92be9f9722f49b84dc99c663c547e788bca6ff4dfc93d513da8be44f46e452379c7a3b1c8e74f7f87d619a47ef513d9fe60e1c99c4d959fe23c5c6808a5f1b2a40e454a92e2a423356474385bb0f7a14f42558f3b0e22212c2148f33239a3e44908913d0dde35d47bf4f3f9e6600547c4c93b1bb5387e6bd8e1e9b933724a3752a1839a3a84a3a4dc9a8be47d67f993391c6638fc07490831cda398c8fa81810b6e47a490351f5a18e3d4c81f4d6b9c6638fc2db91e923d5517ea2f8d6b28be47d4627916b212e1ecc24f8fa51f561b649da90a318c6326c71b91d918823724170863923c22f0c7688df89b9331448b5909719d234ac6948c4b0f66127c7d28fab0db24ed4a1a8deb207e3b443d9849f1f4a3e8c0d08c9b18a245ac84b8ce91b7635cc6b88d6f1ada3eac36c900b1f0e38dc8ec8c411b92326c3d9849f1f4a3e8c0d0916b212e526c6288ce90db2310495087b3093e326c628916b212e33a46b88d6d18823e246fc8869178648a47e7902d24be3d8a950d0591cc251c47b187cf07c244046fc91351dce4a826e4cfb70e22353c7568e0320aa10a452a8f2f1b922f0c9ad8df9226a40347738ec91e7d47d6a33945e9ad7519c8b58f57212d432e78090ca9e7f055c8a24dc99f9e47847dc8edd14fe3e6a880ce371c7e31046288bc322021ce48f14c63989e425c3d9849f1f4a3eac36c93b52146326c8058f931c6e47646208c5f18a24d2c3b88c6323b2313c62590970f66127c7d28fab0db24ed4851900b1f26317c9a58c9b0ee231446748d2b1a5250d46f5903f237e3edc3888dbb1ae635c46b78d6d29363e1c71b8c151882176c6e48d4f0e221ecc24f8fa51f561b648058f93269647647538e251ff641547b2856b124a10a452a8e5d1e5e3cfc5e180731f9e47849328fb91dba35ac8774f3fa6b642cc8064dc9a0b2398c6e48df9226a3b9c56e92a11d9a4eda631d2c91ee318e47b8926d00e542ce0ab90b29c4b3a9ca438f332515316671b8c4118b237e45e191e1123e478a8dfcc9b1c6e38fc6208cab0ee2399c8df8e67182a21a47129229205946fe89a88bb12a24afc8d6d1ad23c2061a62cce371882089c5ff8c58a8bf517c8b590971eae517c8b590970f66) (ReplayFast.packedGroup 6 0x305c36c93b51a523ab46748b931932512c7898f871ec607348358feb135e3f5c6dd8fa30c72222c8b583231c764f3c79f8a3b2576392ca15933f281d35b67dc8e8122363bbca1584f321b535c65ec8ae723a136ee60b87b3093e3e947d586d9276a34a45c98c99289633a47898f871ec6073483584290f9e3ccc00a884b1b7635c46b6949b1fe649249ab4db5a00e44f43d9849f1f4a3eac69091d9205e526c84c86d9187e38fc5c987b3093e3e9476882fd0e660e1c8b8905919d239b46da8dbb1e26402c7db930f1cc235bc7868f3f1c6e4fa48ce939d26fe1ce47844d6f992e398451d92ba9e7f38047ca8f489c073e7488d4d218f66127c7d28fab0db244f49da8c172146326ca4d8ff323b230fc817854310e63f5c69091d90f66127c7d28fab0db244f49da8c172146401ca4d8ff324be40ba690cfa305c218e47959311231e33a471b8d211c02402c7c98f48a4bf305c36c93b51a5206847708c9b19da33ac8b58c3f172621cc3d9849f1da24f14806815705b2497c6a7871123ea380c3e7884b08523cbc79f91cb1ade35cc8a28ee71bf1497e7688c9b29361b6461f818d10e61ecc24f8fa524be3b4464d949b0db206344398d210f4e33a482c932b20163edc9bb9382a4bf4c8c6748d6d1ae23c4c7c3900b1f6e40b49a091351ec6497c45d938320b13cfe768949b0db234843d38ce920b24caca258f631f0d401e89e949b182e1ecc24f8fa51f561b649da8d29205e318c8038ce9195e32cc667932b26464c84980c7b3093e3e947f991d9188e3e8c7d58d2b22d6354c6868f870db2402c47e8b93031a3b4407490591cc63264828930101962b740ea8f6322be3edc9508f3f1dce12ac846900ca06f32e464e9036a00f305c89e87b3093e3e947d586d9276a34a48058f13205e476461f949b1fe6318c6908d6d1ae23e1c7c9934b188e3e8c7eb90071f6e1c4449d8d530dca3b447278c9920b23fec753884b08523c9c8ba4e4f9da21ecc24f8fa51f561b648058f13205e476461f913d29363fcc60b93b51a52318c6908d6d1ae23e1c7c9934b188e3e8c7eb90071f6e354c7198dbb1b6a42648b68e3f1726393c3d9902f23b230fc24f8fa51f561b6489e949b1fe6305c9da8d291ada35c47898f871a42402c7c9934b188e3e8c63186e51fae24ec8038fb70e223b447538d531ff610a44258f2722e9393e82c8e6d1cc6431c8288d69260241fc9ce8f4902a23c047b18f0d250238048d592a11c9e4fa464a8cb91ede3c241c2942b202e10849f152499e4e1c4449d8d530dca4854a1c91d11d8e00bc59092971f36352c4998ddaa2eb484c81a8e330536127c8c793571dba3e6c8ba8eef0dea1aa472e90911ec63d9476694392491401e49d86e51c66063414d849f192e399c709918f26ae3b4c76e8ed122eb450487793731d9a3bbc9428f9b12aa3c9c8ba4c63a9363fcc8b587b3093e3e947d586d9276a305c43990a318c6401ca4d8ff322d6305c3d9849f1f4a3eac36c93b51a52476461f88731a4233a462b8ccf26564c846238fa326b6403464d86d9172621cc9c781572016326c6a8909d1f6e176c3888ffb109610a47b7944f1d9a176c7438eb3053621cc7688d311bf24244a298ee71dde40e29c7d0590dd24e3c82850079c02402c7c9934b26d63d2284eced123dd44f684b916b1fe6519c99c913d28de0e1c84e538994764e2284ed09722d6519c9b38c1721463fcc89e946f285a309483d94351bd64764817909d2106326c61f88731da2401c4398c3f1da24f147d98b931936512c7bc9455287e07343e791f4a00f4b24643c2e11bf149de72492baa3eb06846a7944f0852515a9e2cc9b028e4f12a2ace61226a515495d513da12e45ac9b3902f182e44f4851946723e944f684b916b1fe621cc9b5903f1e8a3e1a817d02f0f66127c7d28c171f561b6489e9277190e401c84b916b28cd49dea33916b212e4ed4694502f9eae425c8b58c2520f6338c7a6d4351ee9517e76a8e61282d321e643913d0f66127c7d28fab23b2517ca33873322d6425c625903f1f0e3d1471b8c3f28562dd46288ed105fa478c8cf90590b6e408c7a64c87a27a1ecc24f8fa51f561b6462f8c4b207e517c643946720163e4c9a58d530f66127c7d291d918a23c1c6748fab0db2402c6958dbb22da4a047bd8db5205e45ac6b88d6d29364ed471b8c4b195630fc71f8c191da249dca1581f10842416464892ff1f6e0e942db87111f9a3c747d18fb92052124c7b3884b1ede3c9c2958f9b20022c849924c87a27a425c8b59466a4ef24ec6a987b3093e3e948ec8c511e0e33a47d586d9201634ac6dd916d25023dec6da902f22d6526c71b8c4b195630fc71f8c1916ea46948d191e3233e3f3493b85b70aea3e8c80b92ff0a7a416484f8fb71d4e3fec2148f6f1e663cbc64380151836376c8068d4b0cf6432c824509fa13e49949318c151cce36f297fcc991cc632ac83f8d6928963f7c39c8cd7234a4bfc7294c919932398c61f8e3f182a3f146b5947126e6450483f905125963f7c0a886d31976324293bd27719723274387942521824352803d099199e401c6744c1b9ae635bc60d52519d764a5a695c6e51a563e8a93acfb70e2233d2695c6391c6630fc9039190a0274c4491f8852a27b305c89e916b212e1ecc24f8fa51f561b649da90131a531ecc24f8fa526f6))) (q (ReplayFast.packedGroup 6 0x45ac6718ff323b2401c7f18c9b245e420c9c4922b0ac640fc7a28f86a45718e461f8c8710d22f0c915927723c150fe71986e91ee148be84b90071fc645ac67194671fe64ce4a1691d9245e1e9ca37522f9936306460b8e331f9a3dc432f9198a00f425c8b58c2520f64e0c6719367286a37aca338ff3267236dc8ec9007245e51bc0d0943f19c6425c8b594671fe64ce4803922f28de49ac3d39082a87f50fc6a78ead0f4e415484189af27dd48be7f9922f287e48c4612907b2706338c9b394351bd6176c6a787111c66519c7f99339285a476461f8db9210e1bac32f905f26d6420c5e180730bf23fec75391e124ca212c2148f6f1e6651fc6978d3311b6471479390350a5630147bc9485256e42446e293e4a46340fc7a28f86a45f338c7198c2520f64e0c9b394351bd6519c7f99339285a476461f8db9210e48bc7c3903f0cbe417ca3c908324623de2803cfd723b14e0e9c1900722d63d5c84b5007a00e348c69293831eea50d47f99460990332048644df59dbe055c6fa900ca707401c3d9849f1f4a3eac36c938322d6425c9da8c1726fa428ca4d8d27193205c482c4d3f89da349469c8d3f1a7a4892874cfd71aa632cc656916b212e426470f93311e1e2e4c2a1931111263b9c64a8cb91f9219b47b38f6f070a38347688f011ad1349e80387b3093e3e947d586d9270645ac84b93b5182e4df48518d2719d2402c7c98c5118c243a48ec90070f66127c7d2938322d6425c6938ce9199e30fc7198fdf0f66127c7d29383200e3eac36c916b212e4ed460b937d2146421c9db87b3093e3e947d59007270645ac84b949b0db24ed460b937d2146349c67491d902e241647318e331fae30fc0d2923f0f66127c7d28fab200e4e0c8b590972936349469186d9276a50d46f58c1726fa428c6938ce92656402c8ec9087275a3edc0b89059034a398c7368711199e34ac7198fd71aa613b46649099187e38fc60c8c1518c23b74008935328860a6c5c9937321de45047fb92cb01562a7c43d929d25f646baa21c1a522da4c2499994431f1633d4940523fa47e49b4717885312fe1c749888d6903c643ba9dbc5a31ef53f7e7d18639247e46ca874c271265933d60178ec719ea3d9c6a590e89ef745ac84b8d4921314eb6667916b212e42646308e671f8a4eb47368d6b23be168c6a453ad893e3e94a1b9058a3bf399c7198c15034a477c9b9914125764b2c06593ad153d427690387eea6fb326c803938322d6425c3d9849f1f4a3eac36c9087276a4df2811cec3252d30ae56a85df1bf1520e4c38e0ca6fb349469194351bd61ecc24f8fa51f561b64693916b212e33a48058f9318a24caca4d8c6123b24df48ec8fd70f66127c7d28fab0db2349c8b5909719d2402c7c9932b18a230fc630948320163e4c6288c611856333c8b59097213231848118c612139408e99991a512d249ea615c69f2659520e7db869f265a38cc8098d251a4650d46f58ed121fd4df682c937d18a231848cf932d22d63f5c84b9099187e3e94a418c2b204629d46a4537d9f6e4df46a78711199e3334664916b212e42648b68c3f182a3e947198e630dd23dc47d185db27b64cc4984944325023dec7ef949326b637e489a900d1dce2b540e48add1c3e405c9db866d1b4e2af47068ecd289e09ba9bed32d09da173c3888ab11a9e515c21492151dbe3f5c6598caf22d6425c84c8c3f1f4a37d480681571f460b8431c90232622150c9988a751c3d37d60a3895b26b637d48fe87eea927398c039926526e6524c8a0502395aa177c9888df92476214aa41cccf1cda520c76891aca907481c3f7519f9cda38cc37491ad213f427c03950139f460b8431c9012a34b38cc61f8ab515aa427c0398df8a75b48a48af5383a00e4e0c9d68c9902e2420a9d6d38323b2401c7f993ad1e8a3e1c947908702e2420c8d2942d1cc64684a168f070b4635228d2c27123a9468671b8cab187e38fc15c8b75234246948cf922b2906408c96251219f1a448270fce1f1f8649ea9d6d0071fe6346c90f8f451f0d38ae7a9928e9a5338cc8c753839fe6401c6918d252706401ca198c9b1fe6526ca1691d9187e34a47158cab1c6e3d148df85cf0d3e420c268910126b6321c7d992c9235a47d47034e2ba00e3fcc68d921f1e8a3e1a9c1cdeb286a3c6c7a9928ea3eb1c448fa51ad987e326c89a8951117638fc73091ad2705440671b8c3f178644047e791e11caa398485b86391c0e3a049648e2b15621c446a793ad28e946fe7f98f451f0e4a3c68d9087227a47547f98f4523b246fc703942d193638dc7b892c90bb6353c38884ed293630fc6928d391a7e34f49be8d39285a353c3888e3709da3c1ca4d8c3f12d252549ad8bc323c62dd46a4537da106398c880935b1bf23ecc9be8ee7244b489492e882f038e4aac8a24f71987e3dc2694cfd723b144f6947921f0ee24752690cd1b18b2487c6798f86a00f401c671cf57212e45ac612907b1eea338ca1a4c87987e321a6dacc99289532c62dd8cb0a00f401c6da8ead1a42305c89e87b3093e3e947d586d9276a34a4445949b1fe645ac8ec902f021a2e4c76882fd0e6645c482c8ce91932512c7898f871ec61f3c0e6906b08523fac4d78fd71276485476f8dbb1f4618e46b691d90f66127c7d2913d29363fcc81790071a4236d47688733070e45c47d582fd20b2) (q (ReplayFast.packedGroup 6 0x3c4e7338ee1192e3cfc789928f207e3c6c6258c552146487c32f8d1f1a3a4dec6888bc5186e4c9c719937910d201cc8ed91e12452499476e92c1228243bc9b98ef71d9a3bbc96c8eeb025a33a4549907d073225d48e18f31238a3eec7748915152637bc4288da11b5a3b8c85f928509064cd29fbcf3f184a41eca338ff321063b849fb508fa12e45ac612907b28de3fcc8478ee1212e45aca33907b184a3cfc7f993f72105423e7f1908f18c63d147c3508fa11e3d147c3508fa11e325ca30903f214650d47ba8c37280e4c9a631d08f28c240fc32f90a2a7ef4fdc7a28f86a7ef3b448478e6728c24ce481f90a3286a236c7ba8c37264e38cc9bc807323b647849329065260f4b640968ce9a04e49f4671cd751ff136e674091ce9883310471b93bca66f19ec58a8f01266e4ff2618c4f31672424461890e09a7716ec6878d3b1bb54cde9e990f1266e3c22808cea120214e4672c93909a93396c6a453838cbe508a6a4c9d7257d4f366528c3f1c6e13449e652f5994a158c97a53cda79a463a79fcf3f1a723b446a493831b72338c67487b3093e3e949838fab0db2402c7c98c5127ee316c9268c6321464cac7e28fb704e24cbc7318e33056a356464c857929363fcc8ec8c3f1f0e315c84c8e1b27ae3e8c388944b215e1ecc24f8fa5270636e46718ce9260e476476e908729363fcc6288fab0db24fdc62d8c6321463524995900b1f8a3edc7c9924d056a3cfc138932f1da2168c84c93d71f4636dc2bc8fd70e223f3c6ac8c3f22da4a0498493331ef633d47c54fcfa2d630fc7d28fb926a63f3c87450afa3c216dc45e887b215d512e7318c9905362e4c9b9944b250a3d8c4aa936d25414f5e7198c3f27ae3f34999871d237d3f169c18e1b1b72338c67487b3093e3e949838fab0db2402c7c98f3f18a24fdc62d8c63214635246678c571da209c47e2932e9a93338c9c187b3093e3e946dc8ce918a23eac36c93f718b6318c8518f3f293605c482c4c639e7e4e0c6dc8ce319d2316c3d9849f1f4a4c1c6288fab0db24fdc8058f93249a526c7f991d92132386c8438c6319363e4c61f8ccf1a923b4464d916b187e4cac6678cb318ae32bc7d28e331ee23e8c6fa94931da23e4c61f932b200643fc7db5493a0b2524c7e2935b1bf23edc8068ee70e22353c2ed8d3e9a934cbc34f8a7520b2352484e8c2a98c73f5c8ec51a5839a515a801cc9b18ae400c4b4932f234a35227fbce591fed3cfe67187b3093e3e949c18db919d23eac36c8c5718a23cfc631900b1f264c049c993209f9f38cc7e7812d1f953f167318e331f8a51c48a09373259647ac43d53018f66127c7d291d92706338ca4d8db919d24c1c7f98c5b18a23eac36c93f720163e4c9268ccf265638cc61f9099196632bc8438fd726024cc498893831b72338c6748caf2132526c62d87b3093e3e949838c511f561b649fb900b1f2649346678c5719664cac9809309266224ec8ec8fd71fe634ac6868c3f1b6e45b494090871da250dc28e90591c3e477c93a53119f4618e49368bab262213cc28e8e1ea3bf398c64c8e6d1f8a35ac8ef4c63a3b24e0c67187b3093e3e946dc8ce9260e3eaca4d8ff30db2315c6288f3f27ee316c8518c632642326c61f90991fae48ec67193830f66127c7d28db919d24c1c6288fab0db24fdc62d90a31936318c9908c571e7e526c7f991d9187e426492f93331e8e334291dcfa305c218e4988854310a64ccc91d8cd098c71ecc24f8fa5270636e46718ce9260e38cc7678c511f561b649fb8c5b2146315c79f900b1f264934a4d8ff322d6476461f8db7213245b4940932b199e32cc6578e1b18c6326c9849333233e3edca1f93831b72338c674932b0f66127c7d293071f561b6480591d92132526c8cf8fb719361ecc24f8fa5270636e46718ce9260e38cca4d8ff323b230fc7eb85f920263a9c6ab87b3093e3e949c18db919c633a49838fab0db2402c7c98c5b18a24fdc926949b1fe6476461f8cad195e36dc84390551da2236c0078f7b256e2b547808c811bf150fe82c943f0dd23e8ca498d4f0e22176c6fa935b185637e489a900d24f63b9c0e48ec914d227b480b91430cda071c7b78f66a33f326c62b91a524f6236c8cf905899c74e0c70d909722d6309483d8ce318c231647ba94351fe62f148479167189a37dc8b151bf9da2168c9b88b3924f5316684b916b26ce338c60b8c59214609c484b916b26ce338c60b8c5921463fcca168f0723b2346c8438e2b237e420c64c8e631e8a3e1c90f91a10b4635228dfd09722d64d9c60b8c59214605c46714c599936425c8b58c2520f64d9ca1a8deb1fe650b48ec8c3f19c631642e791bf210639b46908e3709a23d1488093c5235a321c7d9900723ea4b22690d09722d6338c68d921f19e63e1a8dfcce30d3e316662c909722d6309483d9367286a37ac6718d1b237e487c6798f8698b3338c84b916b23b2326c68d8c59212e45ac7f98ce323b2348434f8e2a98b3420c62c921f19e63e1a62cc4d118b1401e7a28e069c5738ac8ea4d219936425c8b58d1b1d9e348489e8cf31f0d338e84b916b19c6519c7f9933926ce305c80390a301d2420c1c3946f1cc6338c7f99467267203a48418e6d1c7e0e1ca378e331ea616dc8f491ea9ea73fcca33933901d2420c8638f53207d4e2631a947f245f31b484d5007a12e) (ReplayFast.packedGroup 6 0x378ea3f90911c864e6c3e990851bc618549f952439d4e35447b18f6505c64a2c9218f3324d148b670790a329363e94916906d245a526c7d2903f1f0e3f147d28fab0db240fc70790a3186e38cc71f8ee119363cfc7128fa51f561b6481f93831cba52048b58d111c1e4dec62f8d511ac630dc71993472336481480592650fde3edc9f88e871ff6212c7b794530a56383c9bd8ed121de3bbc81e54819f0e3fcc7a253839c1e4dec81f8f871c664d1c9c1916b1a22317c68f8d511ac63e947d586d91f0e30dc8cd920520163d8c93687ef1f6e0b8c76e93f11d0e3feca00884b1a66470c7989453223252029c1cff31e8938967128e5d270632aca338771201645ac7db90971fca3a9c6a8852b1faa3dbc8fc4fe59fca1dc46558e5d186e38cc71f8ee119364dcc439829b233a44d46fc90ef01be25444fb91ab19be4b6a9b9cf0b1bd93f968c791e1232638bc3048f0b178622f42de91a30dd64fc489a8df921de037c4ad89512276403491a8cb71f0a3f943ac802f26e54e0e7d586d91c023d248058f92a0db2f149a2937b207e3eac7c386d9234e38947e251a79f561b643458c9b234e38043b88e3120da4a8c9328072a34f3d248058f92a5b74b5c93cd2d924f2110a9b9d37321de4a147778687221147e69458453290d389681f8f87201638947db51d9a52e18fa916cee11c1e428c64d949b1f4a312c32f815f245a383c85191d91e7d48b65e2934526f607ec99c921f1f5641647c386d920163edc7128e5d12722fa491684fd0e3a47cc8fc920320de42146f38b9527e61a6c96d522da12251fc72191030fa648b48d38891025d469e8428de300a6469c9c193f3096231fc34d85950462339c9694e259aa23d8c7b282e31c4947669b588731e1637b2a00c3730bb6521c0ef9400a9373e94a4d8fa51e7e47647d28eeb263e3bac7d2908f1e263e1c99a8eeb1f4a423c9fb916b1f564c547d28fab0db23c6c7898f871e7e476c0c692291e16427c7338ed11c662b8c8778eef22823b349b986eb10d235447d28fab0db2306479f902118964daca3c900b1eca3d8c88a8f931fc24a449af928522ca347c68e8d2f1a66236c7a7927d1bd63c541f089551f720ccc88b927ea13f3d248058f92a3b73c6c8ed8e67192e4afc45d902d1da24de484f51dba3b640b473d8c191da2312c8058f651ec63e4c948935f22ca347c68e8d2f1a66236c7a78deb1d3e399c64b92bf05d222ec76992c11dee3544719914121de4dcc7668c751dde4c1c6478c8d24e238cc60a8e671dc231ec77391fd19d23c540558773101a3a7c87e907921aa4a6c78091b1256e39048275271a4e23ee40968ce8a60f3bbc77b8e33182a3b8498391fd23223bdc76e907d19d214ac1cc8f15243a3c9c86b8fb8a323463c9388fb9025a49f478586eaa60f38cc3ad93072321476e7a4900b1f254c5682c9460a66b4cd478d8fa5262a3eac36c91db031a3c2c3758ed11dc23cfc625900b1f264d7c68f8d1d11b63dd493e8c5324522b8c4348a9123f22f14610929106f607b40fd9165212246546ff8bd325b62d5485353159f4a4c546118dfb18a63c0a99acfab266947667d586d92776475c76891d51c1e428c9a391d923b5526ea4d8fa527ae3c6c8578fa51e36421c78d8fa51e7e4d9c7d58fa30db24eeca2591daa10f4c54a308c4b263e421c5488187245221a45718fab0db2402c7c9935f1a3e34747ba8ff31f46314c64b91e527760dec0f681fb240645947a7865f27e61854677508798a6308c6fd8f02a15f3f147c3928ea93747547d586d92776475c70790a32936475c70793471e7e312c98290af10e63b4499350af9e1637b2a4dcf4920163e4a8abc9b91f45512e6258f4b1c66399c73d90651672236c67453d79c1e428c9a3946527ae512c7338c971e7e38cc61b9157207e384c9608f871176526c70e919b1e8a49b47f982371f45512e5e2937b1c023eac36c91daa7af383ca328f3f27ae526c9b553d782be197c7078c97178a4d149bd8c2303da07ec99c8a9124523fcc901886915c63e8c9f986152121386e7448dad1a99476664b8c4b02be402c7c99291260a30dc89a949b90e63c2c6f6531f989e315498f930c9f8b3d147d59058a80f4444550910aa66b41647a251db9e92402c7c953159e923e4c7d593149f3f29647fc51179d3e35ec27a91170a1644b273dc29b1e1637b2815d3fd205549c6199907d0a560e6490e8f2721af3fc4748911ea3fb3b848fc91fd25aa3b9c2ff90d720193bae70793f7211e3c4c7c38fa5214651947758fa51e7e49c473d8fab0db139ee85193471da2399c64b8c23205a4afc45d9345186e44d43f7937924093bae7d590591e89440e49c9102a2af2a44914886926d6481284fce33186e325c84f9134a8cb51948ab9344a4e34d1c914927123322b8c43490a31da245ac7338ee1192e3b540af932727e62f149a28ee726f607ec0f691412122465471a8eef1dbe3ee41998eeb1a1637aca1a8d191cf645ac7dc852b073248847938f9e9cf7443473d8b6b24863c9c5238f9e9dd70ccc775852b0732488479891da9dd7443473d8b6b24863cc452391da9f3f3e7c87b51dba1ee196c6f753799eca3d8c74f8c971cce4b0477b8d511da23b8476a8c37264e38cc9bc807323b647849328edd21de4b64777812d19d22a4c46d928b24863f5483e8e7b221d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49167ea92450b1e442291acbc51e9a4dec9a652d79d623abc8ea8fb7251d3d366928d231e99377e6ef91a39e7e38be90093a9a50a4ea47e053e1a0ea428a6ecce69015641927a0cf411ecd49fe05293e8a55733246669402a49f14b45e6924e9f131b947c44ee9a3863cc47718962a3f7295419691faa17f3cfc6bd8d751f0a42fc7879284a5f335446bd852d23a6369c0d8914c98b740b47b15449979a0dcc92d5477986e51daa00c9bd1aae50029acc9b913d64d6285ececf21793c567678e351e2942a67658efb21514f9e6aa83d927cd514661b9450a8d730e4a354ff799323fda849cead1ab2424a6fdcdfb2891493662d924ca5fb330c97e4e419c824be2973ce4125cd4bc666192f09a33346483b8ee8a5e7345c9794da19b42342c9554ee39b42342c7715021a042376493f4fc1a0423f0493f54479bb21baa942cfc10dd542de94290b6a1b32ce484854979d4a525a8f9cd5323e540ae1ec902aa7b732649ed5169992e45a29eecca327b940466a790109acf32946b34db99d1236e260fcebf183d3f4e6aa8fd29f1f3e3c86c4dd59ab23752a2ecea328b93cde64e8f36a797036c9e55075993641d27c0cee11f013d0e6ad8f42a8d738e4a355465989e5192944c5011bc548166549204a5971ba496553179c724c5a7fdcd4f1ff54d6e61d935aa78b30ec9e253c99ab64f22737ccbb1cdd50662689418a72b353c9ca5355993e4d5279dcd591e754e4664c93909c13382441154879aae521a694cc371a51418e44b9062a60b4a249825363993e4d8a989cd5726254a269448c1ca68b383c9a2537b9c1e4dea776c88f233945268a4911aa81b503478d546d9a2a345c7f84ce39fc2338c85f52019e7e35dc6bd93d0a3ff412c90f900b1f6d412e625900b1f6e40fa810d0211e7f3cfc83bced120ed42c633692429f93301470890f8a74b39940eb8f54a513475c6268c53251a346c94453b39a9e3a849d953d98a464f62a0ace652579490e5d29242a6df36a4706936f03125052a08d0331252225ca084faf9f1e3eba8b0cf8f22c13ec67c787b31f624e9493e50bf9f1e42fa7e1cfc91f8534b67c78d2ca2f33e3c8bc5289a1624a228bdcf8f22f546267c79188a31b3e3c8c6518b9f1e462a90dcf8f2435474e7c791d2a2fb3e3c8be51cb9f1e472a7f0cf8f1fc14a36825928c9f2f3e5c7e151939f1e17ea9decc3f27793bf67308c9f25814cf615c930ca7fb3f0c7cb93fd1f924f0c6eb51339cd244ca704ce09036202b499e5429a78650a4624c8231bbe06348998dd725a3331c665931a9af32cc4510930c9f1f35e47c752cb986e398c8984f0b8eb24a5a9d8cec727614f0606d93c0a91f3abc75f948ea40b30dc1ee8df8a90736a4a4153ed9cd62ad49f64c5d85a64ada84acc97212947668ec90f89bdb250c39190669eeb37fc7ba4f8f9f1e37b479f546b911e4c5a6dccec71b7149b6719918ea4cb212c928d1c124a147ce372893b22163c8c6ed52439d5a4aba9a3d07d1f45503e71d8011281d52366238fa2a81f39cc515940ea34f1f549574d419a821bba6c8ce331cd64fb285ad0b51b2243e26f1cca325814aa695b84532559307e30b8eb121f14ca60d28d689fdf354c15a87111ecd40de5219036a73335449cc5245a48a3fbc7cdcf8d1f35428e70790a29e0f3c6c7e28f87251d425e6878d0d25064ee6a338ff326714266612907b1bd650d47f99460a77f4efc6748f3e9f87122c7e18d7b21324ee479f927f20413f0e84c93b91e7e3f0c810504b97ce42c6858904aa133426484b916b1e0e50b6994942c983b307460c8bc5183e4aa2815cd511b521d0c8154dcd9b5a35dc6888d1f23863cc4428826b0e823b8a7b0cdcd1ec148b6a4d8fa51c1e428c9168de3234e378c916949b1f4a40fc7c38fc51f4a383c851948d207e383c9a392431cba317c8f98fa51f0e30dc7198c9b23363d14932926d1fe63e8c768946aa487383c9a3937b207e3e1c92187111d4e317c8f98d111f4a3eac36c8c371c6631748cd92051e8a3d8c7b2863d0e2e11f4931926524da3fcc8b58fa3083e3ee45968f0b1da2107c61b93af1dba38cc60a8c9b226a51dc6fc89511aca3b9c4dc83dd08c21c8464a8851253e424417c8cc5198e3b34965921d25a231248968efd22b53c2e79f8f0b1bd9490e7d28fab0db2402c7db548da91a35447d28fab0db240fc7c38c371c663cfc8108f4520163d8c7b28ff31f263edc74f82e3251645ac7d18f4924863ccc81292451fde380498993b319f23fc48968e911d1e36448c9877123fe30dc60a8c9b20423b7420f8fb9240251b46fc887b1372118484892cb24fe33a47768f0b27c2511a8c9d18f1e1649fa8d3cbc5268a4dec8d3903f1f563e1c36c8fc5207e3e1c80592431f6d4786612907b1e99523672e8fab0db240fc7c38c371c6638fc64d8f4520163fcc7c98fa31e923804655877123fe43bc59c8927291a47848c98e2f1786110c8d1913525ae254466f9234a91b38cc72e877123fe32ac64d946b291a01ca901ccdf254948064398f0b1bd951ae61b8e3328d547ce90287ee9bc748b470790a31936526c7d28c4b0cbe057c6f18e0f21463cfc9b588731e1637b26f1cbc5268a4dec0fd9339243e3eac82c8ff31f0e1b647d1900b1f6e490c49c8be91bc613f438e91f32402480c83790851546172c672943d25a5) (ReplayFast.packedGroup 6 0x3e8c6688f62a87f4fa479f51599bbe0c8c6608cbd002223848ac519f869a419a668ccd110963fac7f188491d7a3afc8e993d1069a37b2668cdd327653f8e900884b1fd6212487c91510586474a6e9cae717b24f427a3cce3093e3e946ef8ba5186a3e8a7e7cddf0646330465e80110b4e456285bcddf243e4d3453a8f3f1da24fa2a19cc2520f63fcca3094351bd650cc84191e11c7e377c736939d1cc638ac72c8f790f9e398480381cd156242dc7a28f8719c6127c9008d4f28b2212c2148feb206a26bc7e78eef07261eac0bd8f3f1e8e338c24f8ddf064621cc6608cbd187e374c9d4901d243e3dcc7dc838706863f8c85184f325dd3d1e7a38f451f0e51846ef887318be0e1c7b9904521453d1e9dc921f07ae30f415c912d233a4c5c0a48a9505323bc47dc8e0b215e41ca7e7cc2520f63fcca3094351bd61f3c8a4911b07ae3f3aa19d4331fe63d147c38f04a8673fcc7a28f87251e51848f08ddf10e64754a198f471fe63d147c39433189603a490f4f47a6d6428a92fccab273948ee7758ccb198e1dec3789402a713377c3e1829b198632fc9c454339fe63d147c3903f02e23fcca308f451f0e40fc68d928f23aa478471f8ddf1ee632ac61e8873286644f464d8d29233a44d46fc895123564d644b493be9ad73fcc7a28f871e0942de6ef8e551d564e747369082a3bf3fcc7a28f87251e309483d9367286a37ac671849f1bbe1d3c4398cbf198238cc71d8e371c56487c7b98eb123be3ac46658cc71dd6377c3a78ce3197e33047488ec11d7a3afc78493d11e1a2f340fb867d20ce3bbc0328393216e3cfc2ac915b1bca3b7c766821524b63de417887f12889477e87d90f9125a3bbc1c987ab02f642dc79f8fb90ab23f8c6f284f318d231c4853904ea4eb3afc9e84e1f8c2e14149e85437a4024084a238d751f09431e6ef8b93218d34ae6ef818d192e4afa70acf871bbe063470a53119f564a3c36c8f871c2b402c70a53319bbe063464b8e69257d47ae6ce8fc0a8e3377c5c98c991cc62cc48ce8cdb25893f2e71980ef014a30f48ce4ebb9d4a052487d4c1f983e1eac0bd8ebaa113349469190889cef34946918e76a727342468291cca6433a9ca438453256d4c066758ced22f142767418e811c0930ae761855d1f7d34fe60a928f1e3648d27bacbc51a4a348c7ba4cb39b56094c97692930aba32ca969d28f18fe4b4a84ad00b1bbe06347c38fb7212a3d8a6dacddf172636d28a5ce590482452a87fcbc51a3640fc61b88731da2508a801c7a72105524e2698e0c9beb03a49a6530781224c1a78fcea727323c7c9ca4f719d4e369482053099b4e4c22657c0ab21c532ce50d8ebaa37f0dcc8f94d479fe63d128a8d0f91b8a448a8a7d14f1a8e4542808c74320213f366ad8b8f0bb63d04706536d96423ea2950c55d215d43a63998b7126e533d675793949f173aac9cc4e95a38a3c9c74a4f7b87e6356c7065333a0b238aa984cf6f070a0bb46ad852d22994a067538d5b1b4e0fcc7ae8feb1ede003c1c292b7124a45328b6cd3d1f9f39fc9dc51e59d8a286c7df544b83e249f2674cfc51c0d3c16767869f1e09425e83b90969e5341dc7944cb1a0ee32c2916d07724594c7e83b931ea77341dc9dc5099a0ee426279fcce91e7d421e6748f3e9e0f41dc7834fc5a0ee3f12a4dd077293535c683b8d70a6cf41dc9b35055a0ee415281cd0772071519e83b9466a86741dca19546fa0ee51ba679d07719e54eae83b93aaa74341dc9d05397a0ee4e5a813d0271e7d492e83b924aa11341dc844527da4fa3cfa7d5d0771f55461683b9184a09b41dc82651d1a0ee474292cd07724b1360683b8d80a2e741dc8b94f859f0a3cfa73bd0771ced472683b91c89fe741dc7f95083a0ee420a857cdaf1f7d4f5e7a28f871ee53c0e49d92831f461b948545195a5e6473a610ceef17a6448c1b290c2a1af28ac871519193e6430a827cf1b23aa0e1c85153819a9e2ac49c04f21856a0bb479c8f211fdd46c62ed8f669a771b9469d529b96424a5a811cdaf0eb2408a83cc1891b520c448295109a212398496051fd9f0e49c6712934c9ebf3a247af547d924a114ca3e914c9e1736b475f8f0aa08335441889399208245327afc8391ebe323e6898d17239d3f4e0c48fd2a60f36b476392929a77354c69d5223a0ee488a63acf1b26f539ee2689382a6f30bb47e05117993244249b051159a4a51e66ff8deaa13f0d0ca0252239a3e34749115229a0ee34946919222a3b74e447b15315a6a2381a9fbd1091df94cd64a8935923554ea671b82b927d1338e7878ce29c5f38bc79f4f0f9e7e480478793a89f5b41dc667900b19c63eb29a1cfb7251e3c6c825937b243d4c1694891d723aa4c147a693429e2738148eb937aa11f313462993829f5b3eb436c4eeb9046468a673d0771f8931fe2d1851d26994cee99d8f3ea7a34f4479f52dba0ee3eaa9b9d40d214547e66918d1d1f2b3e54a065147905e071c6d091469fcb3f0c6629446a0973edc825928f1a4a348c78d8f7ea23341dc4258429239a40d4684946d239152066ea8fa2a7074c349bd8e011e9238966928d231efd4e1e2d1851d270d33166658cc51b663c42836cbc5261a3d349bd9386a4d34ecc7b152d39e36428aa1ed1d7214533966ad8f5ca10b4a3c8ea506f9aaa453266bce4b19ae4af2884c18d1bbd)) (q (ReplayFast.packedGroup 6 0x50cc8b58fad1f264a448b28ce3093e3e946ef874f064632fc6608cbd216e3bbc03283930f5605ec8618f3f1f463ee4873901d071a107c5e2906d211e35f285bd433216e4c2c9bd8bc5070e428c61b8c9b24f63b445b88c58a4f74c2c75890b726f649ec1c390a319362f1461b8ce3093e50cc73f8c5f22d6377c4398b7122363cfc7688d330f4e3b3467f8b9f2186433461b8ddf0e9e0c8c4398cbf198232f456d90e71bca1a3c6fc50cd9f723b0474a884b219a3ddc9f08f729afb31542ac8dfb0872379262ccc591e7d49ee671849f1f4a50cc85b930b26f62f1468d9201037a2dc493d8f3f1dee35c470f936f286e3e8c3018f4d1f5a377c4398f5b207e35f47db527ba16e4c2c9bd89af1fd64d445e28c5f1bbe21cc5b88f3f0f4e0e1c7bb90a31ee630dc83a4f4d870e428a985d0b718be347468f8fad1f26338c24f8fa51e364c7c986928f18a64c2c78d928f1f0e42dc62f8fad1f264c347588ce3093e3e947d586d91bbe2e4c71f8ed10f4e3c1c7bb8e6d1ba64e7472c8f63276650147f58f6f1e02467a985cbc5261647244258f871d62379c3d38f76a2cf2dc49df4de799c6127c7d28fab0db2377c3e18cbf1ba6353c9d992ad1ec63b4c49c800d1bcd467e4248fdca16f3eb47c990b7233e3c6ca06928f0d3e3dda8cfd0b719c6127c7d2919f0d3e3ddc90f9167233e3d346ef90b70d3e3ddc90f8c3d1c4a173c758943322d6338c24f8fa510e649ec6ef8271214651ac53a93bea4f73ee47408ed114ea09c479f90a3194a316488d8df924f6455a8b3cfc51c0e3d3461e8cab1c7e377c4398ed114ea09c48ce8f3f214632848c79135266a37e262ccce3093e3e946ef88730342455c6fc4f779f5a338c24f8fa51f0e3edc7bb8fc4a16b3b041ea9261037a480487c912322a20d948e990179b863a5293dcec107aa49840de920126de43e4891915123a637046e1929b1d2a16049e8536f90221c8c9e8519fa16e50cc671849f1f4a3eac36c8ddf10e64d348ff8f871eee339c91d919f178a4c047b582fd2146328461b8ed115f237e479f8ad50ff626e45aa9283286e354470f936ea33f42dc671849f1f4a3eac36c91ff18f64d347c394331f5a3e4c6ef8873233e0bf48518ca1187649ec91d8eb105a6405c169923b180a40548128e111fba3f8c6a890b4a02f354495b527b9ec6396c9ce8cab270631dc9179134a33f4d34671849f1f4a3eac36c8eb12506422470a534798f6377c9ce8c8d190a2f14671849f1f4a063443992c1231e31ac77b8edd1dce08dc9a34f7798f6377c7368e61273948be6ef87c3198632fc634922e98ef377c3e18cc3197e31dc638909aa16b3014708923b1ac642d49e88cd19b063d7a844cd512476358c16992b7180a40548128e111fba3f8c85a93d11b5a3d7a7f1ce911d7e21c49e88d931e2d3f7690090f920ce3af40a4918aa16f3ac4a198ce3093e3e947d586d91ba642dc9418d4f1fba50cc8b58fad1f26338c24f8ddf085232b47dc8fe3281a4d7c8448bc5187a3b4453a93171e7d3f8e671849f286645ac6568fb91fd6212421490351096353c6e98e871d62377c1919201198232f47f188491ba63ac46ef92011d223af475f918927a219f456b90671e0248ec1a68dcb1e7e3c5c8ed8f87243e33449a64fe39fc643e489191511e7e3c0491d91d31d6a37049c98f7712860d949e890c320264a5a7bbcddf232a476c6898f8722f2334490f4fdda12651649d99395255a490c9e884531f463afc6d69369214638949a68f871ec632046738d6324763d7c95b4c819f5a3e4c94c8db4a6d33eb47c9929122ca338c24f8fa51f561b646ef940d23f24d7ca308d250d3e41646f593691bfd404e56d8edd20393346a3582712145476e671849f1f4a3eac36c8ddf1726476c7e24cad9fd621244258dd31d0e3ac49008ec11d0232b285bcdd31d0e3ac4a19916b19c6127c90090b719a23d3491a9345202642dc66893451ba63ac4a198fad1f26338c24f8fa51bbe21cc6408ddf1da24f3a640d06d1902374c758943322d6338c24f8fa51bbe0c8c4398cc1197a169c8738fdd0cca2b6c76e8fa321862e947bb8f6f233e14ac75f91110b1e4f427bbd0932486428c649825f1eed32069df8c811ba6332c6638eeb1d7a3afc78493d11e1a19f41a6906710923fac67a4c819fc6424c8518c3b1902374c6a7924299033e8c170905aa0273ee47608e812026212c7f58849195b43e4891915123a63ad46e1919506ca3a52809cf871ba63eb47c98ce3093e3e946ef88732126428c61d868b19363d1c7d192431aae356c7e29437253207246ee4f4798760b8482d4f779876246c7bb519fa402212c7f58f6f109214ac87c912322a244446cc91d327a237049494cd1a16e2f146e98eb1286645ac7d68f9325224594671849f1bbe480478d940d26be4a3c84492291f0e10a410290931eea33447608ebd1d7e3ee48c593d128d619f48cf93be99a3338c24f8fa51bbe480487c91512476462c7e282c309a250fa85bcfad1f26377c85b940d26be3b4453a943ea16f42dc7c38cd128663d1c6e98e871d6245ac671849f24023f3c7dc8ec11d02353c957884b1fd626bc424911b21f2454468a8d3923a645e475a8dc1272533469df94331c7e374c7588ce3093e3e947d586d91bbe21cc9008ed115f21ccc7e290a31cda32949ce8c871cb2) (q (ReplayFast.packedGroup 6 0x3e8c947903f1e3647549b590a31a1a354c7c4926d20964d5c76e8d2f1a66447a880c4cb215d507e61a8ddea113458ca19916b19c6127c7758ccb198e3a447608ebd1d7e3ee478493d11e1a250c04194491dde419c003921d1e2e44bc6e78d0124b551265e28ce3093e3e947118fa303ee51228c8d16324020bc48c88e911d7a3afc8c493d10292020c3f88f16a32321246909217190650cc8b58ce3093e377c1919201198232f487c90fb1d763bbc4a1918927a236ac9758ef1013e33a68738fb8a42f458c5e28e3f216e50cc671849f1f4a377c0c68e1f1ba64dbca1b8f771f464a3c8ea93e1242e33a2690cc831d66458c755923b1a423a1c6e98d5724fe212c7f5800f10924adc6979191001e48ec9008ebd1f1646228c8d0fb2302174c8ca4d2199063eb46908c8322c62f1471f90b72866377c0c6829b232242246419163216e50cc6ef829b1f8e507c671849f1f4a3eac36c8e1522023b5c62f9163178a306460b8c151bbe0a6c6678e67235a458c5e28ddf1c7e399c9ce818d190a4b0477b923b1d560a6c8328eef1fba31728d6d19b24c63b44a4c510198be42dc7d68f93265a4a448eb9163178a377c43980e9214647f446d93bea83f4a3c81f8f1b23aa399c8328eef268e03a485151919f0e4a3c81f8f1b23aa399c832939d1dde32149608ef723223f1c9a380e92145464691d8eab2402003c42490f91d7a3e2c8c44d219f6e40fc85b8fad1f6e4a3c8ea8f1b1c0e48ec7559163178a338c24f8fa51f561b649c48f631eca31741f08c05204a348477792a31e7e0494a19916b19c6127c7d28fab0db2377c14d9091283e4642690d163178a50cc671849f1f4a377c43991a11c3e4dbca1b8fa31eb603a485151a1a4763aac7ee8c5ca71339749c4508999c6127c7d28fab0db2377c0c69089205a3d8a6fbc6a921f14226007923b1d563172792d0f91e4a447a8fecc371236508a825d163178a50cc671849f1bbe1aa42dd93569907458c5e28e3f1832305c6768ceb216e50cc671849f1f4a3eac36c8fad1f26377c0c6829b199e4d2c9a6930122fa4f847c38feb24c23f1491d927f1f6e399c9ce8c85191a32ac936919329164e248328fa31ec63bbc93a527f9d56374c6ab8f5ca2c749c485b8c8b22c649fc71f8ce3093e3e947d586d91f5a377c9f08c831956317c9ce8e6720963bd47e28f0723f9320e93f8e3f27c2320c752943319c6127c7d28ddf2112311c7d1936f244248ec7ee8c5ca1133eb47c993831d4a338c24f8fa51f564a0c86390891bed458e93f8e3f19c6127c7d28fab0db23eb47c98ddf1f0e3d8c72e939d19564e249c15271a51e3c6c9bd927099173eb47c9929123ae4dec712934a98bb354462e5275a6de3a9487c8ded24e93f767528c05202a38447ee53e19bbe39b4731939ca443338c24f8fa51f5637de82c8f0726f64ce2641d27f286645ac7d68f9319c6127c7d28ddf06460a6c6608cbd1dde4a8c79f927b190649fc9518f3f24f63bbca19916b19c6127c7d28fab0db23eb47c98ddf0536388c7dc8ac12186424487789f31cce4e0c8258dd31dea4dc49d98fc510963e1c78c4c839f461aa43f18fb92186439c1c6938313e6424277acdd31d4a48ec6a88e26a4f73eb47c980a5024a4e0a711cddf0646330465e8e22a5473bbca19916b19c6127c7d28ddf0646330465e885d0b563ee47118fa2a4ff3b447d68f93211e4a448b2927f270631546fd8d3f1f0e338c24f8fa51f561b6485b930525463d8c752927b1cc6399c7e293432476355c6e98e26a4f73eb47c9908f2522459493f938318aa37ec85b930503f6377c14d9140a547377c14d8e5d245e4a8a93fd0b71f5a3e4c982908f25224594671849f1f4a3eac36c8ddf17260a6c6558c4f1bf634fc7c3927f1f5a3e4c93d93bf216e4c1477a923b1d563eb47c9908f252245946278dfb1a7e3e1c65590b7260a338c24f8fa51f561b646ef8c8319264e747338e5d20963d8c6e98e269deb3eb47c9908f252245946278dfb18be377c4398cf103e2433293fcf771f8a398c598939d20ba320c77792c51e0249fc6e98eaf233e4eca93fd2a31ec5389e1698e26a19b3eb47c9929122ca3dd49b9527ba16e3eb47c99305211e50cc948916519c6127c7d28fab0db2377c3e1818d198632fc93d90cd24fe338c24f943322d642dc7d68f93260a43340968fb91f4a2ce47d180cd24f63bd4847929122ca31546fd81fb1a7e37dc7558eaf1eed37de7c38c611d82338c24f8fa51bbe0a6c6fb936f216e338c24f8fa51f561b646ef829b247643e442480071fd64e5c91093e123fe399c8a04df79f8a398c8a0527fa0da313c93f8dfb250634fc6118f8720963abc6fb8ddf195603345c98e6326524e742868c8a9bef3f148448f631cba2fa48abc41922094f866ab92af0faa43da866d0b71f5a3e4c982908f252245946ef829b219a49ec85b8fad1f264c14847943325224594671849f1f4a3eac36c8ddf0536313c93f80a51bf64a0c82e8d3f1caa398c72e8f871f8a42247b150cda70631540928dfb03f642428cfcfeb1ede467a93dd0b71f5a3e4c982908f25224594671849f1f4a3eac36c8ddf031a0a6c777930b20da313c0528dfb20ba308c69f8e551cc639748258f871ba6353c7e28f6324763d94713530b9dde3eb47c9929122ca377c14d8c55024a37ec0fd9090a16f) (ReplayFast.packedGroup 6 0xd944a18e8f23a6430c9e88dc31b823a5494b90131f7133a69f08429206a212c8b18d21216e2f1471f8c6124fe3f7423c92a3039a374c90b943322d6338c24f8ddf064648046608cbd19d2458c85b8bc51c7e3484630927f07ae3f72674d19f1dde44b414c894302924f448e98dab1f7e33a494b53e1a2c64a8c6e993509fbb338c24f8fa51f561b647d68f931bbe3f74671849f1f4a3eac6ef93e11f8a41647c38f791ee6397492f4fdd9c5647549969059251e32ac7c3939d1cb23d8a93fd2a3242e34848b1923b1aae49fc7f5800f283f34f495b52a399c6127c7d28fab0db24a8c70a8fad25463edc7c992911a42346c85b941f1c0a399c6ef9163178a30646308c17199e466c9318c1505363b5c7689498a83f3eb49518fb71f0e42dc8b18bc51c7e3484630941f2476485c671849f1f4a3eac36c8ddf19564e7472d8f631fba42dc8b18bc51c7e3484630941f25463e1c671849f1f4a3eac36c8fad1f6e377c655939d1cb63d8c3818479187a48ec90b943322d6063477b8e1f26de50dc7d18ca325be463c7698c5d1dba107c41c8c051f72471479390251d8251148968e8f22413f7662e9217286645ac671849f1bbe0c8c9008cc1197a003c41c8c0508363f748448e111dde43ec75d894324364f446d58fbf1f5233a6778808d19d14a8e85b9163178a38fc6908c61283e48ec90b943322d6338c24f8fa51f561b646ef928f1ee647546558c3d273a399c72e8e071ec611e43818c5d1072301495191c51e4e40949b78fe31f46463c1f094451dba107c8968e8f22423ee2951d163178a30f490b8ddf2402003c41c8c0508363f748448e11254643ec75d8f3f1286486c05293d11b563e648ce512183160d94890541f99c6127c7d28ddf1eee4a3c7b991d519564f849ce8fc51cce381a90bcd2118c2458c5e28e3f1bbe39547558eaf273a3ddc6558f729a43458c5e290b71a42485c7528eaf283d485e690921722c62f1471f943322d6338c24f8fa51bbe23f40c6829b232243d49f08fc51e0e3e1c81f93511c0e388c7338fc7273a41946428c8d1dde49b49a38edd2916428c7d186e520fa4444255853d020e3b7c80694372796421a87ad1911a42485c8b190b723aa4a3c9a88f7699074dac8515191a3223c046908c8318be42dc7d68f9319c6127c7d28fab1bbe2e4c7f593531e7e43d48258c8319c6127ca19916b216e458c62f8d2123223c047f593531e7e3c547dc8e831d82212442592171d662f1471f8fa51bbe48049f08c471c463e8c74386a9232a4544891918906ca405a87ace2b265a427c82c504b9906338c24f943322d642dc8b18c5f1a4246447808feb26a63cfc78a8fb91d063b0479980151092052c42592171d663e947d58ddf162a0a6c941904b1a223f1482c8ed121ea3e1c7158d53127640fc7118e87056a46546ed8c211dce42e2711cd2119c6127c7d28fc51f0e40fc85b8fab20b238aca19916b22c6320c62f91911e024d4c79f8f151f723b044249217178a377c14d941f1c0e308473390649e2b338c24f8fa51f56377c14d904b1f8a41647c38e2b207e3c545e28fcf0e22338c24f8fa52506333c947903f1e364754863922d025a24ec71194809e2b381c7338f14a0973eb47c98ddf17264ca484f932ca6a748041a682c323114646690921719063acc8b18bc5216e50cc8b58ce3093e377c1918cc1197a4644a0f8e8726a642dc8b18bc51a424644a0f9217286645ac671849f1dd6332c6638ec11d7a3afc7dc8f0927a23c344de904b0cfa458c5e2943319c6127c7d28feb1ede21248338eef1c463e8c1b99186a6a74d4c85b9163178a34848c8941f1d0e485c6418eb3240240744258feb22024654206884923123a0c87c90fb0cfa4a8c49693d11e1644fa80ed1911a42485c8b190b719c6127c7d28fab1bbe06349a88f77251e40fc8ea90c71f8a4164703902d1ef14d4e9a8884b1fd646544248e8321f23ee49a98eef2039461e0fb9186a83f38fc671849f1f4a3eac7bb928f207e47549f0905927123de2825cd21242e458c85b8ce3093e3e947d593511eee4a3c81f91d5218e41649c48f78a323348490b9163178a42dca19916b19c6127c7d28ddf06463bac6658cc7198232f48c88feb2112412c1b289430292430c9e88f0d1e1236ac7d48edd283e4ec43ac8fb91f46074480e541f9dba45ac671849f1f4a377c1918cc1197a4a0c9d9941f1eee3e8c9478b2123aa3ee44e0901ca097348490b919121123fac8388c8322c62f1485b943319c6127c7d28ddf10e6480487d863f1c223c9c8258d21242e464484490fb000e487431f8c8322c62f1485b943322d6338c24f8fa5289234647f58eef1d06338c9d983e10fe23ddc896928f14be47548618e9517a6047c9df4d199a321aa47d1941f25060f843f893b1225a4f4468081f724b534667418feb1bbe1d3c6718cbf19824ecc1f087f11eee44b481f8ecd14be430c74a8de5023e156479f54499a42485c8c8908921f618fc7f58c8322c650cca248eef242e43ec31f91c51a32338c24f943322d63ee41028fbb000e48748b190b719f2338c0e68cff1a063ddc889928f218627048ea4cf98fe2338c8968cf914be4ac48618f7713824212a24cce3093e45ac7dc8bc51bbe0c8c6608cbd203a439ca248edd26a600447788dcd27a1412e8c6910125064ecc61f941f1eee)))) (q (q (ReplayFast.packedGroup 6 0x387c93094369afb48746be930b1d4a42dc7248c451996331c7758fad1f264a448b28ce3093e3e946ef8b9323423c0491d94171d8245447868f090586225c79f9437233e313c71b8de91bf63f147c38d3ea33f3eb47c98ddf17264e0c84f9220a82f48747d68f93216e38e49c18c55188a4a448b28ce3093e42648b58fb91c7637ec69f8fa51f561b6463c93431c92377c5c98f012476488464f8c6d282d46866be930b1d4a43e48338ebf2341498665192c0a68b37ec98f934498db31b495e4c79a43a31e49858ea5216e39247d68f931bbe2e4c9008dd324c2212c7f58cad233e4d4c71c8f0124763cfc9c1922106864b146538fed286d49866e993b29fdb225c49491d2a5633d3c6f5521d98f24c2c75290b71c7a1f3c90e8dd31562073488d8fed2561487685b8bc51c76309c63c87cf1afa4c2c7528e491c7a338c24f8ddf031a3bac6658cc7243a45ac7dc8ec124c249d465092c11dee43e48a890b51e1a446c7848ed10586316293acbc51c6e309c7248fad19c6127c7d28ddf172621cc7db8e071ee64bd47828fc4a4c342dc5e2921d1c6e31e47d6926119c6127c85b8bc51c7645ac7dc8ec11c6e35f463c930b1d4a39247d28ddf031a49d476090b71afa4c2c7528e491bbe2e4c0c68efd193e3bdc87c8f011da24b1293ace77247649d487c8fa31c3e4a24a1b52619f6e4a3c90f8f1b070e428a73bcce3093e3e947e28f071f0e428c1c3921ea43b42dc5e28e3718f23fcc9b38f451f0e487c90e90b7178a38dc7f98f451f0e487c7b98c791bbe21cc8fe8b71277d48761c390a29afb31e49858ea5216e392471e8ce3093e377c0038f9d1afa48748978ed11cee2f149308c271c763ee48b59367210644c48514e77a16e38f498580071f3a31e4752921d225e35f44248e4919c6127c7d28fab0db23eb47c98ddf031a39dc9cb909926e645ac7dc8e3b274230cc4248fbb1fd64eca619d343194207b495f521d90923fac63c8ce3093e3e947d586d91f5a1f3c7dd921d18f21f3c85b8d7d1c7230cc64f8e35244130ce00390b719c6127c6be8c790f9e42648b58fb91c764e8402790c31c723eb47c993831d9a39246ef874f1726063465f8cc118663ed42ac8c6f277e2be4910521da7664d0a7ddd0b71c92338c24f8fa51f561b647d68ddf031a3bdc70f8dd3286e4d0c65192dc9afb31e485b8e491f5a338c24f8fa51f561b646ef818d1afa3bdc70f8dd3286e3eec3e7934319464b027ddcd7d1c3e50dc9b78dd31d8208147dd863f1e4e001c7ce921d1092495c9298c7926163a9485b8e491c7a338c24f8fa51bbe2e4c0c69201223644bc8408ed1178a498467e8cfb1a8e34cc88f8e951b0e0d94a3d8eb9225a374476c91d322023c0496390831f8a3e8c9448e06a25f059c88d4e35800e4054752923b18b935f600390151d4a35f491d8c5c9afb42dc0038d7d274238dc76082051f763e7490e863f109231e49858ea51c7a480471a87cf223633f467d888b1da2351c7598d311a663a541b2947b225a44bc6e88e8d23a6182c492879124b6489c6d593d0a4c349846758ced0f4e1a7c8be4d479c6e309c7248fad1f26338c24f8fa51bbe487c9af8f87214644c47e24e359c923eb47c98ddf17264e0c9108a3b19323b4495d4d7d90923fac85b8ce3093e3e947d586d91f5a305469f8bc51f0e3d146be8007202a3a9491d8c5c9afb416477a93b326853bd6724911698f33a9485b8e3d188a3eb47c9929122ca338c24f8fa51f561b646ef818d27f23b0463c8bc5260a38c48368c551bf6308c8638ef52686488442480071d0e374c6ab8d6324763fac80a8e9d256e2aa49cf51a192864f4277acc79216e31147d68f93252245949828e3120da31546fd8bc527f23b049858ea519c6127c7d28fab0db2377c0c68c23218e4d0c9108dd3247643e263cd0b71c923eb47c9929119c6127c7d28fab1bbe2e4c4398c271c6638dc71591d523ae3814996928f18f24efc77a905925ea14748514c79a16e3924671849f1f4a3eac77a9059068628ec63c4ef5a61642dc7248fad1bbe063477a91a11f6e3bdc70f92c1194650da6b5cff328c238ac71991e0a7f3338c24f93f8a61742dc671849f261638e49fc83931e7e01949858eef216e31147d68f9325224594671849f1bbe1d3c65f8cc11ad6430c7dc8e3b1afa41b26b5d0b71c92377c5c9887322d63fcca308f4523c23e1c6138f73243e35ac84192f5070e428a9fcd3f91c6638d45e28fb922d642629fccfad1f26338c24f93051c5638ec9fc4e39988a3eb47c9929122ca338c24f8c4f1c6e38e46fd8fb91a7e45ac6a38f86a7f34fe47f9530b9dde42dc7248fad1f264a44671849f1f4a377c3a7818d197e33040bd885d0d522b0479f930b178a38cc71b8e2b23aa475c9968ff3251e45ac7d18f87218631cc2ac8de522b631a476f82a7201a31e47e2916324762f147528eff1dd6377c4398c5d05a60b643a19015205647f48a386c12145458ea1b92891dea3eda985c85d1e7e05ec85b8c451f5a3e4c6458e331c624c2c9c14c799bbe2e4c64c92ba98e7377c3a78cbf198231cc63c8de4a16f42dc8b18bc51c7e3484630927f1fba0f5c67493e11fd64d4c79f8429206a212c8b18d21216e2f1471f8c6124fe3f7423c92a3039a374c90b943322d6338c24f8ddf064648046608cbd225a3fc454a84ad1b8a) (q (ReplayFast.packedGroup 6 0x3ee47d2818d1f5a3edc9ea8fa325823bdc71b8e33184e3e4c5c9887324763bac85b92d11cca377c0c68e6d1c7e4e749608ef71c6e38cc7d68f930a7a1b947c08b931da235ba7c0d32d14fe3e049e883730a5a442c8f980f91a964a1a91dd0a325ea4cb40d08a7f24763b9c5c78df90bbe3cfa91dcddf1f024f441b9852d221603e47d0914f1e024d52649d383191631b497a856d21461ccc9df53f99cda3bac85b92d11cca377c71f939d1c6e38cc6138b9310e64a3c7b9921f25ea413a70fceeb216e4b446ef8e1f1cda39949fc8e1f1a9e3bac85b92d11cca324c7d68f931bbe2e4c78d928f1eee48ec77590b725a239946498ddf1726319496281331aaa50da91dd30d18da04cc6aa9436a7f34fe491d8e3f243948ee6a78eeb216e4b447328c9319c6127c7d28fab0db23eb46ef818d178a4d0c96e80d11aaa50da9fccd4f1dd642dc9688e651926338c24f8fa51f561b647d68ddf031a4fe46a78eeb216e4b447328fad234648ec7368eeb216e4b447328ddf1c7e4e746138c93172621cc63692f50266428c6b09436a4773dcc7db8c491aaa50da9fccbc526864b740688d55286d387e671849f1f4a3f1470f8eeb216e4b4473491a318923554a1b4e1f9a9e381a930ccab243b38dc9ce50b799c6127c7d28fab216e38f490e9261178a38cc71d8e1f0c7e4fe491d8d431a8a4c448b58fb91d8246547558eb126654c4691d93f91aa2420a91dd3f9216e49845e28e371c664874671849f1f4a3eac36c8ddf031a48ec70a9311243e47543d38fc520b24f1c70353f99c3e21247f5926127f2374c9a853f9a16e49845e28e371c66309c90e8e4919c6127c7d28fab0db2377c5c9818d10e64fe291dce1f10923fac9308eaf1ba63d729fcce1526223dcc90f8f1b23aa4bd47a64e1fa16e49845e28e371c66338c24f8fa51f56387ca1b93f92476476c6538ca91f8a416478390a31f0e38ac1c3921ea3b742dc9308bc51c664fe491d8f011c6e309c90e8e4919c6127c7d28fab1bbe2e4c43991db1f0e4a3c7b991d518da41647bc8c77245e44d473b4c6d98da4b128edd3f924763c0490e91daa7f3387ca1b90b71c92338c24f8fa51bbe06349fc8ef71ba64dbc6f18e071e8a3fcc7d193f91ba6387ca1b90b724c22f1471b8e331c923eb46ef818d10e64a247db928f1ee6487c78d91d51eb60e1c85153f99c3e50dc85b9261178a38dc719921d1c92338c24f8fa51f561b647d68f931bbe2e4c9fc8ec11bce35ac99691d522d64a3c7c38f6318e648bc87c8eab1d5e4e8c7fe8fc4a7f342dc9308bc51c6e38ec90e8e4919c6127c9fc8fb922d63fcc7a28f791f0e3dcc90f9003245e36d270fd0b724c22f1471d8ce3093e3bac6658cc71c3e500c8ef94031c3e42dc9308bc51c7638cc90e8ce3093e3e946ef818d1d7a319c7f5931522d63ee46f391d526223abc67251df9e123c348ef94031c3e42dc9308bc51c6e38cc90e8e4919c6127c7d28fab0db23eb47c98ddf17263b046f38d6b265a47548b5928f1f0e3d8c9178c7321f23aac96b8fc5193e3ff28efcfb922d6477c98a90731ede35541888da9070a4532639d0b71c92377c3e18ce3198632fc7778ac121860854639909aa62b387c930921d1bbe06347f98f451ef240b498a4c679b4e3af475a94031c3e42dc9308bc51c6e38ec7198ced243a38f47d68f932522338c24f8ddf031a4b9c9758c6727f23ee4758916b23023fcc7438f79205a401a633cebd013e38146f3ceb102f643e2a01ceeb1996331c44b89292805498685b8fad1f2648049308de7286e319c71b8e311c724c140bd8ec11d62352485b8c4518ce38dc9a2921d19c6127c7d28fab0db234fc62f92611fd6433470a4c6798ce42648b58de7286e498485b8ce3093e48047198e3b19163ee4758817b1d82352485b8e331916338c24f8fad1f264e0c6138e49243a3e947d586d918ea3e1c7b1922f24c23fac9cb8e0118c23eb47c98ce3093e3e946ef818d10e64c44a118cac9a93212487c9151112e4622656d09326e5379e90e90b719c6127c7d28fab0db2379c71b8c751f0e3d8c70a9261216e379c7198c8b19c6127c71d8fad1f2638dc9c18c61213245ac7dc817b195a424c7438ec11d6248747248e3d1f4a3eac9178d4921f2212431f9397232a4ce49b98d631902416263ad28f18ea487a6a4d0b71bce38dc7248ddf17263c0491d9221194e4b126f3d21d216e3114671849f1f4a3eac36c8fad1f264d1469f8f871ec6379c6ef818d194635226f3d3431bce319c7188e39260a05ec6564c67a16e31149a28d3f1f0e4874671849f1f4a3eac36c8f631c923eb47c98ddf0f86330c65f9383001a426c1af91049bcf379ca06937b1d5e4874671849f1f4a3eac36c90b7188a4d1469f8f871ec649847248fad1f26377c3e18cc3197e43349c1800d220a3b4c6a792ac9bcf42dc622934524c23eb47c98ddf10e6212c6f38c5f18cd379e4258eaf216e31149a28d3f1f0e3eb47c98de72705433685b8c45268a3eb47c98ddf10e6319e6328e3118ce4c1484990cd19365132a06cce3093e3e947d586d923f23eb47c993ab2392347ca0653459f5a3e4c948916519c6127c7d29344a4c342dc7248fad19c6127c7d28fab0db2377c0c68ef71c3e374ca1b92612685487685b8e491f5a338c24f8fa51f561b646ef818d243a31e49a18d7d1dee) (ReplayFast.packedGroup 6 0x416470f90b725a2377c6ec8e551cd239ac72f8e071c563de46498c4b207e38942e78ab1039a515c7f589af1fe245647dc8e81223609ec768943e9fe3338c24f8fa51dd64bd47e290b725a237647348e071f56416472f8f791e0e3e1c6498c4b207e38940e68e6b1c56387ca2b8feb135e10a481a884b1e4e471455885cf246a30f472a908322d6377c94184ed07ae09c490a8ed114ea45247f8912d21462d7c8ce8f3f02763a446cc946b1f1a3bc49e88fb901224492649ceeb19c6127c7d28fab25ea416485b92d11bb239ac7158fc51e0e3e1c91a928f1bbe21cc7008f731da20e1c8518c3728453766671849f1f4a4bd47838fc51f0e48d471f8fab20b2420c6ef818d273a32146558f731bb23bdc6498ddf1bb23bdc671849f1f4a4bd47838fc51f0e48d471f939d190a420c0c68c8d258239dc7d14c939c56324c7d1933d2582381a73bce07267b077c01793d09bb3338c24f8fa525ea3f147c38f07246a38fc6ef939d1f5641648418dd91c564cf47d18c8d99c6127c7d292f51f8a3e1c9478cab1c023dcc6468c851bbe21cc5b88e771e7e26e4635533d99c6127c7d28fab25ea41646ec8e2b267a50dc7758fc51f0e3c1c91a8e3f1bbe4e746558f732442420c8b590b725a210ac1918873197e330465e8ee1221e3bbc53f896f21c63ee479f8f011f9e439c7818aef264e428a887d2f51956338c24f8fa51f8a3e1c7b98c8d190a3c1c91a8ddf10e6463c76e910f1dce14f463590a2a21f4bd465592210342338c24f8fa51f8a3e1c7b9928f1c023c1c91a8e1f1bbe21cc88780f91f8e3e848b38f4d24022cec55e91889e9b3cfc8fe8f4c9bb34cf4a1b8ce3093e3e9477592f51f8a3e1c78392351c7e377c9ce8cab1ee64a3c7009221191a420c8b58e1f216e4b4414d920119263e8c6ec8ce3093e3e9497a8fc51f0e3c1c91a8e3f1bbe4e746558f7305363ddc8324dd99c0e376493693bf20ca3b745c78eef069641f47dc839901f23f1c741811f1f4247ec8b38dbf1676474a649ceeb216e4b446ef829b09b6419299ecce3093e3e9477592f51e0e3f147c392351c7e377c9ce8cab1f56416484190b725a210ac65f8cbd267a338c24f8fa51dd64bd47e28f87251e380485b92d1197e377c2158cbd2442324c872910713522dc49df533d9c564cf47d18c491c0e3ddc87283ef21c5312685b8c4923453dde671849f1f4a4bd47e28f8719563dcc7d590591eee3a849c48f789eef4bd491085db19c6420c8b58eeb216e4b4411790c312aa127c05593bf1dde3e947e28f871ee63c1c91a8e1f1bbe21cc9008f5d1ede40e40838c82a67b3bac85b92d11bbe10ac65f8cbd09b62d948724c939cfe4bd4841916b19c6127c7d28eeb1f8a387c85b92d11bbe10ac9008cbf197a03441f78b651c0e438c7d18ab11d5a3bbc82a89af22362dc45cf8f3f1006430a97aceeb216e4b447d68f932522338c24f8fa51bbe10ac5c98cbf197a399497a94611fe6324c64c92f51e364a3c77590b725a239947d68ddf031a4cf477b93d525823eda99ece1f25ea4cf49df94611fe63bac85b92d11cca39b47d68f932522338c24f8fa51bbe2e4c14d8f7725ea4cf49df8ed118393dde8eb8f771dca4e7471f8bc5281a1a746bc905d09b64b147d18f01171e459a7bbd2f51e364a3c77590b725a239947d68f931bbe2e4c0c6829b1f6e3ddc6228e331c624d1498692dd18da07ec91d4c93a86e04cc6539107258a31b477b8b651af24c347d191d718ca324a6bccfad1f2635e2772cf1b251e3e1c671849f1f4a3eac36c8fad1f26377c3e18cc3197e38cc7188bc5261a5034772884b24d1307678d8eeb216e4b447328fad1f26377c5c992bb147629d47a44c93a5ea3c6c9478eeb216e4b447328e6d1c3e377c9ce8f771c7e490c5e2940d10954cf677590b725a239947d68f931bbe2e4c2b68c99258a31b499e52f599323bac85b92d11cca377c5c992f51da23bac85b92d11cca377c5c992c5192648d460e93451c3e3eb477a92351f0e478460e934527aa3bac85b92d10ada4efc7808ce3093e3e947d586d91bbe21cc6da8f6327663dbc1c291671dce23e44c390a3250630ec3458ddc9deb3edc77a8f76a5eb50dc0998ed12589459e706914f1b4a459a91dca2105be42428b3c52d27a1324e70f8c991cda3bac85b92d11cca377c71f939d1c6e38cc71e8fad1f2610ac5c9818d197e32f46499437026644cc8838c6d21c63bdc9c18f73265a3bbc7db8ead156248ec8b353f981224a5a9eac2ed07e64f42a2cd459070e3fac980523b9fd63d72649cc931cda3bac85b92d11cca377c71f939d1c6e38cc6138c1d1f5a3e4c9488b9310e648ec9ea8ce3093e39b477590b725a239946ef8e3f273a38ec9fc8f871e8a3fcc8b58fb91c6e38cc6138e3d1f5a3e4c9488b9310e64bd477590b725a239946ef842b197e32f475694591fd6459c777827b21c615b479f52f5a65a381463692f50ada428c28e93bea47739b477590b725a239946ef8e3f273a38dc7198c271f5a3e4c5c988732706322c63692f50ada428c39993bea7ab2ac47ac92f52659459e4d78eeb216e4b447328ddf1726446c7688d39258a4c042b69166992739b477590b725a239946ef8e3f273a38dc7198c271f5a3e4c5c988731926338c24f8e6d1dd642dc9688e651bbe38fc9ce8e3b27f23e1c7a28ff322d6))) (q (ReplayFast.packedGroup 6 0x481e7759206a4733bac91c51b79dd646da819ceeb206546d677591b4a3733bac8dc51ed9dd647b298dd31b1f2d415e82b8f969baf3bac6eb531da63a3e5a70cce191f2d32f615c932ca84f0294a1352eb9d7a36bc2ae92ea997f236c8bc52358de2354495b4e739d3e317286bce7321ad4b467328ca5258942de39c941b9ce2506a6c8cd11239945467c58eab180a38448a850bf9f2e4c7485f8ff91fc1320e6ef8873178a4a3c81f8f1b190647529cece871aae45faa3ccddf26823ee4671849e9f2f3bac7cb52f59f62430a775ceeb25ea03a4a3c8eeb25ea3b4446d939d1b223cfaa3ccbc528f13bae77590b725a248d4735939ca46b48d477b8eeb216e4b446ef842b197e32f488390e513524cf49df5235a46a2f146618eeb216e4b447d68f9324c248d48d192f5195e50dc7048d5f19c6127c7d293d122ce05c497a5167a7724c047d18feb1ed6459c47c8f3f1fde37649a25261a1464d7c9308e6b27394f4691a8ced19d64bd49e8838502e234b29a2d235178a4bd477590b725a2338c24f8fa51f561b647d68fb723fe4a3c90f92611cd61a7c8ea52359dd642dc9688fad1f26377c14d908f246a4d1499e8f3f1da24e7473580ab20ba38c49c181fb21214f468d192f5195e50dc7048d5f0a7a459c46289cb27a148d6a3c92f5246a322c9a1927b1b214d0e0f893be9bb33bac85b92d11cd2377c2158cbf197a22fc3bc90e4995f32bc9df933d99864bd47d68f9311b607c44b49372a8f351e46618fad1f26347c6929372a8f3338c24f8fa51f561b6466190a323f23eb47c9929122ca51e2657d0b71dd64184657939d99864bd47d68f93252248d48eb90a301d205c49a54caf9dd642dc9688ddf085632fc65e8e6b195d48d666192f51f5a3e4c34f82fd0f4e4dca661ccc325ea2be479f8ed11f5a3e4c91a908f273a4d146ef8873267a1a2c6ec533da46a3eb4671849f1f4a3eac36c933d2686330c97a8af91e7e3b447c9908f273a4d1469f8f871e8a3fcc8b58ea91bbe21cc941868b214e26e43fd8b551f4650dc8068ba527d54cf67758fad1f2648d4847939d268a42dc9688ddf031a39a49b0cc9b26c14e7691a8c25273a39246618ecb25ea377c99e8c351ad61e9c9b44d6b998648d497a939d1bbe309499e869f1dd63eb4671849f1f4a3eac36c90b725a239a49a18d571cbe3aa42158cbf26f64d347c38f631eca0b8c6b5939d1c92377c91a8c25267a30d47758fad19c6127c7d28fab0db242dc9688e692686397c7b182e325ea3d948b58873186e4ebc8068cc32506355c75493d51a0a342497a8d571d0e358c2148faf1f2227b46f953d5a55a4f54a1b8ed1240935ae6f5943528da0bc481a8feb08364ab46b58c5d1dee3cfc78087791bc13096612907b26ce3dfa99ed2f5246a3bac7d68ce3093e3e947d586d9216e4b449ce8e692686355c72f8c3719863aa46ef88731f464cf4921884b1fd63c640078f871ec63214a1b8ca91ad63cfc7689490990b4bd48d18e0918b94e769ce92619c7e49846ef539d986e3b4491a8fad1f264e0c6ef88732845330e91a8eeb216e4b447d68f931bbe0a6c4398c8b1cd6330c71f8c371c664e746428cab2706197c8a04cc39dd642dc9689235191639ac7d68f93211e4bd4671849f1f4a3eac36c8ddf08561f0c6618cbf197a4d1469f8f871e8a3fcc8ab8cc72686355c8f38419220a426c7698ed9281a51d494592aca3cf48d464592f51dd63eb4671849f1f4a3eac36c8f93211e4d1466393431aae455c69f8f871e8a3fcc85b92d11cd6377c2158cbf197a3d8c7b282e3281a4ecca3a928b9dee3e8c26d90e4a81b4bd491a8fad19c6127c7d28fab0db2322c66393431aae455c765884b1e6650349d5937b2515331e6ef818d1845455e69f8f871dd642dc9688e6b25ea338c24f8fa51f561b647d68ddf0f86330c65f8e9f1d4e3d8c7db89d722ad48d691a92f5198e479c34f8bc51c7e306460b8ced19d64bd477590b725a2338c24f8fa51f561b646ef8ccf26024d348c98feb1f0e32ac71b939d1cd2397c8ff8f631aae46928f3ccc7246a2f1460c8c1719da33ac7d68f931bbe333c8f39267178a4bd476889691b223cfa933cc9b198e2f1461b8e3f25ea3eb47c98ddf10e64cb46558e37231e3b444b4919d1bf244d499a8f3ea3cf464c9a58df1182e30646678eeb216e4b447358e3f1bbe38cc9ce8cab23ce1bdc8cd92671a520a6c9318ccb2256136c1a592d8a4c7306460b8ccf1dd642dc9688e6b1c7e377c719939d1956466c9318c9b186e30543e1829b10e6330c65f913529322b7445d90ac998f48d45e28fad1f264a446ef88731896331c8718bc51bbe21cc8fe50e39ad64efa663d36b1c0935ae57c92f4a46b2f1461b92f51bbe21cc62f8d1b246a35ac76888db1e7e331c56a8c9b1bf1331e76592f51db63eb47c98ce3093e3e946ef8873199e4a0c83a930d245a4cb26c8ceeb216e4b446ef829b1b21332e97a8edb1dd642dc9688ddf0856332c6638cbf197a264c55a90e521c60fbc89c4d6b986e38fc7658eeb216e4b446ef829b10e63fcc6b5946f1e8a39ac7c3939d1ee6318c6429141a26a31c48a052358f4e4bd6671849f1f4a377c43992f51f8a3c1c7c3928f246a387c71b8e331c023dcc8278ed1264d376656a90a69c3f338c24f8fa51dd64bd47838fc51f0e48d4841916b1f56) (q (ReplayFast.packedGroup 6 0x3cf2962d27b25893f9693d92c2a26b42f489a53d59f064b02895cd4d225544a66f09128a57b49ec95e52bba4f64aea878d3d521e142466a69090a1df353487750ed9a9a43b2875d3d521d5438675490e0a1bf3aa486f50dd9d52437286dcea921b543567d790d4a1a73ebc8694df9a17a37e29ebd3eb09ad3ef67548fbc99133ebc6444fe79f5e3f9a6eed0bd1bb9429e85e90a69c3b42f470e50779dd641dc4d94f5ba17a3d6a764d27b27724ca2926cc572499420e7d78c9d0932270c7f350b79bbe3bfc99e9107005242daa30cd9d1b4a47427f9cd9f06224632946ce331c6e4a327becd9d1b4e382a681c02f1a063d741cc8e97252d3c8649d8f209a07176c6814ce19f5e434c6708f7ca0334da47258e49203130964088f0aa79b4f346ef516ba2d6384a9dcd319125e3f0a709ce13277230947f9908328c14d766ef8e6d194e4d72a16cea11e7536367848d8d25095186a308ff3277250b4764927b19324f5c76892c4a88f511c6db8fe49d9349ec9dc8c991da24aea8b6d207101a43f284dccb523694f5e6ef8151193238fc73693d7187a46ac0a08cd924de46da841cd531cc63984715900704e25162862d27b21894ee69dc9082a6cf2d5c97c53b99c2605c407493b89fcb3f0c7f28f0d2065506e6ef8f011f864ff4a0d8f109c273b447f98c251c264d9c8038ead28b61c44558909b08523fac81a89af22da384c34f87a7277145b68418db51ef21f3c8a4916d22354d9e85e8f831bbe51849b390a319363b4461b8ff3184a384c8168df9226a3de47738ec91176254475183e1257e4cc496f93631aca392477b9083192a2ff48c78d5105a64ff476e8d2d18ba0e140078c051c1a4954812901f28ba511c7488fa91f09426e85e8ddf28c24d9c8518c9b1da230dc6128e3f1c26353c84d86fd1c25426e84d8cab28ce38dc99a869f226a463c813908315ba254476e910523563254a47509ba17a51849b390a31da230dc7f98f451f0e508c7b953d794764f5a882d27b25764b0c73291e724fa0fac334931aa3c338247064d358ee249e2709cc251fe63d147c38c83217a49eca308ff31c564d9c8518f451f0e32bc9478f7f1dba30947099007186e346c70093351986326c64a913515ba414484192791a6a353ca478969204d34d66eb89691a6949e66a68ddf193637c47198c371c7e39aca3b90ef069649e49ac5461a8c24782709cf83217a4d9c7f990a31c5630dc6508e131e8a3e1c65788bb226951867f99460a66b42f46ef8e37187a463c71f8cab111e467464d8df9266a44d2663d27d23cf375c8f38dd719a6331ca0551e7a01236cc9424c5798a2315c9864d039ece340c71453ed9a9a38cc9f64eed9bbe30dc5ba8e371dd9331e6db9284a27f42f465481c918d552366ef948d250536466d48d909b0f31046ef4d8da28240ca6c5cd8b1b1a361c9ff8cb3011a44fa8abd369060240c28a0d1071e1948d60078c8b038648d48c454639956518a642cd7b0a5a36a4642914ca923347c68e91c8990b225c49491889e2f250c78b4e859a263a1468f91c89e333af487d4f7f9bbe51847158d29214541ee687893b0756376a6f0c42b1bbd3ebe4fe8ddea7ab2c546ef53698646377a6b5c8fd1bbd4fae2a18dde9d5304346ef527b9726377a720c7c31bbd3e0e0c68dde9a9b0a6c6ef50bd90e6377a97bcd131a2a446a8c1c0e9230533de2dd8cf6a25f0e4c89753439a7a4ada696cced19d61e9c34f8d2c99ef343c7c451b18e2246c28c1cd571d4e3acc74391830e222f1460c8d571d4e346c62f8d1d1d0e3e4467b8d571d4e3acc743884b1fd6003c645934323a634c4a294cf7a8b64c4c9a7947519ee377c5ec8ae7209a368c6ce901f05a6320c97b8f871e8a3fcc8b58ce3093e3e947d58fa30db24eec7b2900b1f2642f47598ec11d0646046988d4ca17b3ee47b690a31eb24c3472e90bca30710a49a78bd915ce460c6d18d9d1a623e0a8c1c41b1916347475991851f8249649e1918918ba3af46978e4123054d0e7598d2f2689322e3bd9398a68b3fac007884b1d7a48d416991949bb339ac055812521d93cd66ac8eaf146a3cd49578d072392212a8b3ce93255d4f46719812528fd50de7f59486a8d3337c95353599956326c4398df9226a46744a891ab26b251a2657c65f0ee23dca8a5cca522953db671d8c371ed9435e72f88d521ad468e4fe887307ba4d92930d39f1452453273dd34120d94b467328ca525a231b473d50e994ea43a27d6cf631f8a13446da4cc39c7e377c439921f251e32ac61e8f1b214644f464d91ab12a244d28e7cd9d1b5649628bfcfab0db2385282acd5119da33ac7539055197f25a465f4f099b6636dc7868f089a6b49f48138d77250934de24f8fa51f894efe75a8ebf1d1235d4757948f17b23d7442584291fd63ccc8e38fbf277e484c42490f921f61c44046892d24a2403c2d581370bb6406c69b8d3522fe473c1f283bb24294efe1e090aea67b377c5c990331bae4e9478650e59f561b62883cdb11e214fd66ef89fd27e94aae6d487bf1c193e5e9558f96a8233baca0854299dd650a29feceeb27f94cde7cb80ad03624cda8f7ceeb23dd4c667759318a817502c7cb50059dd64012830d0611f2d4f0e77593c2a7bf3bac9ef4f119dd63c42804d0091f2d3c267848f96a3673bac8d9526f9dd649ba65aceeb1969) (ReplayFast.packedGroup 6 0x4cd479f4e079c2e51cc9388bc5219e346c90f8c3d1f5639b49478e070b7609c48ea8fa1219e51cc9388bc51a36487c71b8c3d231e247c768919c9f4334ec10e8fa124da4a3c8ea9271178a346c90f8e37187a318464c938d237e398ca3892c520fe49f49dc93191e123f4c7e0526da0b2401c7ea926c9c0f4a3c78d90a31c2e49c45e290cf1a36487c99a8f3e9c2f433c53a928f1e36385c8ea8e072146168c8675465a51e475468d921f18c249c45e28fd119324e3423590509c0f433c68d921f251e3c6c9388bc5259651947034fd59a1e1b9476e80151faa3024798883d241a325c73393d522d23bdc64a8e2914de055c7714e17a8e649c45e290cf1a36487c9478e1714ea433a70bd1d51c2e4b4aa39d283219e51cc83e9271251e3c6c8678d1b243e4a0c5e2947323aa37c42d190a2a0fb346c90f928f23aa509c79f51bfa51e47549388bc51a36487c71b8c3d18c2398c9c68c9928e241fc6c65473a19e29d4867928f1e3651cc94190cf1a3649c45e2921f1dda3cfaa39c2712145433e9478f1b24e22f1481f90cf21463b4499354418f9e1eac88d50cfa69a0e1c8674cc79b1a49f29faca4327ea40dc1f79061198d34fe7c292011aea4082958ca4327e9381e7e28e069b634ee493e9039288d40b6a238fc324fa375c9e98f10a19f40fc94791d5219e381c8638fc4a19f4d347d590cf1a1a49c45e2928f23aa38cc81f8e6720ca431c82c902d1ef236c477b92b11dc249c45e28e671a563b4c64b8e3320ca3bbc69f82e9288249c449d8d531dc23bbc99585bb19ee51cc8df8c09002a3fe47ea8fe120fa4c0c1998fb8a8834a0c61f8ce3093e510477384ab020e403479f8bd31ad648e446192d4a883354c3728bc51f123c8ca2052b19d96429459c92d31e7d36c686390591b62401a867cc8324e136c67339176a1a343446d890ce9a4b33d478f884b29273dbc1c292f8a01f26ec31f90f921f624b480752939b4a0e14a4992929dd73bac6928d2325613bae9b98d1f1a3a4ac27d7c68b214d30c66b89488a6d3327479b90d308b636327d8c60320c2434a73acced19d63a9c0b880e91e763f648be4f978ef61bc47cb4f5f9d7e3d7a886ce331cd6136c83250319c7640c2681c6d924f3402c7c951179cc2445a818c5232061422e6da908a983f001c1298ebf0c2e369460f9292a2a31dec8a8513d986e2ad46fc52819002414a94dcec72535373e6af83f31b4a52244258feb1ede38ac0078385256e45346e7928123a538ae0d880ad23a534b648d8d2ca5eb317c6258fa5178a3eac61b85db0e22353c64d8ecb1f8a41647c3903f09da4bd47158f7f198644f476e8c95226a4fc493c895b201a055c68184291ede48542958ecd221a3bbc8484d03a8ea340c75791e71f094bd62768bc528b6173c2149335287229d499d54699c6e463c6558c9b1c7e42947e28f8309a24d648ce9135240a110c4a894692355518e85190c7261939b6736905928c550e62ed94389fa723147e9516ba60a4dcc6548c3b039244fc6fc877120d94cf699e8029220d4ab617692aca07308d44e18d8ca5df4a448eb90c71ad22cc49864e1395f207c44b48c82a91b523470950bda17a176c7598c61178a3fac4d78f6f10963a1c75694591cfe428c88d8ed11a6230dc680945325de3b9c81c4dd99a9a37629e8cd4d27a14d669ac8ddea29749ec8a54f839eda377a899cf832265468e8d18dde9cf739ec6ef52d1a4f64b42a3cd47922d53f2e7e58dde98db49ec63653619f064d8281dd0bd2075505693d94149f7345ac7dc812d13824bd27dccfb9093e39d45e98fb09e8f42f47a352c19f064b02a13d4271bbd33c685e8cf0a2ef3e0c8bb5391a4f64e4262dcf8318b5430e861916a99af49ec66b53a5a4f64e9284fd27b213d4ea69d48ddea4db49b46ef540fa6d2503a9e0cf83226531066208ddea8d751ac6ef5103a4f64ca2720ce4122054f669b493d8a8ff377c31a8e5d05361f0ca3f8e43220535ae6b593c0a5133e0c9444ea99a9a3aa46185205a17a4812965d2cb1bbd517e93d945ea6cb42f47d79364a06f3ebc81b4ff7a4f63fda98bd3171bbd457e7c1915e99bb3e0c66e4fd19a9a3f42981d3031c254ef69de8dde9bfb49ec6fe5045a17a41129b5d0bd26d53cae85e8f2aa75f42f49d7535ba17a4d6a9f8d16b217a4fc28f7d1ef1bbd34a66948dde9c2f385c6ef4df19be2377a993d0bd264d4f1685e93c4a8ef51dc6ef4d6fa4f635ba9edd3db1bbd321e85e8c8698473e0c611502d9f0640b2828d27b20a14e6e720939aa0b742f482d5441a882377a6b2cd651bbd45a68b48dde986b30d46ef5421a842377a6b3cd671bbd311e6238ddea7f73bac9fd4f379f5e3cda9d3cd4d274d4f2e6b593caa61f49ec98753dda7ba377aa11d0bd28454fce85e93f2a80b49eca024d2da17a4bba9e9d3d31bbd4fa69f48ddea83350646ef53cfa79e377aa1dd43b1c2533be6a68cee9ad349ec6b44f699ed2377a9b1cf8326c54afe7c1902ca31f463c6ef5341a682377a8ced19d1bbd42ee85d916a9d473ee48b55355a6aa377a7aad27b1ea941fe93d907ea5074a0c709500da01a45aa852cfa31c254dc66a69370a0cb353483251bba376377a8d5d1ab1bbd4d5e70993571bbd41766a6905ca0eb42f483a4c6ba17a31aa9f5d3eb214940c69b49030a5bf3e0c96f4f3da4f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c9fc51e590963dbc79991e523cd4a4e75f8d751ede4a4c625508fa52245945e2908f189e37eca13906d024a33ba625c84b1fd621248e894611d7e4a5c9289063011a43e28ead2911e26475c8ea8c4b1c4a3d22627cc4f18aa41b286fd0e10a9e437a752c7fd1d763a943f88e911e2d3ea60f692de9eab270c7aa4fe7846a32dc7f350639aaa212c7b78f3320c6479e1c291e6a7ff1bc47558d5103864adc6028e1110724ffc8e38d1b1d7a43e487d8fa9125a023492385ab2046406a923c6f11d5635440e192b7180a491c80a88390d3e362a6c9d2af1b264aca8becceb22f93a267448f2d1072360c668939322fb33b48be4d858bf2354474f934c99a33614668534d980a409400792551e5a07dc3fe8df328da45f2657d0e52521384e7318b3120fd3c6e7d586d920163e4c948528fa2ca4a3c80586d919c6127c7d28faaa51f3e4c94852719aa23a9c56b9474a1cb43947c94f059f2a428a6bfcd071a0a35fa680d2f722e645f46808e7f22353f6e5d292431fb6501a8b0d45324b14d166b1934522c137d67c38e16a1cb43948054e179c2e3c146fa5031802240c26facdf524e22f1471f928f1e3647547198e13243e30f46578e13269a05c470b4cafa14632bc6948c9b1be2467499a8df9226a330c4ad8cdf254a1f04110913b1f064d62709d28f1e36384c62f8f7324e22f14947936b23a9384e70990a29e532ecc9ef8fc29c2703a470b4df5a51e3c6c6fa90a324e22f1470b8f0523aa4dc47098f3e9beb385c0b88df4a07f17ac26e91d2a6e332a43fd913c9c2f385c7d28ce3093d32ce8e6880122993cde65c870f1e6d41be6d28d5b1eba3dbc799838520de3fcc7618cb298ff406c8314cf78e4614f4a08852d229d385e9478f1b24e2385c67b8d4f18fe4a0c9b890a50bb640fc8ea8df1214624ec7948eed005e3fbc7f5928f1e36428c9958fe1093e3b44969927d284e3dcc90f8d0d1a6634bc6ed8ee70956403419e91fb1d4604b48754eed99ee3e12875c5a721d547ee7638b2123f53ca62ed87111a9e3ca46bb8f84a07f4a3c78d903f24fa3bb485183871c0e487a9b8d28f1e3649c45e28c4723aa4dc487f838721454dc69388bc51b0e487a63fce171a9e4cac67b8fe1093e3eac9388bc5251e31fc93e937123aa38cc9c6928f1c2e33dc63f937123aa49c474992f51a36320a9c6d0a516724e3482c8f7f056a3f2c938893b1a1e0ad45e28c47167238cc3888d4f093e3a1c7598c5f1ee6049483290911caa3b344f98fff2186212c2148d3328a6485476f8b6309fe50ec8e890db1dba37327e5d21f187a02947e5918f233a4c5c8778edd1de23a8c72a8e6b1f0a3b1c7ff8dad1e86212c7f5948f071e43448579008a6e349f49388bc5251e3c6c9b890a3266a3dcc61b9074a1ff49c487f8dde98ff4a3c63f934d217a49c45e29203214a31fc9a68fab1d9e311ca3290590b463dfa85eca7523a931fe9388d1b16e2147464152039c2e49c474992031a362dc46415203a51e4d3497a8a7523a94bd690f928f1e3649c470b8e9321464cac67b8fe1093e2f1496592f499ef4a3c67b920319ee3eac7678c7f1d9e42f470b928f1e3649c474991bf1906428c68d921f19c6127c97a4c7fa14a46fc82c8c7f1efd480e8ea8b7114ea4d327bfd271178a311c7198ecf1c7e4a3c78d90a319063dfc61b936b195e3e0c9028d1b1ee646749ac8cc324060882749c93b1d2542f667b8e1725a64a0c9388bc5251e326c6f891d5207e42946c38f2b1ee540fe4b78a7524e2516c6a7928f1e3640fc85e934c9be349c45e2936b1be23dca67bce17251e3c6c9388f3f19ee4a0c6a787112176176c77690a31c0e487c9eb8eb31a1a3b9ca398f88a7af33dc938928f1e363cfc9418eed214624ec70b90bb0bb62f1461f87111a9e3eac7b9921f1d660e1c68691d5237e51cc7c4812520b212ac29e8d33288e32e49eb8edd00224f447bc9369285a3bdc42584291ede471479391111dde24cc90a8ecd2121444629591111dbe25549e58f9a9c0f4a3c6259427207e09c48ea53d799723cdc9eb87a91b193bb69388bc5187e3bb456a8e06a17749c45e29283187e4a3c78d90a5291a13cc8ea90bb24e2353c1389458a177428c99a8e079a5a3dca8f3cff3229933de79f928f1e3649c45e28cf71a36487c8f38271266a428a8f3cd1b243e49c42768e171f564a3c78d8bc523aa46fc82c91e71d264cd485151e79a36487c0529271178a38dc27687111a9e4a3c78d90a516724cd487790912146395472e8e6b1d9a0ad46878f3b1ef2479c2148f331a7a0054a4b87f71bb533de70b92710e22353c79f8fab178a4a3c81f934d1d66344467b903f1a9e4a3c78d927128b2428c48d8e0699ef47548df8c83024a416415a893b19ee429459c93d121223de4766942d08523ccc90a80151dbe3ce46ed8ce3288e1fdc24f93cb20193e6e7cd90ba9d271c446878dd51d2633de15a87111a9e51cc67b4e07a4e22f1461b9422a3eb3b4401893c523ea4032a39ce871812514c7944fa1993a4fd28dfd28f23aa46fc863903ea6e3353c1389458a71b4a3c8ea8e6324e22f147199065271a4dc299ed33d23cd433e65c90d29c2f385c9388bc5219e346c90f928f1e363e84a3990cf1c0e429470b8fab24e22f1468d921f18c24a3c7eb827123aa519482c90071e7e02948f74fa1a146) (ReplayFast.packedGroup 6 0x52249cf948d10963dbc6fd93451d52409a876cff91f0939767d28df518324c7c8ea8d511d56389c9418e87251e3eac36c941f1ac61f5499092af000e212c7f5800f1f164adc17e81f11da23b64a449345204e509c8058f631c023e4c72e8f490c6a3a148768e431c664e6c6fd4e859b163bbc0968d00a68b35dc75f918b1b56323a8eacfa518324c7c6a88eab1c4e4a0c743928f1f561b64a0f93bb1f2a358c85191d51aa23aac7138e87283e358c9908007268a3a1c00788391fd639f4a298cf5248649648338ebf0d523a148ca53459f164adc229947510963fac716814b268a3a6c87c87ab0b5643da8ead0a51fb63d1c6fd5161801e458441c54899f4a3eac36c948923a93cd66878e871d5635443ea92af1e6a344c9a2518d9d0e114c305918d273d342e743800f10723d7c7f5945319ea4962680d0f91d823a8a7edcd8b1f06311c6c38ea31bce3812975cfa51b16306498f8d511d56389c7ec90a5251e3eac36c941f1f2a428c7438edb1ac648e464d8de71d463e0c6fd868b25d6326c7438eab1aa2358c7f5939f19ea114c95b88391ebe3d7492c83dd28a6310c70e52eb801e3e2c95b8ed108a6182c89a939f188646364258f3328a647346d7918c9ebf36b47af4de79d823a046f391950c7d3f666a88eab283e3b6c7ec923925d63e947d586d91f2a428c61d8d51146a3fac67a8ed11e2e3d740e48ca91bf14bae0a5800f1f1643dc975920123113c5e6128f169fb328d47438eab1ac6490c3d58ba510963fac7ec8fdb135e340457c93931a16234c64a8d9d1b5e39c46d78dad1b3a2e9410e8d7f1a3e160c8e891d303be365c6cd924308523e446f985f921e539c6425924303be28d42b7835326763f047888dd71ce24f4c5ea8def1de246ea91ccfa51f561b646f89489a0163e4a995d32b189e5222662d0331b6e33147864c41a63e30646209239232d313e627917d1e5a3e946fa8fab0db250a46514f739d82379a627cc4f28524d647d28e170386354475592b7180a38448128839001e2f147eb8ed51dee4804833913b214a45fc2808f72a0cf43e48338ebd1d7e474c33e9258a277362c35493569967003c41c8f6b1cfa32ca627cfa51bea3eac36c9429189e44ec7559358a2773e9470b81c31aa23b547d586d9256e003c41c8c05204a44ec7d28e1725063b549009359184a49645e69234a277429428093591ee63852627d17d1e5a328e7398c5aa8534d649e18e2e9ee70f8423c8f73225948d670a8479128644b27aecf6b24b23e146cf8d9d229a511aa44d32b1dee3544a448e171f4a35449958ef71f561b6427681c320163edc75387111eba10a47f58f91203e48d46eb8e2ea9133e947d586d9260247fc7f59488a5834ef472492c0a5db250c041912ca6574cac976909527fa50a471752eda6564bb46c18f0127fa328c62793dea12b385c7d28ed51f561b640b8917d1e5a39cc84a4d839c2e3e949768ed519da33ac7d586d91b0642549ac8e73001e20e4602841b2396409489d8e0b214a32e445893dc9c173e9470b81c31f561b64900909507c211e48968943029241dc7058811239e4ffa976d2ed18563bb2976cfa51f561b64976900b1f254bb664b8bc51b064bb49b98c3725be3b4445d913498574f0c71752eda2763e9470b81c325063b545e28fab0db242541f08e731d3e11e441c8c05202a4094a22912d1d224d646718fa51b1648044a1814906ca41dc8c590c31b5a30949768c2b214a1dac79f83e71d46180c20f90dc9b0739548bb513b8386354476a92b71f4a385c602902503863eac36c909507c211e489693591ee7480480a841b001e250c0a490772042462c7be861727fd4d666eb8e2ea6573e9470b8fab0db24cac70b8fa51f561b649ac8e7520163eda9accfd726b23dcc77653599f4a3b6c7d586d926b244ec7538d5103864adc6c18dd71c5d44ee9808feb28b637c48058f92a6574cac73a900b1f6d4cae7d29283265644ec7b98eeca7bf38bc9ef8f3e9fc3003c98093439d4e355c9a1532b9f4a385c7d586d920163eda89dcfa50e223a9c6a88bc51f561b6489d93011f2a3fac8519475193642947688c869ddb375c7174f73a78638ba9accfa51c2e3eac36c900b1f6d44ee7d287111d4e35445e28fab0db2070c34f92b7001e3fac80594751f2642949488c47254b31047024dcf9d4e373a661d30123fe3faca2d4df19f4a362c7d586d91f2a48b49a54d838e2235446768ceb001e20e47f59255239630c427681c3203d30667d28c18a63f4c7c7d2cfa51b17338c24f524790121c6c6c64f179d7e403e41c8eab1ce63e2c8074c55a18e31346b44f9f8ac63e7a677d0391eaa4af46c68fe783aa3f9a7cfc4d1270544f632f9382a3cf2a4c249865b248951fe64d8cf117d251fc9c15371956a1fec9b88faf1bf5314e948916518a63bac8ea8c9b18762b54696913d23cd507e9d58839283d41b6629929122ca41b2647d4912726323c8e550af9d8642ba8a3c62f14b24862836ceeb039230ec6fc8c6b20d93be677c8f9f228d4c8680a8f6f2641383e92191b123a9313659893829bbb1a2c6ee53058a7a383263fd1c718fd479e8f39304a77f36ac9df506d8ee24e0a7a2cf451be9306660c8fab0db13066629900b1f25314e6298c19189a41b298fd31f1c1d313e65c870f21a5312e447891b2705479ea13906ca7f3)) (q (ReplayFast.packedGroup 6 0x36b498392971d463b747d58e3b187a463a785c7111d5e353c64c84ed146a51d442584291ede3c2c7c883851f0a4f24a239323230a3326677901f1cb24c761eb8f62a647353c3888eaf28ea3dbc2958a3510963c2c21485db09da0dcca1c940708f216ac7b18ff7204d4d36a0486d9269a402c991931d199233347848f9718a2439471293431f6e313c84a8d82a687355c7f093431fd630c441c4d859ce6361400788391ed64be29a6d34d26b147663ac91d8a69b4d349e18e2ea69b4d34995939f27aa3bdc76a8f5f269a4cac9cf93d51dee4a3ca0486d905fa52247338f17184634ac6fd86a928f13d7e85285011ebe0bf4a0486d920163e4c8529489211e07c479f4f5f9aa23aac6b192831c2e3d7c73950fd988e308c6fd4f5f801e3d7c7b58f852556511a78bce6728121b649418c231e2e34ac6fd8eef0b5638cc80590ef20ca409c7c993af814a4e0a9a6d32b273e4f54a0486d91d563544a0f8f95214632849a68ee1273e502436c932b1d563544a0f8f9521464f5477b8d63275e43f4a4487ab1fae316c739800f1072301473e8e1121f2419c74c9452a75f4e7ca0486d926563aac6a8941f27aa3bdc76d928329364afc78b87ab1f0a4ebc62d534da14a14049a68c3b05c23b446fc534da8121b647558d51283e4f5477b8d6325064afc62d8f651ce6003c41c8f5f1ed63d747c2934d25f2511a695d2bf1a563b4c92a50fd9942502436c900b1f2641b487e920710194ebe92a87fd1ff14f569d793d4a583325c9608fa91bf53c5e6ba8f16a75f4b7c17e9488a5bf399c8bb53d5a51e502436c8eab1aa2507c7ca90a319424f5472492df275e502436c8eab1aa2507c7ca90a319424f5473394891cb64b7c7698d630f563d9492a92b71d121c8c7fc8f84a75f42949d78c3b186a0b8461653af99424f5472d92df1aa23aac6b194090db24a0c0f6824d117637ec7b28c37256e4ebc6b28e1d001e3d7c8068c951dce0f747b58f852716511a616cdfb185a387292acd511d563d947b192b7001e20e46029255204a3844a3690672392341c80f508f988e2ce48474caf9f4a32ba78dcfa51e3543967d290e526bd306660c8eeaa8d33e94a348df49f5b37d47d28fac9c2f385c7d2917e9f573e946ef8fab0db2402c7c98d1b243e4d7c7c390a319e63db47d1548d9f4a523285fcdf5201242fc11a8d369c2b385470b52db9f4a4b6a62dcc5b1be9338e67190c299cf37d47d28ce6a45b362c9164f079f4a3c1a7e2cfa51f8a37d2a4dcd8b2935517ea2f8e16a5cb4b946fa53f19b164fc2a0ed41d1c2d3d6660c8f58a5fb306497e4ea39b163a8a941cfa52505466e60c931f23353d3e60c8f4ea8133e947d54fb79f6e385a991cfa5264540366c5900ca14b3e948524dfba63e30646fd4f639ec637d2978cc1925e14d5e6c59356a3334c7c60c91989ecb3d946fa4e5d9b0e3cac9c14fd99f4a385c7d586d920163eda9cfd359273e4cac7ec93c31c5d3f667d28eab1aa23eac36c941f1fb247fa6a6cd8b09322184786900d1b8a451a853cfa518324c7c8528d51256e0bf476890a7291252346a651d59f8633148104fd99f4a3eac36c8ef71fb2475472e90a528123cd47558d511ac6343c9758d0b1f0a4adca238da928f93cd6941900b1f260bf4a448b391e6947567ec8ef723aa4bac7c294471a4a3fe2a04cfa528124bac7c55409a50650246c58d511d56389c743941f1ac635d46bb8ebf24b2323c8ca8dab28c238f48e994471f86454493e8f111dde21749ec8ea2a81307c48134f8b83e2409a975ce871d563544a0f8d631d7e36b464792589fb33e9477b8fab0db23f649758e5d24f23e9490090a51f1650247d28e871d563544a0f8d631d7a49646478dab1b5e47449418cf505fa3faca4488491d0a3cd2a04ce2f2066502478852eb9f4a306498f8d8b1fb23bdc6a88eab1c4e3a1c9478fab0db2507c7ca8d63214647549758c3b26e252246f38ea3201651ac7c9913f1cf53cd6a46908ea4b3212c67a900e9f173e947558d511ac63e2c78f800f1072301492c8feb1c223d7c8499067250652247778c47211d39767558d511ac6397479a8d0f1a163e2a7eccfd903e23cfa7eccfa51dee35447558e271d0e3eac36c941f27763e546b190a323aa4bac7ec90a51fb63cfc8058f9315f245aa9cfd39f26b24f0c717539fa6564d647d28d511f561b64755941f273e47fa658cd512756070c65888391f4e49f26dbd33b24fa35ec9424cb1a63e30649488e250d3e05c48eb93711dd5425e7d287d52506425c2b58cb09b6736cc6db940a9a9b37ec86cc4191a9a4362853cfa51bea3eac36c8f64a73f4e7c853918d15ce2f647fc8f84a31b343c6a88eab1ac6342c7c5918d256d429e8538ae717b23fe47c250a79f4a306498f8d8b1fb242949478fab0db23544755941f1f2a428c74393bb1ac6389c97582e11fb637ec8538fa51b1642941708c3b1d0e3fac7b5925319ea4abc73c8de71d462c2c7de8c2f15463874806920119524f9c81050a790923b448538c2f21c23ef47778b0b1a014e7e9cf8ae717b243b29cfcfa518324c7c9418e87251e3544755941f1ac6475472e90a5273e3e9460c931f214a4a0c0078839180a3fac7088cf521265224a468dfb268a338c6bb8ebf20ce43ec777892d21be172c86153459ff23e129cfcf8b256e0bf40f88ed108a6) (q (ReplayFast.packedGroup 6 0x8d48a04c7fa8124d347a2905918fe3bdc51a8ae7047242947e08fc31162427465390ce98ff31fc7c994090db2402a63fcd591d9650249a68f4520b231fc82b94892126212c9d594310e6636da63fcc7f28121b646da8f631df63abc17193b3109610a47f593ab10923cf464c8ecf218e3b2482893831db24f3c9048ea31d223cfc42e90f89e7b52247b98ea3279e4e0c51d8f3d280a1ccc81c927c98ff3f0c7b4d4090db24d347a290591b6a3d8c9d98f6f070a3da46cf8d9d22993da6a0486d9269a3d1482c8db51ec63f5c7b493b31fd6212421490351ede212c60f90e91ee6474463f8ea523a53da6a44907fa49a326473190c71ad241fc9c18f69284e42ac8f686f6a20f40cc64c94090db236d46b38f631e1a0b8c883906b046a35a4a444fe7a13a32646b38fe51fce3c2282bd0c718993c16a04934d28e23d1482c8fd90db247e47828dd7201636cc7c9905726f23f0c7cf8cd2a0af502436c8f052016375c9a694711fb24f3494794090db2402c7c990571bae4d347a2905923f232949418d4f1f5a4ecc4258f6f27560e1494c8cd31f8636a48a6948306223d448824cd3994a359c98d8cd3046a4024a028c392705402680490bf196e4b147f281511ac9359e0a089c31fc93c16a388f051fb131ae65282e118d60b846528d6698d731ac9c151f9a51e502436c90a31f2a47e488a4d6789a237e2782d28f28124d347a290590db23c146b38a35214a4c148058f929acf4a3ca048f4520b21b646b38cc520163e4c60c8fad260a40ec8528ee703922b540a3900d20224084a238607128649f42d58ded228e08126b3d4090db2402c9e64f05a51e50249a686d91c5e33148058f931f5a4c8c5738bd920ed3dd694794090db230fc61d8f751e094f3694794091e8a41647c98c191f5a4c1485293b310963dbc9d5838525324f1480693cd187632e40e48d66a79b3f0c3a1807f229d40ee61d8c9920764e0c9e684d11bba37ea982cc1905c23d1c61d903b1bf646de9e693829e330f747d753239a9e4a0c7578e872766212c2148feb206a212499191d112863a9478c5323a7563afc6d68ebb191e3ad48e94fada8123d1482c86d918323d8c7d6914b2705380e7b9817b1d02380c003509d9386427278ccf1923a551c6a389323269a46dc9828ceb19da4c8c8db93491096472c13893231aa64d348db8ceb19da4d2442591cb0b4634ec9418c611fd621249498bc528124d3436c900b1f8a3e4c9d48eaf1dee2f1475f90f91bee3bbc75190311c5e3c4488393bea753409c71793a92632440c9965305978a34eca46928319d633b49a4884b23963184a0486d920163f147c99305275209c49965305a60a339c2d19026a8e3375c7174ce79aea3fe269dd3491e6600546758ced1096472c21482b50e2234ea991d323269a4a4c6739471250633ac6768ef726a2212c8e58f0f178a502436c923d23714c8e6eb8e2ea52332bc9a68fc525223e5c851547199d633b477b93511096472c7f5884908523e447b78bc528121b647eb947109da0e143888d4f184a4f247c294471f8a4c8c8c29039203e4e4498e5471a14a51c47b98ea31c76107c7d58c3d231d51c67e28c9928121b648058caf252e3e4c6668f8521464a348eb935f187a51c47098d8ca5274a4c787935928121b648ff8cc328121b64958934d1fae173c2768bc528121b648058fc5195e3edc64c8d4f0e222ac4a2d93811e16212c2148feb1ede42947c889af28d2428c8728fd1178a38dc61e945b1ede0e147f588490852482c4258d4f1d6235d475f8dad17b243e4a4793071dde01941c98edd1d464b848ab93e7262e35dc64c9285288e3c4467790af1de2406298bd31724f93f467c28fd1047235c466494469fa30e1464c84ed1fa232140679447201a40e44a0886119113f468c28d9f1b3a331480f914d1f860f5c6778e591ec54ac691e9282a3ff2f149a694090db247fc5e2934d25623f5c5e294090db2402c7e28caf1f6e3c2c8528ccd2146475c8728fd1166236d2958d1b925054a4e9ac934d236e4a4c9a48ceb19da212c13891caa5274d24799801508523e446758ced1096472c15a87111d5e354c5e28e3f1a764a0c61f8fc525262f1461f8ceb19da4d2442591cb18c23dbc1c28feb109210a47c887111d5e354c71f94090db228d47179033256233dc93c9082a52752347179033198a4ac46578d711c0a4ea498294470b464a4c8134df79d5e28d46fb53058b4649f267bcd5319ee51849825083a88e3e1475f90f90b5649f49d48ec926594ac664c8cb926ba4ac48418c7d201a41a47864d3b9aa624eca0486d91a76343c6ed8ed11a7234f43fb94971f8a36d47b151b7a8121b648058fb69b0f311c6c38e04a5233264a0486d920163e4c948928d23ae4d7c7098c3d28e24c6a673d4090db2402c7db509d846a3c2291ec5cf1d62402c7db8ab128b63fac4d78849285e48f45e28fab1da24f3a91ecea302f648f2a17ceb10f5628d4a1751d99b5a3afc75887ab1022476298bc2b9262d51a68528eb11d9e30dc7c194691d4642740bd911aa3ff4c047ca91ff2776339c7f590a31a9e3abc38894751f2e33328dccc3f1c7e50249a68e6d1f8a32bc64c8f972146439494691d728e2398c7098b31237246dc6da93cf25fa449c7294f97987e4f347028e630dd24f6a666d2cb186e51a470252979d7e) (ReplayFast.packedGroup 6 0x51c49a693551e8a41647308ed51cda30fc8f794891d6246dc70b8c9f18f630fc7308ee1258245b49ae8f5502a246d411a92bca58339848bb4e17a14a385c96093bd188238bc77b8e3d1c7635bc1a18ea31e7e05ec7608f73000e18fc7ce912f009e3a5450d916919763c4288bd1171bf546de8fc9047236d47be62690c723dd4bc6947947128124d347a2905925e24d649aa947128124d347a290590db2402c7c991d929124a0c64f8e6118f63b547368cb71d62429470b910925123b5c77b93630196431479f8393240e309c8d952f1a22e37ea8d9d0c51e7e38bc65a91b325e2490472b8cd721f23c44950863ea40f327c73093630196481c95e4cb7a6aa4a3ca389409269a3d1482c8e6d196e3b84a0486d920163e4c94f8c3d27063b446b7529fa53e502436c900b1f264764a44916d193e31ec9418e611eaa40e498d529f9cc245da65bd1171bf54c6e8da92bd196e4c6a8eccc9f1cc2457c62680cb25754d569ac935523b2222c94f94712702327c5e28ed51d62442470b8ef726821f3c7018ea2a3b32f146579471253e476494790fd25494766a389381253e4764730916d22ed47665e28c3f193e398463d935d1eaa46d411a8151257940e67309289207242948ec8f84a6ab502436c900b1f2651c45e29381208e4a7c6209355270251c49978e6122da45da823cc61208e4dca997ce611eaa08d48daccb51e1e46d29aad38126aa51c2620cf0f18814a7e94f893b1aa64a0ca389381193e4cbc445945f221209c477b9301215241c49dc907b1e7d4cbea0486d920163e4c5e28caf28e24e04730934d1cda4cbca389381193e39848af90c701964aec5988f0f24de466a997ce05265e30f49fb909b240d4fde64f8e61257a032c9b1545fa8121b64768945ea53f51c45e2938128121b648058f93269a39b494f93f718ae4d7c5e28e37187a426c768930ea53f51c49c08c9f1cc24af40659362a40f481c8b48cd9253d4c3e64f8e6118f64c3c95d919d02a2336c8d592a72369426e7308f55046a426a9fbce61214630dc9fb916919b220c4903929ea7034d347e25471a69a51c49c093911c8e50247a290591e023152723d391251e50249a693811e8a4164a388f011cda47e47ba94090db2402c7c98ca51f3e4b147238fe5280a40ec9c19419003e4c6a62ad4090db2402c7c98c55291232647688733258a3f94a028e4902824e0c73793e9198d4c6e0a891aaa72350249a693811e8a41647ec94711e021b6464c9391263650247a290591d5e341c7808c9928121b648058f931f3e50147f2938315ba30e489a4d079a0e47e298dd00b1f263d8c7508d0723f23e7ca0292c51fca4e0c0a881411872506498d8cdf1ac9341e9418d0f1e024e4464c8d4f1d0e502436c900b1ec63e4c1718c55291241ac4258429206a3e447688fe51db251b48e48d071be6407c6e391d31d6a370488c5381a8e24e047f3929112761c4415a934d1f2e3f146d98dd719da33ac78094090db23f5c9c88f631d4250b442584291e4e472c81a921307ae11e49f59349225a511490a8fc328163df46cc92e31d223a3c9bc8dc323a225545af8adf223a49429c0cced19d651c4780934d28121b649419381269e0ad449d8d3b1f8a4e447b1942d10963fac79991cb071e00542d190d0a69f4d3c7765381a8121b648058fb6a5231c449a68f971f8a2f146768ceb1e02502436c939125223d8c7568ab128b61f3c42584291fd6472c81a9213135e13b41eb9381229244b46e28d9927094d266e28dcb22593e5e7e28f97056a35647578ced19d61c4449d9349109610a47f591cb135e3e4481a94090db2402c7c98f0127223d8c1eb847925de407c89693eb25da37147e194472066401493e8f0d028249ec64c8c61265232f49614f979f2e3f129f5d037201a2f1461f8e3f26ba32e464c8c61115648540ab90a511624fac86a849914a632d490392bd236a4664725873923793e5e6758ced1d5e32bc782884b23963fac4d78429206a1c4478094090db23e5c55885cf25de4e447b14f97978a3c047cb52ef87ae44b454a91489f2f502436c900b1f2632bc7cb92eea5db225c49491d29e0b1c446a78bc528b651d46c390a49fcf502436c900b1f6d434679c90d0a69f2f147809409269a1b647e2934f1dee02dc51a8ae71fce33148058caf1ae23e4c425945b1e093f9e7e18fc11da23f9a9a7cf01269a50247e293911a9e4a0c6768ceb0db24d3c42591cb09da353c9a784291f2240d47b7884b1d5e1c445e28f6307ae11e480f92ed23a2309494b4f05999a4bbe97790a2a8e351c47ec8f0526464d64a04934d1e8a416463f8cc520fe3bdc51a8ae7047242948109033194e32e445890d319c2427283fd4090db231fc8058f931ab23b2c9a68f4520b241fca0486d9198a40cc7579093109610a47f590351092441c7f5884910964eaca0486d920163e4c75f90f91ace415ca1894890726339c93e4d67993236d46b38f631d763c32883d1d11da232646da8d671ec63a947865093a8121b648058f932126441c82b9488a0ff41fca4490931fd621243998f731d463b44a0486d920163e4c9a68f4520b23da49e79447270649f498c9404a6473c14a04934d28e23d1482c8fd91c5e33146eb932315ce08e46b8884b1da2441c8105323a8121b649918f631da236d2626ca21189941fe82b907ea13b)))) (q (q (ReplayFast.packedGroup 6 0x39746fd513da69a434c404871b236941b67538d57269a3bfc836913d0faa4adc3ea8d571d4e507c6b18e871aee00bc957884b03e236ac8168f7123a54ade7c294470cda14f49578feb1ede003c1c292b7124a453a89ed06d23f244f40178c9b251e502436c900b1f263f5ca1b92a91ec6471c9b5947f1bf544f67c294470cda358c6ab8e871fae4aa478f8e2d28a64742a3fd47f19e244f2836d4090db2402c7c9906d1f0a327465c8ea71aae4d3477f8fd726423fe49388feb001e4adc768856b1bf207c481393f5145e1c3c80690d509563be26fccc9d23f23dd40e48df8a0db00bc6bb8c9d1aae3a9ca0f8d631d0e3f5c95491c720da1f549578feb001e4e648e98dab9b563b0c64751c7a86e4bcc8e3802f1aee358c7538d572912383c6dc8feb001e4e6457c91d3203636ac7618fbe9b7f47446045421a69a3b44a105393a726323c8e48dbf25ee29fc9744c61a3f24934941948918c237c27d7cff91f0935d68ae928f28121b648058f9325063d1482c8d631aae35d46bb8dad1f5e457494794090db2402c7c9924d25063d1482c8f3123f2408494794091e8a41647989283005e36b46bb8f010db2402c7c9924d1ac63a9c6ab8e87269a32c46ba8ff8996332c491c9243174a212c2148feb1ede40fc8119393191e4fe481a89af24fa462c8e48e911d4637146e58d1525ee44dc5db8ce31ec5408664d90211d9e4dac6f88c611bf540860178d771aea502436c900b1f26355c707884b1c5640827d7d0a51f5e3c049a68b65234647e417e94891cd6136c8948e511da241727d7d2cd1e5249f47d792cd1e5249f49a693af1aee35d49418d631d4e355ca0486d926d6522434f8f95286a3e0c7518e811d8e35dc6ba8e871a2e3a7498383f3204150d6a1a8deb1a12341470d918920414ebe8fc82fd291244349d7901e9f5f37ec7d791f91a1e40841f98e2b23121efc34e92811c353ebe4dc8c4b1f5d468e8d1934c98c331846789382a6d74d349b58d291a6a4e0a966cd751ff13cc69418759005e36b46bb8ea71aae16ec68787d5255e212c79891c7207e408c9fc92cd10a14576a048f4520b245748528f8f1f0a4e54a238f1f1ff23e1278fcea71aae0bb478f92ad29264aa2956cad725594e568528f8f1f0a4a0c6b18ea71aae3a1c9a68eff1df64e5486c884b1fd63dbc00781bb27324adc710860b1af6474c6d791cd1a1e3b148fc50d99f1e3e149a68b65193a4a3ca0486d91aae3a9ca0f8f9525063bfc86c934d1f1e3e14a0486d91aae3a9ca0f8f9526ca2d941ee9246a6cb4d9485150d99bf63b148518d0f21b2458464a8fb103e2409a86cd4090db239cc17e81f11da23d8ca4490d9204d4586a0486d920163e4c6b18ea71aae3a1c9a68839083645846478ad71d2241ac97294891cbe2fa426d84192256390c7188e4127053b165b283dd248d4d969a682fd1da2522480fce33203d491e9239364a72b355c753941f2506358c743928f25523fe46bd93951e3e3fac8e9800f1b5e4adc647860b1d8a47347518c431a1e47e47c183dd20b637ea7c7d34d28121b646ba8d771c4e3d8c7c7934d1cbe35d494794090db2355c753941f1f2a3fe47688f191da24d3490290a305fa522471990ee9e3337ec78c90a305fa07c4a4490d924f93e3e7c783f320413e3e9418dad1aee35d46ab8ea7283e358c7438eff2552323c9fc8ec31f1e410481052a99d4e355c42588392551389e6b18ea71aae39cc6688e26a2bb50247a290591aae3a9ca0f86d920163e4c926928322ba4a0c7538d57005e425c6bb928310963fac7b79023001e4e648c55097a55e490c3ea8df0a2bb3e14a1b8f6322ba3e14a048f4520b2355c753941f2506358c743934d1ff235ec0ef8ad724e23c7c4258feb1e66474c4d7800f1b5e4adc9c98c8f212e45ec74d8ec52472345457c8ea3174a446c8138bb7145e338a8aed4471b524f24336838528fa4572671cce31bc2435aa1bce7305c650dc0074d5b87e636946ad8bc50e2246c47e6884b1b6e4a6ca078ea2a1a732e464e88b116ca434a8c4c1b1015a4622782cea71e09445e7e291171e02502436c900b195e3b447c98fb71fc239d47f58ffb214a30f47a590a3178a326c7008e75269a4c9c7a4869f265a39aca3b5117a22e502436c900b1f8a32bc7c98fb724023e9c8528e75269a373c7d390a51da230f26e7cf4b2146468c6e78f85288e38249424dcf9aea373c81051a396ca468a61ecbc5187a38dc6558e3f269a467480f93731f06326c902933523554dce73a90a326e61a7c8eb501f9cd643ba7d3c7111d4e35449418ced19d6176c7fd884b08523fac7b791c31e62471c8e58f91001e070c2768fa7203e34e4a1c944f209a3b8c6d68759005e4fe481192cd231609ac6e38d40a22f3b4488b5477a6be51dc9965117978a4d34a0486d920163f146578f931f6e3f8473a87111fd64c4c7fd945b214a445c5e2920528423d6288bd1171936428c7ac928d1cd643ba88bcbc5269a445c7248e6b1eb2381461b8f83266a44d48ce92b512a2359288bcbc5269a445c5e28e3f195638dc61e918f233a107c8778f59266a46aa88bd35f1c0a51de8518e3328ed46ae89a92b512a246aa877c4db21dd4d369a691171e0251c47308c9f257a032c9b1534da69a3f1288bd359251e5024a38934d1e8a416488b92f1251e502436c900b1f26) (q (ReplayFast.packedGroup 6 0x1c54a43931301d21e9c73c51d198be4d347c9930d01d2428a6abceb3269a3fec4258e871aae4a0c688945323a21d646998dcc9a37346c9a64c5f98be4d3268ecd1d26993ace759934c9a3f347c9a6d34d23f245747a18e2ea2bb45748fc8c9f269a50540659330a3f350248fc8f4523f235849a54f459e8a41649478efb1bf6457461182fd29113bee9a6915d1df64b7c9804efb99ba429296fd15d25be45dc88b8efb1aba3b54a0486d928f238547398171001e20e46c28f5d28c24a6a96fd4090db24a0c8ae8d5d1daa4b7c77b9117255640541c25301a5be45749a680d1288d4b7e8ae92df05fa52226b0d15d269a33748528fc522ee445c29e8d6102e24c048388f6b1f12352c706534ba2ba4d348fc8fc5288e0344a0486d922ba402c7c992df02e20bf49a551f9a3f244cc64b8d54a3f347e48ae8ca1269a39a494793611bf630dc99888bb1da244d264bcfc528121b648ae934d192e357c6b18cdd214a33b46758ed51fae38bc7049331257e4fec70a8ed31eca3a7c739800f107230147b591cb204a11e4896944526ce3a34a308cb2a2ef480446289cb20ed3556899928322ba4d3466e90a5031236a46aa8ed528121b647e28e2f1c1245dc77b91e1070a405680a8e731c2945de8ae934d1cd245da899d34d22ba44cca23d4471a7d368e7438da31b3e414c1c28f6f22ce489a7a0c66d15ae3d047e9515da2ba4b44a0486d920163eda7a1c02903ae4502790c2b51e423d0c6df8f38a5a34b449e48d591d964d349d28e65216e04cc2b6802922823c247e18db719323a1ca0486d920163e4c8749489189a4aec6da8ed91ec63a8417193b3109610a479993ab206a3e44904946d1d223a2c8e48c8f1be6369c7f953b3a6f24eca85bcc99269a399476892c4a5a34f249688d59269a4e947eb90b71e0204cc2b680291ab645047848d8d1f8636dc7c2937920de36947f791e51d2e499285bd3c919324b449a68e6518da42da968d34d274a4a0c9688133005245047848fc31e423f02968cc99269a399476892c4a7934d349e491f925a24e9401491411c5d37f66fe93831f3e30e49ed53c9a69a326473293c920664d349d28029228238ba819cc6d216d4f265e293c9269a4e949418d4f206632649a68e6502663b449625033a0663c042b6802922823c247e18db71ef6516c65790a51db64d3466690a31e96475c598901e9ef7261c6d4884b1ede0e147bd948322a6363c8e8503399324d347328ed125894f269a693a51db64a3ca0486d927924d349d28c991cca40cc6ad8c6d216d4f268fc92d11e0204cc01491411f8619b49e4900b27994f263368edb2506353c9e483851ede42c49d994891f5a1ba48458f92a5a34d34a0486d925a2402c7c950b7a69a3c3c65a8e2f216e46626adcf01026600a48a08d8d1f86356c7c25033a69a4e949418711206604cc2b6802922823f0c6db8da90cda3c047e6503399324d347328ed125893c7e78f8fc29e533ca493e8db71c12511a8a0d14120654cee99d927d1e3e511a88bce091c5d4576a04915d1f8a445ca0486d9201632bc7c98fb71fc23c046ab8e871ac62f146768ceb1fae39d43888f05109610a471691cb28a61a7c81f8e2b1b0e3b4469c90a50bb6513c80693c5206e4dcc85194471c664d7c9f4927c9fc332bc7f08feb1e0945767a28fd920b2457483691d31f0a3d1c89e8f011d4e355c3ea92af0faa40dc7fc900d03be364c2558a5910963dbc8e0852b1fd238a47eb81931d6d4abea238e090cda14f49578f6f250a0e146cf8d9d20a544f6852913d288e38247174f47a3a63e1494794090db2402c7c9906d1ac63a9c6ab8e87269a3bfc8fc8f47197242947949447204e38243368c53174a490c942884b1fd63dbc6ce93ab25994576a048f4520b245746ba8f8521a635d47c2915d28121b648058f93249a4a0c7a290591ac6355c74392291aea3e148ae8f01250650247a290591ac63a9c6ab8e87193a31846878ff915ae49c46ea884b01860f94237900d239a409c4308c950f164352630cc9d1aea4574780928f28121b648058f931e8a41646b18ea71aae3a1c9a68eff23f23184a0486d920163e4c61b8faf1af649c4425903f204e1fec99a8d2d270531866fd8c610d3e2e947d78d7b03be2b5c938884b08523fac7b7903f135e409c3fd9393192a43546a690331c5d48a6a238e091b5219b40c492851b46367c82983851ede48a491392431a1e37c2869d0a521a63c048d191f928420bf4a4450d3a88e382471752cd935e4e4a8e9d4090db2402c7c9906d1d4e355c74391d310964b347438d571d4e41b48e9884b1e024d348698cb9214a469c8fc52cd9e524b3493e8cd5234e429484782fd2911335694794090db2402c7c991f919aa502436c900b1f2641b47ba91f9005e35dc6b18ea71aae3a1ca0d8ed11bf1506e79492cd24fa314c56a8d2d0d3e490c9c1884b16ea38ac6d5941a99ab3d1c85251a7805e469a8e9cd771ac64d349d5903f1b56474c66a8f3f27a646d265ccc9b1e024d3465c81c921aa12649ef93d3236941b683690a5227a397483690a5227a4a3ca0486d920163e4c8528f4723f2358c7538d571fae389c7b18e5f07e63344a2390a72895397e9a68e5f1c4e358c7538e87251e0bf4954948925e6311c26d8dfb08324e9c89592371d4539767c294471e3e3fe27a3cf471936) (ReplayFast.packedGroup 6 0x502436c900b1f263edca2d8c8721464c345b88fc514763dbc5e28c991cca49f47e28a3b1932427c1a186691e020fac8828d8d183e3e1293ecdb724fa375c6db8cc51fd621244258d7128223dcc9ab4dd79bae4cf4a0a4c87978a3b446434e7f98be4d34a318edb28121b648058f931f6e516c7f589af109239fc7e294090db2446c7b18ed11b6939fe851930d16e23f1464c8ead147639fc6db8fc51476068464c94090db23fdc84f83431ec63c0488287cf285d39fe9a68fc5034239fca0486d91ecd3d0e7a18dd6a2374d34a2d8feb135e3ab40d08e7f0f9e446c6c591f49db7317c941946328121b648058f931f6e3b6c759934d1f8a516c7b783851d0e34446a7884b28a610a43888b711562525c9a68fc51476516c7f589af0e222dc45588ead193239fca0486d91e823d9c7e15497a92e39946d48d9110024f9c7e28f011e8645346b88dd6a7cf3b44a0254979d664d347e28a3b1932502436c8db71f863fdc84f83431b223d8c78091050c160f943e793e7292d3b6e98690a31d664d347e28edb28b63fac4d78e87250634446a7884b28a63dbc5b88ab119322f14a0486d9277630dc89a8fc518be2f1461b94090db2402c7c99045261a14ac94193f1207a3bbc3d58a7f1d4638ec70c8cb5233144d67688db5226a3d8c56e87cf28d244126d8cdb11f8939967e28ed11b6250127b3cf671cca39646eb94411ec53d9e7e28ed125753f0e7e28db71f8624bc84f4f41a69a353c6888da91e8219b40c48f671b46212c2148f6f230a0e1481190792435518e5e294090db2518c8058f92a8c7317c7e294090db24eeca3191d7265a411485154639f8a317c96594629db73b6c7e2d34d1f8a4e5c0078f071a5e3b54739911728524f0276acd2f1daa502436c8e149f8b3f145e28d2f29363aac852934d277a392494493411d46393461f94090db2337495f9169222e3d8c9ac8c95197638bc7398ec11e2220e404f8fbea9374d3468d8d2f25063c3ca4d4eab9d56445c5e28db31d56502436c8ed526ae3854739800f107230147b5944722ee48041b99367249d48068bb920120ee5184763936ca22f445ca234eaba78250a46d98bc51d561c8c7fc88111f093aae75594090db23b5489d93571c2a3b047e48e729b6736cc741934d1a360dcc5e68d11178a4d047518b2d0666511c8bb8da903123f4c296869d14e609bc90c8ee9248a479c797920f05b2450c1b78f609d073a0c9e0d3c126b13a0ea14934d1b661c8c7558bc526823a0c75154299dfe50a2741cb2d1d060ccc3548ec11e4936ce5e28db323aa4ec49a68ff9165a3a0c7c2917723f54ec69a08ea2a3f74ec48fd4db39b663fe49008dac9b674f046d94dad9f0a1d646d68eab184a3afc4088839201e4a5464586f12435526e07487a7293534be6978fd91e0e4d3475394911096353c92592711cf2364a925cd1d1a3e4d346a78ea72922212c9259223272e4c4c9739487256639e69a6949116d603a43d38e789e0f4d34783937a9a5f3f1462f8d2f178a355c7eb8d5128121b648054d519f2635449a68fd71ff6212c8e18da10852176c5e28c3f0e2203a48c194090db24eec78f8d7b03be4154a27900d1f424ff49ad933b0cf634b48518f290cf60cf49e980ab024a38cc8788fc315c24502794c7a723ad4cee794933aa6b7317c986935b21453c7e9a68ffb1fd6212c2ed8bc5187e03a48c18ea728121b649dd8ff91b663c7c9f68ff5236a347c68e8feb197d46d693e93d31e6e46d27fad1d528c23fd48068c9b0cf638cc696943c9937347c68e8cbf24f94fb69a68c5f178a3fe48c18db31e3e03a498690a3265a4fb493e920120a93546852948d1aa2326c795932d19da516a6a8d34d01d23a9c6a894090db24eec8518f5923ae33b47ff4d57a69a34bc0749183178a502436c87a71aae4294675922d269a34bc8c191d126b148b69fe922d28121b649dd910d23ae428c61b8ed1284548b6916900b1f2533ae9a68d2f1aae42943d380e923062f14a0486d91b6633aca0486d9277644348eb90a3186e3b44a114ceba45a402c7c94ced9fd633b4675869f0f4e45e2a27cd1b241e3cbc16c862f289e451c85988071ec138cea0486d91c6602ac0928dd9286e4cdc6ef54378c6a50dc7b14f1f8f4e4d329fecdd727fa3c7a916cc5f1a364a0c986932d1e1e48b28e8d34d1a5e355c85287a701d22f14a0486d92776402c7c991d118be346c9418f5b261a4cb4787922ca3a3428c8e8910d23ad36ce6d98dd71f81355e9a692832306502436c8d5720c2375c805934d1f263fec0ef8ed10bb60dcc7b7852b280e3bbc3d380e9178a502436c93bb1cd6317c5e28d29264e4cb2735d0a323a2475c7198e6b20c941866ab928328121b64830900b1f2541869a68c5f20c24d346bd90551b6e176c6a88f411f86077c1b98ffb1ede14aca038feb081a10a479787a70e22460c773878b280141862ed8d511e823f0c8c18d7b20aa36dc83081df06e63fec7b7852b280e3bbc2148f2f0f4e03a4a0486d927763b74851930d23ae04948788ef3067a40342ff82d90c5e450aa00d401201a0ccc16c862f228e513c8a1880722a93b7662f8bc5186e34a499687fb1a5934a65e28c371a524fc476e94009a5f502436c900b1f6d4b9e68e934d1d663a9c74382e325ce34bc6989181273a36746c49184a6274d34a48884b16d6))) (q (ReplayFast.packedGroup 4 0x3ede8058fb6a06b3f1481a9489218e340e62f8d02a06b0e1c9a64fd79fae4d347598c5f1f8a40d45e294090db2402c7c982b50e2224ec6a98d0d1932398c9a68fc519323314a0486d91476395479d884b1da234cc28e91051b6a3f946b88f631e0236c48318feb28c1398e9968e63291a51cc6ed8ed1270e14f46d892c49cab3f1472a8eaf1e8631b281acfd7269a3acc62f8fc5178a502436c900b1f260ad4388893b1aa6343481a8fc5269a3264a0486d9201628ec862851d269943166db8fc31fee0d0c862909f0cd23d8c882941d1e020fac78482391a663fac8f59062a06b4cb4a4694731bb64e1c29e8ec91b6d3fae7f58849085240d411c93091d4a486a76dcedb1fb2347c62f8fc528121b6468e8deb1e364b6c8058f131f26398c6fe4d1d9a3a347c9a68c5f1a9e524434e884b22e637ac7568cc525b6429492181df005e3602852d0a51cfe347c7e28deb25b630ec7a78c6a9cff4a0c73f8d031f8a32946a78563147650148828f011b6208e46d492609d5b347c68e8c5f1f8a4d34a0486d91d5a353ca48884b1bd63c6c80591651f2637fc9c18ca51f3e452c7b182e328ea42949f989b916e236da681d4091a064e0a7a7d4091a054b6e68e92db1e9e1b649dd91649cff2dc49a64edb98be4d347e28edb1cfe429464c8fd728c6) (q (ReplayFast.packedGroup 2 0x3b6c64f8fc49cc33b6c7308fc49db73b6c81a8edb28121b647db934d070e3b6a7dbcfb7269a3f1462f94090db224ec8058f931fae4a0c28e8eb3198a3c846d88ed11ad250149964eb3a69a3acc7e28c5f1fae4a0c28e94090db2402c7c98e871276354c6868db71fee3d8ca16884b28a63c847e18ec92659) (ReplayFast.packedGroup 1 0x6818ed11db5340e64f8d029db73b6c6b78fc4993f327c7308d1b269a3f1476d8bc528121b648058f931da251446b792bb1e92032c8af904e993f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000040080060000000000000450000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000040080060000000000000450000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,100,102,106,161,162,175,186,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b50,b51,b53,b80,b81,b87,b93,b121]) rfl
