import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440499)) (leaf 455456154355)) (.fork (.fork (leaf 138003407790235) (leaf 117110136348821)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 451026428647)) (leaf 114912455172233)) (.fork (leaf 4235779) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 132504104607917)) (leaf 54494462076)) (.fork (.fork (leaf 4227457) (leaf 141303419248833)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4227369)) (leaf 653)) (.fork (leaf 85214097530891) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4342021)) (leaf 4210967)) (.fork (.fork (leaf 67626206978075) (leaf 99509896421429)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 42817151055) (leaf 123710025179345)) (leaf 110512261111943)) (.fork (leaf 70927023825015) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4522393)) (leaf 55253571)) (.fork (.fork (leaf 48051224604) (leaf 30239724199943)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 43756789853) (leaf 96211495673871)) (leaf 911196409186092209084383756336)) (.fork (leaf 4555201) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 688339999733882083300511727622)) (leaf 132507057627309)) (.fork (.fork (leaf 4424109) (leaf 141302345474265)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 40266702889)) (leaf 4588001)) (.fork (leaf 53332555767837) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1158785629216065251710269030484)) (leaf 4587977)) (.fork (.fork (leaf 141304358985951) (leaf 732911281978543932467369508872)) (leaf 55024167))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 53221707)) (leaf 4456953)) (.fork (leaf 59928820162629) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4571565)) (leaf 68726792233005)) (.fork (.fork (leaf 4292909) (leaf 70927023824991)) (leaf 5218911))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 61029271347279)) (leaf 445254361817)) (.fork (leaf 123709622509721) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 101717107974297)) (leaf 87420906365063)) (.fork (.fork (leaf 53330676293663) (leaf 841863304062557166928214392852)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 122) (leaf 56875785)) (leaf 4440493)) (.fork (leaf 85214231748619) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 132506252353681)) (leaf 57449295)) (.fork (.fork (leaf 136905372803241) (leaf 62125695688749)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4358523)) (leaf 955748349207967563039883952259)) (.fork (leaf 641) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 54712833)) (leaf 4506061)) (.fork (.fork (leaf 106115691372719) (leaf 132507057823917)) (leaf 4538755))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4260199)) (leaf 56892171)) (.fork (leaf 4211023) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 62129722662957)) (leaf 139103053652125)) (.fork (.fork (leaf 56548065) (leaf 4374849)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 69827243663455)) (leaf 123709622509769)) (.fork (leaf 68727597867061) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 48934106603545)) (leaf 4522397)) (.fork (.fork (leaf 95115071037453) (leaf 112705378295877)) (leaf 681))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 85221748859011)) (leaf 119309428007063)) (.fork (leaf 4342047) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 123709890863261)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 53332690051161) (leaf 119311441272983)) (leaf 4268551))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 131403384938543)) (leaf 4309351)) (.fork (leaf 29138736029701) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4440541)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 136905641205941) (leaf 458677773053)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 16084304263614980227)) (leaf 61029942616163)) (.fork (leaf 64327403610181) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1005271996146404661023355322390)) (leaf 54303183)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 713101823203226734181224775704)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4243741)) (leaf 66526426882133)) (.fork (leaf 132505178595533) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 78624276406403)) (leaf 4587989)) (.fork (leaf 68727060930605) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 49796268086) (leaf 58384737)) (leaf 31339772813337)) (.fork (leaf 35738356211759) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4505987)) (leaf 437603017411)) (.fork (.fork (leaf 66526426882073) (leaf 4505991)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 58384753)) (leaf 4530727)) (.fork (leaf 53823291506) (leaf 4342097)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56695539)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4473321) (leaf 51129505521691)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 72019286745091)) (leaf 134705544077493)) (.fork (leaf 655) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 136905775325399)) (leaf 24740152582149)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 120406926254107)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4325665) (leaf 57990033)) (leaf 122608365592731)) (.fork (leaf 95117218521101) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 931005867666333557035696324664)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 585)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 48933166964805)) (leaf 1163737994057491022557568221270)) (.fork (leaf 101716973494325) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 452637237995)) (leaf 80814775779332)) (.fork (.fork (leaf 4587973) (leaf 4211031)) (leaf 58384669))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 911196409186092210183895384112)) (leaf 141303956283625)) (.fork (leaf 4432411) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 56629748359175)) (leaf 129208120270947)) (.fork (.fork (leaf 4522423) (leaf 7129)) (leaf 4325717))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62126769446957)) (leaf 139105067163771)) (.fork (leaf 48856629288) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 122610110881991)) (leaf 124801482793059)) (.fork (.fork (leaf 47834058006599) (leaf 633)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4260137) (leaf 1267728283084220674327277469824)) (leaf 4407799)) (.fork (leaf 56482521) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1238016210762704572061983604852)) (leaf 58006419)) (.fork (leaf 4374789) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 55040553)) (leaf 57731273269289)) (.fork (leaf 458812007165) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4243797)) (leaf 123709622493385)) (.fork (.fork (leaf 35738356211743) (leaf 56302275)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 50064736314)) (leaf 45631544647683)) (.fork (leaf 69827109511271) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 141303956283609)) (leaf 4407731)) (.fork (.fork (leaf 44535388905489) (leaf 1105924)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4309357) (leaf 625)) (leaf 129207851311203)) (.fork (leaf 583) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 96216999387271)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 54663675) (leaf 137997098901595)) (leaf 4243821))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 66524279136309)) (leaf 461765157637)) (.fork (leaf 4210951) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 85214097530899)) (leaf 66526426865737)) (.fork (.fork (leaf 99516339658901) (leaf 4489665)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 99509359386645)) (leaf 4505997)) (.fork (leaf 48934106505241) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 911196409186092210184164016176)) (leaf 72019286728707)) (.fork (.fork (leaf 53565813) (leaf 53762445)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136904835670185)) (leaf 454248047345)) (.fork (leaf 4358441) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 648721082183211673325238550535)) (leaf 70926889607285)) (.fork (.fork (leaf 140203907735727) (leaf 33538661785629)) (leaf 4473223))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 445120127705)) (leaf 599)) (.fork (leaf 130) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 42951385169)) (leaf 58186665)) (.fork (.fork (leaf 105014032031895) (leaf 4489631)) (leaf 4522391))) (.fork (.fork (.fork (leaf 4588005) (leaf 14844950634499)) (leaf 48933703852103)) (.fork (leaf 58399683) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1109252612881106658073752371264)) (leaf 53332690018385)) (.fork (leaf 69823216672815) (leaf 4440451))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 68727732084829)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4424149) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 38521659407)) (leaf 35737953558581)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 5021876)) (leaf 4358451))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4473337)) (leaf 4342049)) (.fork (leaf 693292364427837485998026178580) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4407683)) (leaf 457066963705)) (.fork (.fork (leaf 4227437) (leaf 119311441666201)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 141303956299993)) (leaf 53942691)) (.fork (leaf 132506789388457) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 48933972287513)) (leaf 4309317)) (.fork (.fork (leaf 107211712913411) (leaf 18144022454287)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1143928535577249675704961974350)) (leaf 53330676293649)) (.fork (leaf 4391271) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 1188499817268455151218130681952)) (leaf 40669405231)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 103916265447477)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4342041)) (leaf 96218475782191)) (.fork (leaf 4506001) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 50467438656)) (leaf 56531679)) (.fork (.fork (leaf 4440533) (leaf 53331750412305)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 52642485)) (leaf 114912724066449)) (.fork (leaf 99509359501333) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 130307497500869)) (leaf 464718308107)) (.fork (.fork (leaf 891386950410734484999132217384) (leaf 931005867666333557036501762104)) (leaf 58384727))) (.fork (.fork (.fork (leaf 54352341) (leaf 822053844696854088489839919116)) (leaf 250)) (.fork (leaf 30238247673863) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4465183)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 118207768879239)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4563499) (leaf 97318390276241)) (leaf 931005867666333555936184696888)) (.fork (leaf 138004481728715) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 95118293082253)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4571549) (leaf 4211015))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 46734412161093)) (leaf 4473301)) (.fork (leaf 136905372803273) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 58384719)) (leaf 4342105)) (.fork (.fork (leaf 136901614280873) (leaf 86322064891931)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 124807791796355)) (leaf 120407194820635)) (.fork (leaf 122609976598687) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 132506252353741)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 113811198697607) (leaf 56515293)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 454113813233)) (leaf 1109271653573455062324326301760)) (.fork (leaf 99517816021045) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 679)) (leaf 434515632827)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 54843921)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 118209782145159)) (leaf 138004616012003)) (.fork (leaf 4407711) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 135804653068487)) (leaf 4309253)) (.fork (.fork (leaf 117111747322053) (leaf 56924943)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 48453926946) (leaf 827006209981051255601953849414)) (leaf 136901614280857)) (.fork (leaf 37934560485379) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 432904823479)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 31339772813353) (leaf 66524279119897)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1163730740281207899548793618518)) (leaf 47833655336967)) (.fork (leaf 129207986053219) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53385567)) (leaf 98)) (.fork (.fork (leaf 575) (leaf 871577492225609516479219892256)) (leaf 5021748))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 461630923525)) (leaf 452368769771)) (.fork (leaf 4424105) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 43433863553039)) (leaf 53331750395977)) (.fork (.fork (leaf 53205321) (leaf 4292941)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4211019)) (leaf 70927023743073)) (.fork (leaf 62127843385361) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 51132727140421)) (leaf 693292364427837485998026178568)) (.fork (leaf 4325729) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4538769) (leaf 4342101)) (leaf 970605442699177659059233914888)) (.fork (leaf 473846227747) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 47782756376)) (leaf 4342093)) (.fork (.fork (leaf 70926889525313) (leaf 35736342732825)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 467537224469) (leaf 841863304062557166928214507588)) (leaf 53332555767885)) (.fork (leaf 55761537) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4292929)) (leaf 53778831)) (.fork (.fork (leaf 461496689413) (leaf 62129856897071)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 57285435) (leaf 4342039)) (leaf 99513654485013)) (.fork (leaf 53959077) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 85218258280459)) (leaf 615)) (.fork (.fork (leaf 130307497500845) (leaf 29139004465157)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4276597) (leaf 4489645)) (leaf 851768033450251791294591041608)) (.fork (leaf 110511187435657) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4456951)) (leaf 35736342749201)) (.fork (.fork (leaf 44) (leaf 109410601984131)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4571523) (leaf 4571575)) (leaf 85218258313243)) (.fork (leaf 4276533) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 69825498701903)) (leaf 4424161)) (.fork (.fork (leaf 118208171532423) (leaf 118211393151111)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4506029) (leaf 57072417)) (leaf 130304007577645)) (.fork (leaf 120406926319643) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 42280214599)) (leaf 132505178546321)) (.fork (.fork (leaf 55528894341157) (leaf 85218258296859)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 128107668906181)) (leaf 1153833264669796396540917596242)) (.fork (leaf 55073325) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 118210990497927)) (leaf 141302345474257)) (.fork (.fork (leaf 42334217707533) (leaf 110512261243017)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4358521) (leaf 119311307448473)) (leaf 4399639)) (.fork (leaf 105015642808479) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 39058595863)) (leaf 846815667870933741150711365654)) (.fork (leaf 35737416622125) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571585) (leaf 1247920940039705221737177874552)) (leaf 25839664226311)) (.fork (leaf 871577492225609516479488393248) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4473299)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4588021) (leaf 4366867)) (leaf 4522465))) (.fork (.fork (.fork (leaf 673) (leaf 55237185)) (leaf 46843117578)) (.fork (leaf 57613155) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 72019286777859)) (leaf 4497955)) (.fork (.fork (leaf 58203051) (leaf 1188490447982663666200514658400)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4456857) (leaf 1178586625400023222798062420060)) (leaf 55056939)) (.fork (leaf 83022322917507) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1143923699357457876775989264462)) (leaf 141304358772929)) (.fork (.fork (leaf 123709085573265) (leaf 58384705)) (leaf 56351433))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1138976170440675999679115264076)) (leaf 140200686117039)) (.fork (leaf 4227417) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 132506789388489)) (leaf 56171187)) (.fork (.fork (leaf 53332689936415) (leaf 95115071037483)) (leaf 4243715))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 34636696870927)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1163737994057491022556762914902) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4538781)) (leaf 138004481663099)) (.fork (.fork (leaf 57465681) (leaf 57629541)) (leaf 55433817))) (.fork (.fork (.fork (leaf 455724622579) (leaf 45099130993)) (leaf 629)) (.fork (leaf 58384693) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4391297)) (leaf 44535388905541)) (.fork (.fork (leaf 464852542219) (leaf 980510172086854270676569718796)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 127005338443943)) (leaf 91819355463811)) (.fork (leaf 140204713140347) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4555249)) (leaf 4227353)) (.fork (.fork (leaf 62125695672361) (leaf 4309255)) (leaf 4555191))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 46574649350)) (leaf 55958169)) (.fork (leaf 53332287348809) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 55531042054213)) (leaf 35737953542169)) (.fork (leaf 44535523123217) (leaf 4473289))) (.fork (.fork (.fork (leaf 40132468775) (leaf 65427854876743)) (leaf 4456945)) (.fork (leaf 52883652708) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 27 8 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 51132995575837)) (leaf 635)) (.fork (.fork (leaf 112706183635021) (leaf 4440501)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 52828443) (leaf 51133264076869)) (leaf 439079592649)) (.fork (leaf 96214716899371) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 123709622395033)) (leaf 4407703)) (.fork (.fork (leaf 4210971) (leaf 99517815234611)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 123709085556937)) (leaf 4456927)) (.fork (leaf 16079734143533146123) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 131404458745903)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 123709622493337) (leaf 4465183)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 443375084243)) (leaf 436126442177)) (.fork (leaf 4424133) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 673482904471784551806394269704)) (leaf 134702322458677)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 473711993635)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4407775) (leaf 70927023808609)) (leaf 467402990357)) (.fork (leaf 55530505150469) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 124808731320451)) (leaf 86322065793051)) (.fork (.fork (leaf 96210421899303) (leaf 443777786579)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 54139323) (leaf 109411541508227)) (leaf 4276521)) (.fork (leaf 4522497) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 48930482233367)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4276505) (leaf 123709085573321)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53328528744465)) (leaf 1049843277800734667185996464168)) (.fork (leaf 56908557) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 846815668756404478836625522758)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4276503) (leaf 62129454243913)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4227393) (leaf 4489713)) (leaf 114912858317001)) (.fork (leaf 76425118900227) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 43891023967)) (leaf 443509318355)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4473257)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4571561) (leaf 1109271653573455062323789299776)) (leaf 846815668756404478836625424406)) (.fork (leaf 48933703852101) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4211027)) (leaf 106114751783085)) (.fork (.fork (leaf 56122029) (leaf 4473303)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4309295) (leaf 688339999733990172990103502854)) (leaf 4325661)) (.fork (leaf 31339638497305) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4309289)) (leaf 66528440279095)) (.fork (.fork (leaf 70927023349823) (leaf 87421711769627)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 43435608825863)) (leaf 30238650343447)) (.fork (leaf 473577759523) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 460154348287)) (leaf 4571527)) (.fork (.fork (leaf 4374801) (leaf 125909316690019)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 807196750615330164414538596358)) (leaf 4358509)) (.fork (leaf 1228113899115946189564484649072) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 140204578824415)) (leaf 57088803)) (.fork (.fork (leaf 70926889607261) (leaf 86322065875085)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 30239724216359)) (leaf 56138415)) (.fork (leaf 121506572230797) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4407687)) (leaf 114912858284177)) (.fork (.fork (leaf 42682916941) (leaf 643)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4538837) (leaf 66526963769429)) (leaf 51944013910)) (.fork (leaf 4325697) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 92919001391241)) (leaf 58384717)) (.fork (.fork (leaf 4473267) (leaf 106115288703129)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4424089)) (leaf 4571537)) (.fork (leaf 4497955) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 455858856691)) (leaf 4407759)) (.fork (.fork (leaf 92918464454791) (leaf 66528305913909)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 61029808201775)) (leaf 96214716899343)) (.fork (leaf 931005867408065628105368862776) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 708149458509379421723259224078)) (leaf 69827243532351)) (.fork (leaf 56187573) (leaf 4555265))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 72018481422339)) (leaf 123710025162911)) (.fork (leaf 4440461) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 17044242358287)) (leaf 68727329169461)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 53025075)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4489629) (leaf 26)) (leaf 106114751766673)) (.fork (leaf 1005271995260933923337441165334) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 29139004497941)) (leaf 4505993)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1129071441495734758279226654792)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4358445)) (leaf 473443525411)) (.fork (leaf 112711552868493) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 70926084087873)) (leaf 4522421)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 464584073995)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 76424849481731)) (leaf 4456879)) (.fork (leaf 631) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53331750363153)) (leaf 52822711)) (.fork (.fork (leaf 58384725) (leaf 138003542139035)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 457335431929)) (leaf 70926889394241)) (.fork (leaf 4325725) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 134702322327605)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 66527500754985) (leaf 693292363247137775041065943048)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4440477)) (leaf 58384685)) (.fork (leaf 4456905) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4211039)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 70926889590881)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4292891)) (leaf 95115071070253)) (.fork (leaf 46734143692805) (leaf 886434585716887172541300916262))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 693292364427837482149534138376)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 4358455)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4374835)) (leaf 58383297)) (.fork (leaf 53331750035473) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 99517816152117)) (leaf 4555181)) (.fork (leaf 66526426865689) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4292987) (leaf 1148880900271092483464258256976)) (leaf 455590388467)) (.fork (leaf 101716973658265) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 140204578791547)) (leaf 80823433846787)) (.fork (.fork (leaf 141302345490653) (leaf 106115557138605)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 460020114175) (leaf 85222151577731)) (leaf 4407743)) (.fork (leaf 4588017) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 58384687)) (leaf 99509627953173)) (.fork (.fork (leaf 100617059377319) (leaf 70922862534689)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 767577834835439091427274276902)) (leaf 990414901474535384244131266576)) (.fork (leaf 101716972740661) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 54155709)) (leaf 66526426767385)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 836910939368709853920291733522)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4292893) (leaf 438945358537)) (leaf 673482905652376172523805573128)) (.fork (leaf 4506031) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 16084238292916330507)) (leaf 128106595147973)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4456849)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4563499)) (leaf 54122937)) (.fork (leaf 4432411) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 112706183602245)) (leaf 52232775721031)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4440525)) (leaf 4506085))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 56154801)) (leaf 866625127531766708720460546126)) (.fork (leaf 123709085556881) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 141303956250849)) (leaf 57731273482279)) (.fork (.fork (leaf 4440475) (leaf 4587999)) (leaf 53002939))) (.fork (.fork (.fork (leaf 55941783) (leaf 53331750395921)) (leaf 123709890928845)) (.fork (leaf 4555177) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 66524816023605)) (leaf 4301323)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 57432909)) (leaf 55827081))) (.fork (.fork (.fork (leaf 55450203) (leaf 127008827564131)) (leaf 136905372803301)) (.fork (leaf 96218744217647) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 881482221023039860632889884708)) (leaf 639)) (.fork (leaf 443643552467) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4342109) (leaf 48934106112023)) (leaf 52232238784583)) (.fork (leaf 66527500755017) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 99513654517813)) (leaf 123710025162959)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 121510330736797)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1049828770395719859609753681960)) (leaf 1138976170883411369896697167948)) (.fork (leaf 127007083520135) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4342045)) (leaf 645)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 89619258433539)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58384671)) (leaf 56628003282983)) (.fork (leaf 458543538941) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 26941189365801)) (leaf 55401045)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4506057)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 53598585) (leaf 62127843434573)) (leaf 822024830477183337389646970892)) (.fork (leaf 52212482138) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 123709085573325)) (leaf 139103322218701)) (.fork (.fork (leaf 137997233119323) (leaf 4243805)) (leaf 4456919))) (.fork (.fork (.fork (leaf 53926305) (leaf 15971647750865510403)) (leaf 53332287332425)) (.fork (leaf 55204413) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 116008879808643)) (leaf 4309265)) (.fork (.fork (leaf 69827243728991) (leaf 4268551)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 35736342749209)) (leaf 4260177)) (.fork (leaf 136904298930329) (leaf 4456863)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4358503)) (leaf 46732801122309)) (.fork (.fork (leaf 457201197817) (leaf 127005338427527)) (leaf 172))) (.fork (.fork (.fork (leaf 4587983) (leaf 141304224686305)) (leaf 841863303177095435342177665044)) (.fork (leaf 4424129) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 96210421899279)) (leaf 139100905971885)) (.fork (.fork (leaf 51407077454) (leaf 455321920243)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 54696447) (leaf 67626072694811)) (leaf 62128917192777)) (.fork (leaf 4538777) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 441898509007)) (leaf 53331750412361)) (.fork (leaf 57105189) (leaf 55777923))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 990414902064898750246649167888)) (leaf 118211393167559)) (.fork (leaf 101715094462601) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 226)) (leaf 4243763)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1010224360840251973481320742936)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 65427989127267)) (leaf 464315605771)) (.fork (leaf 128106594902153) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 137997233135739)) (leaf 57645927)) (.fork (.fork (leaf 444985893593) (leaf 4260113)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4325659) (leaf 42334217674757)) (leaf 42336097181701)) (.fork (leaf 861672762837928402911926845516) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 34638307647519)) (leaf 35736342732817)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 132506252353737)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 55630449)) (leaf 4473241)) (.fork (leaf 57416523) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 70927023743041)) (leaf 105015105675311)) (.fork (.fork (leaf 50601672770) (leaf 47832447000599)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 577)) (leaf 871577492225609516479488393296)) (.fork (leaf 105015105871919) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53328528793617)) (leaf 141303956300021)) (.fork (.fork (leaf 140202833862871) (leaf 4456841)) (leaf 4211047))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57730333745221)) (leaf 87421443301511)) (.fork (leaf 114908697059465) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1025081454921766890906921844766)) (leaf 4440531)) (.fork (.fork (leaf 4530727) (leaf 657)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 673482905652448238364382052364)) (leaf 103915996749877)) (.fork (leaf 58384761) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1084492905179650891422031331382)) (leaf 99517413531813)) (.fork (.fork (leaf 53330676293661) (leaf 1228113899115955198962762645616)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 87421577420827)) (leaf 85214231765019)) (.fork (leaf 100617059360903) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 466060649233)) (leaf 1084509830362490931464203714614)) (.fork (leaf 45636067449) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 55220799) (leaf 4587987)) (leaf 53582199)) (.fork (leaf 1059748007188411278803332268172) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 54893079)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 57729796874309) (leaf 53332287234073)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4276485) (leaf 119311441764563)) (leaf 136904298930377)) (.fork (leaf 25840603750407) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 127008962797667)) (leaf 29140078370853)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4309321)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4407727) (leaf 114912724066501)) (leaf 4596271)) (.fork (leaf 56628540153895) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 119311039013063)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 120407060602907) (leaf 47380054034)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4506097) (leaf 1257824460501553204927940493436)) (leaf 141304224555201)) (.fork (leaf 437334549187) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 478275953455)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4276565) (leaf 62129722695761)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4538779) (leaf 649)) (leaf 132506789159081)) (.fork (leaf 138003407855771) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 30239992635415)) (leaf 54532587)) (.fork (.fork (leaf 55614063) (leaf 66528037642313)) (leaf 4309293))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4243717)) (leaf 1158785629363639204299945443412)) (.fork (leaf 464449839883) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4260151)) (leaf 48934106603603)) (.fork (.fork (leaf 4587981) (leaf 136904835899561)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4292973)) (leaf 4596271)) (.fork (leaf 935920755438411884356153589818) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 53689057392)) (leaf 96217938911367)) (.fork (.fork (leaf 623) (leaf 437468783299)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 58384681) (leaf 107212249784323)) (leaf 105015105904687)) (.fork (leaf 1188499817268455153417153937504) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 762606125262424593148619816980)) (leaf 4440573)) (.fork (leaf 4407767) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4391269) (leaf 1049843277800703140339202981928)) (leaf 1084509830362490931463398277174)) (.fork (leaf 665) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889607277)) (leaf 69826572574767)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 46173003905)) (leaf 54680061))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 134702859460661)) (leaf 4260161)) (.fork (leaf 132503030833297) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 95118829920301)) (leaf 52229017165851)) (.fork (.fork (leaf 4334095) (leaf 54499815)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 56367819) (leaf 92919001325703)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4210975) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 70926621139033)) (leaf 35737416605737)) (.fork (.fork (leaf 58384665) (leaf 1158785629363652716749034913876)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 56679153) (leaf 4243829)) (leaf 1188499817268446144018875940960)) (.fork (leaf 141303956250817) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 55974555)) (leaf 45501833335)) (.fork (.fork (leaf 53008689) (leaf 140204577906811)) (leaf 4235779))) (.fork (.fork (.fork (leaf 58384741) (leaf 4522395)) (leaf 74225826193411)) (.fork (leaf 70926889525345) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 467671458581)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 132503030849709) (leaf 53332555702301)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 35738356146207)) (leaf 4210999)) (.fork (leaf 1158785629363652716749034520660) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 138004750229731)) (leaf 98416693764227)) (.fork (.fork (leaf 99515801968661) (leaf 53975463)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 58219437)) (leaf 18144022437905)) (.fork (leaf 4587985) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 57596769)) (leaf 62129453998121)) (.fork (.fork (leaf 123709622509781) (leaf 4276569)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4538849)) (leaf 101717107974313)) (.fork (leaf 70927023611969) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 990405230067978467210733617168)) (leaf 140202833862815)) (.fork (leaf 58022805) (leaf 56711925))) (.fork (.fork (.fork (leaf 4325685) (leaf 4243781)) (leaf 106114751766697)) (.fork (leaf 100615985488007) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ca667cc750dea31ca666cc75064a31ca665cc75150631ca664cc75055a0b32663cc750fee0b3259ccb3918e9331663a82bf18e5330e2538c749983036463a4cbf949a31d265ec33118e932ee4458c7499731cf41034cb794661ba40734cb58dce15f42e987d9051a24ec0ba88df12da121403f4cb39902051a658c87305ad32be0078cad8766155a63bc84b18ea2d7c5ad8c7699330e345dc8bb5175e325c3fa8a4f0bee2bbc643872119321472655cc8b190a16144738a39018e17dc5378c7099531afc64f4ca79872193c6514ca58c9e30ec651c83f193f2da41fe4ca1990a2c6c58c8b1319422c645898c9705822f7c5f18c9f0d3932865278be117ce0b0434e875f018d327e648875f04ea327651c8c9b8bee29ba64cc9a108a9325e642838d018e1fd43af85f70d3a29bc5f48c9584ea3242649c9d70d1e0b0a648ca0b19222b94573897d0a3a02342654c9198d224940818835011a25f4575851c98f3322c6428c8f0b0a28e42fb88e7018e31c45378275011a31e428e8b0d17c60b0263cc6ed0b0a28e42fb80c711ce31e2647cc851916239c2c280c716222c5c646c2c117be1a72645c6ed190b08e4644c8b504ea282c6438c8915ce2bac6424c8999120b7c3df88b5069e09d4527808d17621472644c103099624946348ae512fa2ea45d5851d149e1aec1a787be990f2ba45768c85953231a44be8c83906a2492640c48d071a048c3ee8a9f0c3e03844f480fb123131fe2468beb17ca2afc018868518fb1a7458682c098f7115428e4c798d3a31c45f48a6f0a3a09d40464c7784ee01aa639ca0518e531d635a8c738fb611aa638cc71161a2c541608be1149d31c634e8bdf17ce0b045878a4e98df12045c387ea98db26fc635caa906f131a639e861898cf234c2d24c6583621692631c66f0b49318615085a498bf00dc2d24c5d8e22169262dc5a5087a078262cc5a51036078262bc5a50b52078262ac5a5077a0782629c6110d4d314612686a6989f10843534c4d80be1a9a625ca910d4d312640b87350b49311e40b83650b49311640b88bf0b49310e40b85550b49310640b8599096930fe40b81d7096930f640b84a9096930ee40b80dd096930e640b8a53096930de40b8335096930d640b888f096930ce2d2820101d930c62d283cf01d930be2d2801501d930b62d28acb01d930ae40b8823077130a640b80f30771309e40b89150771309650d86a698470c7c3534c2191021a9a60fc50b0d4d30760a886a6983725943534c198bfe1a9a60bc23f0d4d30563c786a69827104c3534c1180a61a9a607c3f70d4d303635380350599302e353870f05993026353889f0599301e353852d0599301635381710599300e353862d0599300635387a305992ffe1dc80ab102d2ff61dc86d9102d2fee2a480ec97f319340764bf784f203b25fac3d301d92fce56980ec97e3128c0764bef81da29244854bed81da0cb44854beb81da14544854be981da25dc4854be781da184c4854be581da093c4854be381da108c4854be181da01844854bdf81da2a4c4854bdd81da209c1dc4bdb81da12fc1dc4bd981da03e41dc4bd781da246c1dc4bd58eba1a9a5e9c38b0d4d2f4647286a6979f0ee40e280ec979b0ee44e880ec97970ee434180ec9793248c1dc4bc78b7a0ee25e2c01707712f0e56683b897831da41dc4bbf873a0ee25dec8f107712eee1dc815900012ee61dc896f00012ede1dc860900012ed61dc824500012ece1dc879500012ec61dc841b00012ebe1dc805900012eb61dc8a8700012eae1dc872f00012ea61dc836300012e9e27981e0974b25440f04ba3844e07825d0c03903c12e7e53081e0973b0d040f04b9b80f607825ccc9f903c12e5e16981e0972b207c0f04b93897207825c8c1e115be16925c7c1e10ef216925c6c3af03c12e2e0f082c70b492e260f08a590b492e1e0f088970b492e1623082cc970702641664b818d960b325bfc2f105992df642882cc96f727f425a4b79897612d25bbc0f509692dd648b84b496e716c425a4b7183a612d25b7c69b09692db625a897b102d2dae25a8617102d2da625a8469102d2d9e0f0815312152d960f0896712152d8e0f0860112152d860f0824112152d7e55c82cc96bb064c1664b5b93520b325acc65505992d5e13e82cc96ab1f2c1664b5388be0b325a8ca1105992d3e36282cc969b0bb41664b4b908e0b325a4c2cd00f21a9a5a3c6ab05992d1616682d10d4d2d0e16685ab0d4d2d0616681e70d4d2cfe1668add0d4d2cf616687770d4d2cee16680e30d4d2ce624782cc966f27744854b358d26242a599c80b12152cc624f890a965f034c4854b2d948a242a595c6fb12152ca6544890a964f1cc44854b2592161f440764b239216025c0764b21921628540764b1f8d92242a58ec90b109a03b258dc90b023203b258cc90b0b9a03b258bc90b07c203b258ac90b004203b2589c90b155a03b2588c90b070203b2587c90b11b203b2586c90b0aee03b2585c90b0a320002584c90b12f20002583c2cd06921a9a582c17d05992c0e4cb82cc960318fc1664aff84da0b3257ec7b305992bee22482cc95f30f540004af7803a000257ac00112960ee2579c0010bbe0ee2578c21f00012bbe000889d07712bb6000898907712bae000862b07712ba6000843907712b9e000807507712b9600089f30771) (q (ReplayFast.packedGroup 6 0x39b669c8c190d9e241c735c8c11cd314240014e6788e60f6c2164e65894238044f74e639b0e180a71bc4251c6d398646f84849cbf1fac72ec8cf0fc9396e06a8e5982ca0eea72bcd71185537466e88d989cab131433082329ca70ecc37e4e5194960d1a6fccd111bf1393e1d98a129a0f2f2c6834d8f9b1e0c22726cd8f0611392e3ff886e9c930bec3af4dd38ab21372715c7531c5537866cc8de11912374c4064e47856e291a6e7cd99052e2a7c30f8dcf01c139165d681d49b9b37344f44d419a82253a6e9cc7b1ba60ea263dcd0f18f5390e49a842d1c830f6c1774e3f85f6059c03686629c7b059c03689b898eb357c63a4c739aea04ba5d3ca4b15292e8e5d18ba718eb113c3dc8c7502aa31ca71dcad51c730b9c6cacd950319389e05d88df1c4e24ea71bc65d027a137471ac7530fd938ce246838d05f6387e70f86629c631094717c65d09b938b665188f7007d38ae153807e98db0fd463680b69c53276c43e4e278cba26d426e81750ea6388c15382d500fd38962c787369c47297c69487129c4328e42c284e31372387e036891902ce20a42ce84aa9c3b12ac0b3806c9c370f6c0c74dd19ba20a5a615cbdd185630c40f44e19821a278270bc9e91c2b1f74070861f153d384e41f85909b2b08f46ca84969c23063c1ed83a69c1f08846074df981062a2c6fc87ae9c1b36042674e0b810a0f1c704c6a11c0f295412c874108e23662702ca9912f9380e49d88de9c03163c0f14dff998e35746758dfd95422de43104dfb9aba161c67586209bf321941954df78766258a6fac509029d36fe5e98dbe9be7343c0ee4df18f6a05940994def852237b648c81f1105224026f2cde515ca25f42658c7909c61f7454f861f01c227a407d89189bd72e3c21f4b4392522d0c1714c97990a325c3af8a4f17ce1a726f4c5a317820b226f3cafb1aaa0dd4596c1a1165a0a3a6f2cc69124a040c63c84e30fba2a7c30f80e113d203ec48c4de39916293a6e4cd331b922d2c1d44de1947216142718ddf8fba246454f80fb0c3e27a40704daf9ac6309456d83c514860adc2f0800b1b5d37765738ae5123203ec4f480e10c3e2a7c3ee84e318f232ac265864912fa376e35d8dd9975214726ebca6f193a37562fb87f50581374e14b8dd1953e187c0708dcf93d2373607d89189b47368c5714dcb9ae60b544b68d0b02e537266638cdf1a6634b41d481f113a618826e3c3bb1b7607626e2cdb912c5370e1e0816512fd31ee69c8906990f2bbc63d8c8698e30e3439084090bee28e43fa875f18e136d66b18c151b69370633489069b7f1c1c0ec4dbd975e2ed46484dbb93b607d26dcc3b315c536de4328a3a9b6b068c47c4db3840a24ac521879d0abd36c61ed84729b5f23e42b78c0e9b5b276c1e04dab8b1e16ca6d4c8650449369e3ce897f1486276c49583c1040a347434c4da58dfa368e1d9800e9b430f14284800a9b3f2b8c1d98ad899332ee45da8a4f15de2c54643851d1932115463889a10ebe36743904c9d961a2c3c34e8a4f0ebe32726ceca390bed366e091838d190a1fd42c2875f0bee138c34e81d5162a2eb45278c91191729bc13a4d998bb636644a181c71915366665581d504ea365e5d68bb3192132a61848d95092e08f46548d971b1630dc61f8c5b068e2e246c78ca30b221bfc212865d09ba1d4c3f6813d05ad328e3278ca29b2f316462d87eb17160d1a6cacc5718b236546c587eb170e364a6cac29d05fe0fd41844d9389020c2463582ff07e936466c587ea9953063461b8c3f05ae04f43f6875309ba197421284a519520e8a6c7c411147a2b0c62b8d8d89d219ac2404d8b95521d2a635cc6b035d31b663680ac9b13239c6454c85818e3212644c95b1911361e0528a1e9b0b1b4417b4d8390aa137a6c0c11d127935fe1f7802c9afb2adc3ac4d7b8712238a6bcc581038135de4e7867e9aeb0aac3f84d73890e030a6b8ca330dd135be18888789adb13ec0a04d6b880601226b4ca690e35359e1a588ac9acb14f40bf4d63933219026b0c26f0f6d357e22680889abb03fc4904d5b8b7207f26accac90ec9355e1cc88ec9aab275c3474d53856a20126a8c58918e5353e3458c729a9b0ac46394d4b8ffa31ca6a4c73d0c69351e39e82649a8b1cf43d44d438e7a110a6a0cc7308ce1a9a69fcc7301421a9a612cc2518e534f62ea8c729a7708546394d3987d631ca69bc02918e534d65598c729a671d546394d3191c231ca697c57f18e534b60de8c729a570b6c6394d2998e620ac63a4d2798e6130c63a4d2598e603f463a4d2398e6247c63a4d2198e616dc63a4d1f98e607e463a4d1d98e60f2463a4d1b98e6004463a4d1998e62b1463a4d1798e61d8c63a4d1598e60e5463a4d1398e623ac63a4d1198e61f8c3534d0f98e611dc3534d0d940231ca685c6b118e5342616c8c729a0f1cf455e4d058e7a17d2681c73d0a220ee2680c78718e933fe2058c7499fb29cc63a4cfb86a231d267ccc75005e0b325afcb5f18e933de63a875b059933d651a8c7499e71bac63a4cf1862631d2677c87b18e933b627e8c7499d7050c63a4ce992b231d2673c5f118e9339611a8c7499c7101463a4ce198e61d9c63a4cdf98e60e6c63a4cdd91de31d266dcc750b1a31ca66ccc7513b231ca66bcc75100e31ca66acc73093631d2669cc75019e31ca668cc751482) (ReplayFast.packedGroup 6 0x3c0471d4ee78d2e3b9c0af8739013e174c2be86e719562eb457a844703ee27a4070861f153e1f740918ca09dcf057c39c809f0ba615f43738af5088e07dc4f480e10c3e2a7c3ee8c95068e057c39c809f0ba615f437380430f623b9c705830d0376084c50c851706d1382e5338e0a9957075457a844703ee27a4070861f153e1f742718cab04ea36f448c8e090802111a57ac0430f6210047734bb99ce21ec42f58bb905ad376e6ed8bab15e939c66ed8bab1bc9376e5db81d49dcf3b9c16b4dbd9b7a0b5a647cc8f1bb52ed65da8e7119052ed65da82d697672ecc5d48af59e06138c63c4c8397662ea46f24bb397660752634cc8318d1322e62b8c5918d5323679a8c8d0bed3cd679a8c8b15ea2b9c7994f3595de3a6c5274f33953232425ddcbbb05ad3b9e5dd8ee69d373a6c79980ed13620ee2799cf331216236c0764f338002271c1dc4e9b9d363ccc000867507713cce485838301d93a6e076819b077139166af82f913353be677c8e9b1c893cc6339829f11263cbe5a58d5d1672274c6728620990f36f413a8bb9176a1c8453789a1190e293a5d7cbaf1e0631e45dd84e303a93cb66b186989e5735b42ee4f2990b219a476ecd5d1a1e355476e88fe9e43308c6c08d550d2a029c0288f210d3d3c9e35983ac9e032e2c5c48f009c9b2ba4573873b06020a0c58f4d8b9abe266a652cd870f9d321664282c09e0b2f345e7865098fb35641454f1996d6331c66b8f189b1333dc08f8b4d04ad366e6c2856516ea1d126f0cbaf05ae17ac3d88d59175a07546e88de1133e0ea264ac123071a12340a38bef192a2eb40ea8bef17da2fac5f284e31b36362463e4c95993a325277ecbbb05ae3bf409e8b8917161fb47828ca518b21fac6c58e4c9e0b3c143a94e0781f6381a792cd8519b633545524c2b9ae2243c6154f2397a6313c611870703b20d4c790ce2903e93c7e59082469daf298c76b4dd78fae347450b4c71871a12340a38c711e060b7c324818719222ec45f18be91bae293a78ecbb517723c1c6de4f1b94de192278cc8fb19aa07bc65c856d05d13c5e51387a5168d376e63c8cab1e0619246ed4b279302148c180847b0506223412b806b165e2c9c58f4f158c4a148a789c5230c4a2232788cd5f0c853c3e4448a949e1b1f6449d4f0b9672096a636cc6d0611380e2f58a9501761f647014f0989ea33543704edb9aba3b6a646cb11162e323409187dd153e187c07089e901f62462783c04d0a86061c6438409149d329e32784d30746035c128819f05e6009c33d895710e61fb416b8753194e3c1626e85910cba1bfc2124f038206132c492897d15ca31a2780cd8f1dff31646c84efd977630ec16b83a3027a1fb43a984dd0cba10942528c5b068d3bee3e184269df308bc4ca8de503aa2eec77182d71def17ac1354ef596d635746638aa102d2289c497876f1972336c47d4ef3871a2fac5f28a390fea1d7c63e4ef18b3a387670e86629ddf35a45458bc30c1932361c68a390fea1d7c6464dfd9aba2ce46fe4eed9aba2ce41158cf304b53bae5bf83df020d3ba66128d6311f13b9e5d78de503a9326e6128d6313c532765f78bed17d62f941c68c71193a26841608c870fea326c5274c6f80e2335c4644c6b853a31ac6c58c6e9dcb355409f88371185385e07d8e169dc7382448c4ee18a120f1264bcc850b0a048c2718c7103aa26845d68bb3176e321c6cd8b23192d3b7e57e86bd11853b766d189069db722cc63d4ed98962347c4f64ed39ac633dc7694ed78fbe133a76ac86b0d5a04d2769c92719da186a768cd0f120e368c6494dbb878236ec6494ecf9aaa2d3c2f681a09d9b26544124ecb853a1b6a64fcd95186e327a764cc250d32058447c4ec793063a22762c9cb027a30fc16b4ec39aae21c2760c1a514453afe6b18c2511f132c61d989049c770d1c71d8251033e0bcc013867b187e32c275ec4270f860cca6fbcdf712093aee1ed83549d73391c4604e379c721dac2528e371873365461c8c9e9d6f304c0d18e929d6b37d40054eb389c6362434e4df19be234aa758c28b1d5f32b456c4e7d96d239f2744cd63184a153c2638e889cff39fc5c38d8e9d5b30645f38be903463a4c1d38ad9065212744428ae31a0619a463d4eab8c4a0b3a71ec4ab1c7a0ea2754c3db017d3a9e685896d0d9d3a961fa829d05fd3a8e67f8ae09d4313a423c866b119e31ba6b5cd6b04953a7e4418a169d3b1f6408d4e9b845e26541358de50bd62ebc16b4e998572194274bc30100122e32749cc251d253a566228c490ca13a4e6b188f89ceb01bc73a4e7f882228f473f83089bf31abc6fc4c3b9876365464f4e919ae62b82747c58f03d939d66088d0f0d2a173c73a80509c6f38dc16b4e8d9b061f82745c65d10a6099a744c55f1b861a62743c91910521672742c0b7090231ac36d4e83882228f456183089bf335343a88df89d031ed46954e7f9586316427487eb119e11e273ecd95186e0ff273dcd8f0c9e134c1d184a518b60d1a73cc5631cef141c606814a9c1316d47044e0783b6381a71cce390035366614b8d989c7738ec15e4d959b2a1afa73acdc50591397e72f8948993328f45618308994730dc6514dd1845e18f426083ad101e224421785611ba2388417d87b10bee17ac16b8dbd19163262732ce65151539ce16b8e718bd61ec2737c3b30bc9))) (q (q (ReplayFast.packedGroup 6 0x35bc2cf4e439ad2196a7abcd690fa93c766c0883898ff2dac47d4ef39aaa26da79dcaf31171320e59188f29e0f35542ad4e219aaa197a638cd55034138ce6b686889c0735b44ea4c819ada1fea6f2cd11010531e66c080509e0735540ec4ef199ee3bc26e8cc2d1af2267275dcb230a6e34d423781a31d6e22dc75d83a69e5b30947964c39985e35ec3f94d899ac6362264dcc1f193538de5aa8dfc9e3f2d7c78f4f0b9aba3c2a749cd351d253b266b18ec89747357c5d14dff96aa37fa63dcd5d18f531de6b18c769c4735cc7114ed99b0a3b626e7cd591bad32e66638cb89bd733e46f54c6f9b0a31ba784cd591e1130ee6b9890d19b6169a5a1cd811685379e5ae8de69b6b30946da4eed9696161c7764edb98363b6a599cd351d6d3a6e74d8428992f35cc5b08b650756330c2d34f41984a34d47964f499b020d4a71fc175136a24ea64ec5090cc93bc66b1806b0526186a6decd5f10ed2eee6af84f69c2f385c3d88919045e17ac31e8bbb1b7a3bc44148275028e167464e84ab1c7e07526e0cd0f1aba09cc6e04f479632097c0398cbd1e8e3d2476a88d105d621147a08c97163205bc5998af5163205bc61d8af502de373c71c84a5084a197426e87531c6e1dac31e8c391ba22464414859d0956059c03686470e3e3c0c63c84e313720ea45a58dfc9ba301fc15385eb1ba21ec46f2827307522d2c6fe4dcf94962a543ec893b11be02ec2428dd100fe1c7c1d48b4b1bf930ee0ea8bbb18762a543ec893b11be02ec24285eb00fe1ec438f8dcf07522d2c6fe4b33966632043d88e0303aa38cc6ec86491c721294212865d09ba1d4c57480bb054e237c03f893b0fb22a545258e370c7a31c45d58541149e29bc2fb8e2107522d2c6fe4e33845e2ed45dc85eb0c7a36f471981471e0d325e62d83469e8337647a08f3d14ba3d4465e825f1daa35dc574803f192e2ccc3248c4103aa320c5f68bef185a30bc6188919149e3cec53783ad0bee203c779889105f610bc33181a500da288c0b38c7f0956051c2ce8f1d1e0e20a416b8c910c7a2f0c5df813d1eae1fb403f875307d213743d6865d1306185454e8e430a65320e6ec8f41197a097c76a8d7714ba3d4464b8b33007e320462081d50f62192458c816f15d20d1c64181471c6632a431e4c839e3a0b5c2f58ca90c7a26544128c711756293c53785f71c42320c6ec81d50c922ba45d58a4f14de17dc7108c1319021ec416b85eb0176237c49d87d9152a292c2c88ca3191e138c3ee8a9f0c3e03846e48dd903aa19245748bab149e29bc2fb8e2117822ef46098c810f620b5c2f58c8f09c61f7454f861f01c234dc73e83a3094a109432e84dd0ea60a9c03f854107523cbc6f78ebf001614241ad8e949b9302dc36d8e7d12320e8c41484a5120210943cc8dc90cba14cc26e8753054e01fc4c18ec71d1211746354c838f5a0fa4153807f0a820ea45a58dfc9c072eec61d8e029ca3313c4ae4c3b98761dac62d8e5098e331c417d866300da059c255859d10522462744cc251d113bc648c8c7f10523bc442d4c819902320c7388ddd028e07547838d96992f00fc586816f192e329c7048f43163205bc5f2834712323be47718b1917ca0d1c01f8d3f161a307c7a6803f17a20cec4188f4b188e310c2fc4f4d8f5a0e1c49d87d91e9a2bd42428ab109ba197421284a51cfa0e8a7a6c07f0c8e3d3454a8a4b0b22328c64586da9e9b02dc69b87291e5a30fc7a64ef9904a14e477c88290b3a12ac0b3806d187e327c5a58f5500fe0a9c7628753132a137407d865d13d2109407084a50c3e0e8c54f8f451b32379413983a8993f382477c8b1917ca0d1c64f82d716322f941a38be117c61c7c3238f61194e2ba45278c9104ea29bc2fb8539094a0e8c7a28e211bfa0ea27b0c4250cba13743a987ed027a26546e78dfd0751327e03f82a70ea6137432e8425094a327c1d14c978582325c3ee8a9f0c3e03844f48f611e823d6403f8f63185a30bc6198f5f1ea60a9c54e83e90c3a1eb42848bd3092200ec0a585f9184e35944528d449ec73d6403f8b19068e3d8c153875309ba197421284a51cfa0e8a7b1c5eb187e0b5a7b0c7b101f624627afc919045e17ac31e8bbb05ae20a40ea8c870b3a17dc2558e3f1de53d6638f8f59195218f2744ce891e5a31ac1e0823702ca25fc4624f5d95b23d6e1d987ee9eb32c341608c971eb226e403681670956167441489189eb30ea45a58dfc9eaf3d0c7624f558e3e191c1d48f03137231e427181d51dfa26546e74f539e82140419d807f0f5a0fa41534f51927e2d347694f4f906239da741c53312761e643ec4ca39d06328a7a6cbe117c60f040b286911882340a7a5cc1f1ac62f4469f8d5514760abc43285af15b61db417289e7040a135c68e88f89e93331c581800d19713d1e0828111026938163b98d0307b62212599c25f197a1c042df8a2b16661e843808afb169e230a575cd6d0249376635d82df099637645758ae71c0937666ec8f029d83203c448842f1d813d1661d81d4987330e416b4f43804e3d06179819f1e7f094479ec0d71cfa0e8a79dce3b0d662462704ce091231325e091838d091a051c64b4f398746129270bc9191c2e3252773cb69186e0d5c0488ee70b860ff279bc7391c17027c650c5d3195715f4771c6e715eb2bd42238ee29c7705ec653cc5b194e) (ReplayFast.packedGroup 6 0x2ce46ae8aa0a1a32ce46ae8620a19f33dc6b18256a19b33dc6b1861a9ae335c461885aca197358c6128594a193358c61289e2a18f358412a50c59af630bc34050c39af630bc24450c19a1e35744834df39aba37ca6f4cd5d1a1e37a285fcd5d1a1e0b2285ecd5d1a1e168a6dfcc231aaa36fa85dcd79185a09c285ccd79185a060a85bcc2d1af21eea585cd711616296a683cb070a12176468350b580d214744be87211f91309e583886507e6341a65bcb0b196d35266b28c271a91350e6b28c271a85351e6b28c271a8d42ce5a487c303321f4a858cb49143a154c3e950af969218c432c87d2a15b2d244d787d2a1572d2414287d2a1533384312814d0475429e670863112be08ea6f2cb6b0a1218ec6f250a596d621943d78de4a1472dac0bc8de49c7724640f88e3b0d661dd2703c9191c0e07c2793c9191c763c9a6ccc3a91b32038430f4e4983aa392434e4eb39d660752760cec103a942860ea82fb0719427e0ea84e30b094276160880d0d0a140a644c2c1101a1fd46444ee785821a140a34e5d8612120405b87eb1cba3b9c095858a9dcf21fc7734ef7861221bc77383930ddd3a9675283089d3b0c241c9831c9b2b0ff401f883f11ed3ce61fe83471b2a3ce26e9c3fd007e36543b54e139c260ff270cce1907f9382e1a385331c16292c0314e39868e00fc71c84a4974f2e9c1a34f379e6e0cbc1a34ca199420a340ba4f3f82ea3cfc6e94cab84ce3a746554e0985ae209477b8e089c6b0b5c71a813ca1371a74091875ea13300c434e4e5f9cbe1202765cecb016d3cf679e86150a65425e3cc8532a12b1eb455880ba9dc73b8c1c387ac9cc301fc7308af4a12700fc269876aa12300fc49688f6968f1f0c3178b469e771f0c53e8f3a99731f0c26a8cb8a11f1f0c222508d8f862a3a845c7c31125337631283cd19b94226312810f1971421e3128022a10b189453f50838c4a1cca840c625010141fe31282a2a0fb18941314e8182ca3a02607c16509d6303a83dc1650de541e60b2867ca0ef14240968c0e95e714245048af29a0714244048d02a0eb142401d50738a120d6a838c509091541be2848490a0db0ecc35c8af2a0d70ecc0688d02a0d30ecc144506787662072832c3b30189418e06d82e91971418606d8a50a0bf036c382505d81b6094a5c6ca1d12222e3282dca1d114e3d9282cca1d13162d1a82bca1d14d5415650e816ca0a728743815051943a0ce2827c5af10c2303a826c5af0f1a3e5a825c5af08a62bca824c5af039a340a823c5af139941161ed83551f2d410e1ed883315e541061ed8568a07f0f6c0e1503d87b603ba81dc3db0e9d40e61ed851aa06f0f6c24150358dbe18dc7b24c838dbe0e7c6414b1f8dbe0a0c58f50338dbe0d6479d50318dbe22aa817c6df145140b636f8390a0571b7c4ba50298dbe1b92813c6df0881409636f8812a0471b7c29f50218c62004c66e4af18c621b745784f1f8c6225c478f501f8c6224bc65c501d8c622b1a80dc631103140663188722a02f18c44ff5015901a12342815013901a28e46444dd9949e1c0420481869e37293c3808f1b1bb134ae4328a031a55404643285e1181d2fc643282bb17e1403e43286f91a05403643288b0a017219425b500990ca1c526f5c7811bd5401e0788b8ca00b07ac5c65003868a3d92800c9911ec93ffe0ff8cdc9ffb0cf466e4ffb84c22d1a7fcc52b168d3fde1e88c829feb261c6414ff382b63c7a7f8c5131e3d3fbe4438f1e9fdb182c78f4feb8c523c7a7f4c9ab163d3f9e0cb8b1e9fcb210465c4fe380e632e27f0c44b1a553f7e4a68c0e9fbb29e47cb4fdb839e2fc27ecc9df17e13f5e0458af29fab1a446814fd394f61f1a7e8c8df01753f3e48e859c9f9b048c1c64fcb891a051a6ccca9f1b3131a62a18c689f932684634c45518d13ac66c88d8e9deb355437e849d001e166a6f8cd731be205ca78ccf191de939d66ae8e749d8f35f47634daf982636ba74fcd591d3d3ade6ac8d291a3e3ac475b4df99ad22dac6288df89dab356476a4edf9aaa3b7a596cd5516593bae6c08eea9f8f35f454e4ea79ab23a9a751cd731d453f166ba84ec9f8735d44314fc19aea178a7dfcd7300093ef66c08a769f7736043c54fb99b021c927dbcd81081d3ed66be836e9f6735b42724fb19ada21727d7cd6d12893eb66ac8a2a9f5735542cd4fa99aaa279a7d3cd550d3d3e966aa88fe9f4735bc4f54fa19afe1b327cfcd6f0c4d3e766b784349f3735dc2a64f999aee09ea7cbcb23116d3e566aa88c29abf357c2f74f939ab221aa7c8cd850ac93e3e6b9852e9f1b34fc1024f8b9ae622827c4cd7302e53e1e6b9833e9f0b35f44624f839ab211927c0cd5901393dfe6be855e9efb35f454e4f7b9aea24d27bccd7507b93dde6ba85c89eeb35d408a4f739ad210727b8cd6915153dbe6b482489edb35a402d4f6b9ab21b3a7b4cd690c192bce57984c89ecf36145524f6596da1eaa5ffcbff019535166af81809ea735fc1524f5f9b0a1a8a619cd8501d13d8e6be8ab49eb3356409a4f619ab20c127a2cd7d042d3b166be85d69eab35f41f64c9f9ae60792645cd8506e53d2e6c287449e9b35a404d4ef99ad2118a7a1cd69050d329e67088e89bbb35b424a4e719b02041a635cd810b813a266c389689cfb35f43ab4dc99afa00aa647cd6f0589328e6aa828e9953)) (q (ReplayFast.packedGroup 6 0x46fe0e88f08a36b29745ac8afd236a435a8decf811e0f34a46194b418f2e39c2710ce2116823c1a8ddcb811c1946e63468cbb160a3faa8dbcb851bd546d666a8feaa3673a948d7d1af1b2546c67248b0d22a93b2e7428ecb235f2e1c6c851ad960a28fc7f551ab969a24fc86a51a99b2236328d3cb810f2e38328d2c13f1c4131a66ec8ae915da2bbc63451a3801a44f28d0ccbd2335467e8508e871c3946765a7813f1de5466e2cb8fe2a207332c8815199a1f62b6c7d251979f5a41fc4465195853642f28c9cbe917ce403a8c8cf010c9d463e69d90bca31b1e845a78ff910ce31c28c5cac11a89462636a8fa4a30f1574865518597c62f84681510fa02a443c6444e05937a42f276bcb511dad376e5898b191c9232125d9c3f1219d2ffe66583b305662ffa5d7cbaf1766376c8074bfd9c2a36645d78bb31bb634e44598f291da2324c5fe8e04a22730cc6fb8f48a3073f348c18bb11b3a405484d8a0d2225460e84f8eb320262f7c5068c84a3032da462d8f38a2ff1a547de4eff91ae3bfa884c273133e405478d517d9cc23c3437f8ba7084a385c7178e2a971b2bec5688b2ca0c33a447df9061095e0d748128b0aa0c33a447df84af1f3145ee65690f0a2f339246424e238b76260c16a8f6f1c4621b472b4cb5a13e3acc5ef8c8495eb32d457a51778e3206b44cf8d39182245cc1b69176a2bb2ed47398c8d1c1245748a28bb91bc632447998bb122f2373470a517995f639cc84f9179213e2bec739917b213e447c57d8cc719ee2c3422b8cbf1d6641843cd8a9720a63c7c86a811f026241645cd8b8ca0c311bc65f84570cd230446ae8afb198e33dc7ca8ca3138215cc3f3886721aa058c199851f111a418465c8b47203a3c7c83f8b71173642cc3a38acf21be240c3bd9163202634e44cf8de10a6e45841da8d671d5245f48848e970d0e400a8bed02119c6381c1b68d5f1b06400a8bdcc8517be3acc266893f027e43541998efb1f2945e68bc8afb099a24fc09f90d522ce0cca8bcceb317be321422b8dcd1b3233ac86b8333211645a28bbcc7b1a2a0ed48bacea91b7945ce60886691a72267c8608e6b18f944d68509134a2d741fc7ac8cdd076245aa8b8cceb21a145be8af8c7aa2db3c3465581371cc145ae1f190e0a2d33bec86887e71f29459e77d8f94a2cb220c1218e3f1cc1458e6768f58a2c3378429b915fa0860ed28aecd9d1b9a3854620909ea2b73e543f3915999d643428abc1c921a145568508dd4a2a738bc7e8909522a244f471f51519c5e3f4484a800d1c7d45268509148a29f30448a6cd3b1bd1452e759909f161a32128a4cc892282404a8a3cc151a763702773cfcb157e42645868ee6a28b2ba45769143953242d28a0cb0d1c913cde7878f371e1a3f4470b513f951a1c5c78e513d9606330c7f1513b90062c1422c4ea18ad63a8289bcb691ba544e67df8ea3095e2c2a58dcfcd1d3b373470a4bb1975a3cd45d88ae915da42d2875cd0917be31f487591329ef721b47bd4fd397162e247e98e9d18ae316472f4ed7951a3b5a893d127157e2c6c58c8b13227244dc5d85139a1422c645899134a26f405484e8bdf213144866a8807d0b763e2288dcb6716c2446c84a5135a02632245ef8e48a23f2c6c58c911f226a2c4c5ef8c8517ce2c6c84f911f224144d65d88eb2a26734247b55129a252364a643cb13190a449c58d8b19213237546438bb11c6a392431e8e1ea263449c58c9099202640547248c87224b387471a9124964b449c58c8b13164a1dfc6dc8e69001e23047d38c93179a2f4436a909917e23224897cbd717b231f2896cb8b171244ae7658e85225331546c84bb1976e448288ad1151c913c6e78d8bb10e021c840c34bb197562ec464851279e4e216c7608e1d1dfb3bf4892c63d1d0d448e27085371f4a32bc63e51219bc6365a88fcd9d16322c4c7e691132135447669990c0a1d728c4875511b83162d144d251199a66304414d8291222f43046cf8ee8a22b4284889cbdf1ba944468888b1b16322c4c8508e4917d22f9c5ef8f331baa378a888cb1b16263674642910f97c62f846f18f32a21b216c58c90991f962c6c78d8dd91b3a365c7244e659ad2343c7324db3964234fc6d94e6d9aba343c7364da79ac630946d34ed38c9635545ac8ed31d7a230a768cc1b1aba3b4273acd811ce93ab66ae8d331d593f26034851d12fa293c2048fc898d301a428e897d0e020134634510b99ee358c1f8861a9daf36045c08ed6a213332c31287910e55441e66580db12d61caa882cccb143a18143954f8d964216bc1728f8ca2070f6c24c8bfea203332c36f80550e5531fe66486310ede31fa87fcccb0c62105c3954d41971e21942778d40994f21943b08ca6a1fb21944008bfea1f72c84432892b1f1943e666481df18fd43de5c780af1a8143d610e8ca6a1e72c8441e8f8ca1e32c840858f8ca1df2c842688f8c9baf35643de85371bad371e60d8d5d1a762f4c6878d550e3e149449c8dc7059137ee59c8b531bf543b65ec8d5706153b0e5ec8ec2a1d72f646ab813aa1d3360c0d54c299ace30a40db50e79672357421850e5967235743cf50e39ace254a870cd6501ed35ae5b38d6aa1bf2d846bc8396a1bb35ec5b1853aa1b735e461686449613355c5848912a1b3355c5848820a1af33dc6b1806aa1ab33dc6b1842aa1a7) (ReplayFast.packedGroup 6 0x43f65ea8c13184a343c334926b24d21dfa665cccb21f9488e62792229afb2f5441889831af949d609b829520853a7674e9254a4e749cc7718e091ce649d454c8afb175a456c2668da0a4eb498c4cf8669182231ec7348c110cd2385c5dc8bb51fb234fc5ea8d0f133e31ec934877ea4e739cc5dc8c8d176a32449258c4124dd49c66ef9254a4df3674936ce9d213d39e660890db933e19a463d526b933e31ea6d0cddf1d65498e6e68d989f9b0eac7f152699892310c8085265996639cc93292691b9a38547e692631ce636849358da11666002c7398bb9176a436c73c8b3315b232b469a8afd1c2e490c5d38a990a6e32fc9368a9906ee2f047038c7d1e5e342c0b49211194149b60d1846f1666002c8398c131d2939e66208d02a1b73684599800b1ce637345dc8bb51b323ab46208d02a4d72ccc0058bb9176a49ac921917d16660e9c81f8ad91eb632b43b6900d001641bc0d18d351b9a2bf45ef8ee3153214dc0c28ebb1d5a32fc74f8dcf18fa48d46cc8a851a2a2ff47038f2f02d2407c6b28c4718ae316486d8e79218949ae6208d02a4d32f7c92a92411c293e76536911c9f932a647e4525b9a16090c7b552118756407a6d9c8751b6536867398afd161e385c9218ba71c12115c6d08e0908ae2bf45878b4f1ce632345dc9211169e45747048e731b9a38546468bb924b6492c6ce8c41213d496e6e68d9908ae2d3c5da8f331922496c92e91771c0d36868be8b4f1ce632345dc9211188237346cc8c1114da38545a78c8d17722ed484f8d9d24963244237866922c245b46d088751c0e3e5475e925ca423456c54c8fc90bda07247ca921122b1456e5a7915b138202c47ca917124233c54032525d99c6442a92dccbf15fa2d3c199851f1df632e480e8f1f19460eac5cb88cb21bd2ff61bb8dbc9d5b2eb44cf8eac9ee305bc7f190d31aca35fc7b8515b95f633ac5a790cd0666422c77d915aa4c325b442792609b4329b46088c7b076a386c1b68e94a41f267c60885370cd2483c6e7525999864962933c2fd04d238ca932ccb31ce6491c9328dcd1c2a3f349318e731b9a38547718bd30daa305470b9243191a2f7c5dc8bb524ce39cc6e68e1516be3b8c5e986d5182a385c9218ba706763ea46d08bfd15b6003c7048b39169633ac6568c41175e2a646eb8cbf1602220c121917d19420eac65c901f21120ccc0b4915921a6088c058847f0dc63fec92d90cea4cf310484f8d9d24963ccc64887bd24923e9456d81f51b6e40346d68b331c12499c92e8c150daa1ef47d2800f195a37349278d99249214dc5808cbf24862e9c9088333211632e479783ab1c0e32846988d0b224548466758b4b160232fc86690cf04ee33ac5a58d7724862e9c92c8ca11a16065463e8e0b1a62381c4e98f2f13024144812902f242201743848cb702ee17a40e58f4d1f8640d44b08f9ca4cf45f4292896d24c149965ef925524823852931d013202a2ec484f5261988e310c62b90db0bf1497e1839042a4bb305436a87bd1f4a1dcc75485371ac20fc47038d3106ee48dc891525b972a42b292cc3ab203e05a46fe5257a13a2ec489a5255990a3f3484f8dd51761494e86692518f06433a927c7bd182a34e4794524d982a337c6758dc11c79492e8a28de2a4931ef46eb8caf1f4932ce7398cb2a48f2ee45da8e73191a49149238d9d161e37346ec8e1519222eb484f52479ce632349228bdf1baa3f349208e14a48b451478d52439bbe447a771c6ff084a38bc77190951e1a385c5d3911f1c2a39cc6e652419ce637326e8c04b1a52342c6e890f69b670bf4638513d801a44f26becd7d110634246d9523f9d1648f643a8c70a47715cc6385239967205bc7fc822321a1368660f86d5166636847d452379a2a36f291acd3516663abc7535233916642fa6ddcc1f1e820d346dd5231987609a4585522f96963c663718f18a45b33c45ab847f21a5482e696920aa45733c4868522996ae02d4869522791663b6c2e28fa4a44b283c7ac521f984234cc2e7921f1e59488e0b585cf1e9148862ba841f1ce1487e75a8f48a43b43ec195521b99a633447fc521990ea1e5c640521799da433290ac80319823c7a6d1cda32181484e6bb9162a423083446b8e96a41f39ac63d4ba199ee1e8452e8ef31382219c5d051299d4a0dfc2e59128a41b2d4c6758ef0a4170a4477451af9d4a1b0c32991aea39738bc8e58fd0a4133b847d25207995a44ca902d045074d480e7c684f0a40336b487951ff90ea3bca8fec6f1170a2aac8fe4ddd85ba37728feccfb1bd547ee5c0868d23eb33ec8fa51f99b5614828efd1df1bd9474658291d099b32c145a68b5f14ba1a345c28feb19b233547fc8131219947de8ac80b1219947d63a68dea9b4f369c7bf51eba3d63a928f9cfd11ade231c74588751c4147c67478f8d1a3a3cb28f7cb7d027238328f6cc131e5947ae22e854f235d47a686691e793823e528f2caff0532328a783cf071ed5478e7238f6e974343346698ff8973f2e7c5d08ff4a3c334cc79651df9e5e38f28eecb4f23b704fc7ca51d9910644ca8ebc57507be46a28eac09503220d7c76551d3969a33b486b517f989e45fa8e8ccc110063faa8e7c5ed1dbd47362868e90a3973a2c2738e2aa39332ec8d651c785723eda8e2ce8f2195367e8658d9f23293d767ae8d5ea38732f48e0cb032335)))) (q (q (q (ReplayFast.packedGroup 6 0x4aee7398c412575455e5a58cf122ad462e67383a5231543b6876911ca5474304876c317217937166e290bc97772eec6de80b921d94aee95d8bdf190a427c9208e14a57732349328bb9176a49bc9258f3319224aec5da8bb9191a49bc9258c911e663b8c74e92431c2e4a8c5da8bb9191a49bc9258c9110b230547998cbd1dc63a745e192bd169a33b47a88333211637f295eceb31b9a38525e1d2630cd209cc5a68bd51dba34bc70383f11fce3acc6e68e14a547382495182730c8e2f0c5df926322fa4af46788bd510b2305465e9243174e40946788c15197a2f545d389d31e5e3cc42c9885713023b548118d77108a0f6463a8ca11c16360c7cc8adb0eda1b1c2c18fa91ef20cec3a18c60a04b381c1488d2d2416002c3b68ad91b5a3b847cc8f5b1f5232845fe8d6f0e8621141d58d1519563b54879847d0ce61fa46bc9025211a406c9188f42a57b3acc6e68e14a5473a745da8bb9191a49bc9258c9110b230547998ee317aa385c7d2800f1b724a8c9218e9d17aa305442c8fa503ea36b49058e07197a323493791451e5e260458f8c1517aa21647d281f51b5a482c7038f2f20a227146789243174e2b6c7cc8ca125423b5495e852519e22f5460a88591f4a003c7298adb24862cbc59592a51a3a34b487d8e0713a63cbc4c0816920a2408c812901b138a351476a8ccf16154a965958b2f0a4a33c45ea8c1510b23e940fa8dad001e394c56d8d3f24863ba41488e0713a63cbc4c0816920a2408c812901b138a351476a8ccf161646646929268a57b21148be52a3a4c619a488e52bba48a4aec9518e0915f62d3c65e8e170b7e47743cd8a9700ca414480f907f197a4a9c70383770522304c905800b20e64af45de8e94a57b4a9c70392bd1aca304c9218cf12542434c76a8fad1c0e35fc49b8d7713f6482c8be8e0b001621b495252bda232498a95dceb31b9a3852711c4191c454ae671e92b784e634cc79452b5867616ec2f98f0323f23df2959cd0f17a6305429286471e062b6c0078db91b82346493452b19eb23eb44fd8b08a55f34cc76e515fa2fa45b42a0915f22394ab600c90aea557310c6075167969e3cbc8688b090fce459c31952a999e2434c49b8ed4a54f339c2c98faca54b391c7b952a395f63b4c7598dcd1c293b4e09f893f1da53186861855d18c243227cccbd51a1a281c87d52a199e23cbc2c99051138a3eb2585cd77174e35e45038ca111a2382c585886d1f7e35947b75293a4e6382a7f3c9270b26465a939c52510da3c0c836800ea32f33b48cb90cca4cb49949398e73253949ce58d9273188239cc7718fe7182634d46468e1717722ed49218e9d24de2e9c6848bd5248a492c7998c910f7a216487e927923323e949318e071af220c42288a0715b6003c0fa89d319ca32846db8cad1b5a38a483d8cc318fa3dac7748f411d92355c6bb8d61108632dc8be83ab25253f9e7398ee31c12323470b8bb9176a490c74e926f174e34245ea9245249630547998c910f7a216492791991f4a498c6bc8a07001e32846568fe71d3a33ac646926f228a490c5a692a11a62381c1f889d31e5e26040b490511e2a408c58f888d24ba433c3c18b2b1a8a31d466784152036281c6508cc31f314a865038ca1198633ac6849243169a31f46ab87191c0e0fc44e98f2f130205a48288f152046406c20a888d1a8a31d492e90cf199e1e0c7cc5297a52e3e9294fcceb16963cbc789910aa53b2c349448dcd1762385484d8d9ca5372f4c19d8c92a5332f4c94a92979dc234d40058ee8a52b14946495209a412002a65bc5250dee3a246278c79135a311c4ae513992da0b547774b278ba22f247b64fe7998633ac646926f228a3a749218b4d19ee0eac7f38d311c0e0fc44e98f2f130205a478a9023204a2c7c80d901f111a2c9c92e8b2b1a8a31d46678b9d22723a5a7f3cceb1a1244cc63e8d771aae1c6470383f113a64a4e797898102d2408c80d8d45199e3a4258dce7324da2ec458d9014a4db49b48095273a4ca49cc9448e73161a2ec46ce909b1b9a3852939d265188239cc9398ee3191a2d3c70b8bb9176a490c9378e9d174e45149258d0917aa3ccc6488afb21fa498c9498e9d21fa498c57d8d0924862e9c6098d35169e3f9c6e68e151d662cc45978b2b196e43f49318afb17aa34246098d35169e43ec5038ca1198648440b48a971e5e2cb470382fd05220ddc6558ee9052a002c8398e94996f06743b68ee90522381c79789d319ca26040b4905120464094817879b1a8a2cb46669211203e328465b83e30cee3f14705819514ca3e0a7f3cafb1d3a2f54646926f228a490c6098fe721f61db477482911c0e3cbc4c09051163e1e6c8ee5293a2fa061493c8e071e5e274c672898102d241448118b1f20361e6c20a91dd106e2cbc5958b2d18ea35146b78ccf199a407c6b28f991f1a0abc6218784a1032dc45cd83210e8e438484090aca0f31c641bb927d20f23f5a948cbbf1f054a3e57e8b4f1f2a328c43388cb251b32fc6638b5f203a3c7c9088f1725172e6c86f5289961a39cc6d052878b0e00f4872528591964692941cbd508a2314c940cc0f21e549fe09b829515e549f638c8bfca4f7330c9084f99a04a35e45038ca10396124c7cc8b0b193d49e66098d3505221c6477492779d5e31f27f3cafb140e328466183ab242232e454b91dd1fcd) (ReplayFast.packedGroup 6 0x35dc6d4900b1fa23c3421290971cae234471f85bb1c4d45a623783771d293cc65a5816f1bf9459e5ea8c131dd21db46128f0f1fa6424441890fb1a4a49a26e1ccf11696447c70a8cbd1fa210947178dc322ce068c6f78c871e5e3cc45f0816920a23d64886879b2519459e786901d1fa633c45a58c13197a2b9c212916717d22f9c5ef9155249649146488afb08de45a47878fad1eb2355c4fd8a0f212e399c8485167a03a3f4c6788b4b182632f47178c8717c2443457d920122d23d626e1cfd11e1a3c3c58c901d1fa633c45a5911f1c2a32f457384251c5e38ac6e181a309ae210c6f78c871c923cbc5f18be11b3a05a4828910d2496405c3cd89c515f6328c6488fad1eb23e5480f8d6f15ae35dc43a90971d1621b47d78e4e9b8733c45a58b1915ce370c5f48be717be4554925924519222bec237916915f633c45a58c13197a2b9478684251f5a3d646ab89fb212e459c828879b1f2a21d474583152409370e6788b4b163210947178c8717c2443457d916915f633c45a58c13197a2b947868f0f084a3eb47ac8d7713f6425c8b3816920a2405c80f879b1f2a328c43a8d6f1d16393c4188ebf080e370c7be528d95f6328c1f1901e9ccf17cc902520197aa3c347878a0f108a424471f88311d7e34349004faf9062101c7e38e671f5d40766788b4b02de37f2902d2051d7d45a64e2867320a245a2727d09102222da487052a997aa2e2c5c488311d8e369c22e8e5e985f304c65e8ae71fa23c342128e2f17ca2fac5f68bef185e30c464a8c851c2a3a1c70e8e3d1c9245545a58cf12496491464892bb15f616fc3cd8a9700ca4a84828901f20fe37b46f792a91daa3eb46968e2b1aee27ec6ab915d212e393c7bd4f65a4862e9c6ef8c9498ef09cc5e98c151e51457656c8ee8a5772d3c57d813f0b7e3e528edcb4f15f6476a932d265257631048ae50ff95ca28346768cbb161a458c7d689fb108a283c58490ff0f4d368e5e985250e3e368c7815197969a33b48cb8fad0162271482890d0a527339c1d28faca57b455c828879b1696473a957c7a104be3f8c8afcca307c63d6294ecd05223943b669990eca2bb3b8c7398dcd1c2a427c6ce8b111772492c8ae924517a6305494e8bb5192211bc7998b01198e32ec5af8b131c2e457c3348273255e38246768a0d169a4af45a682730cd22f4c60a85251e06003c6dc8dc11a5e381c1f891971aae2b5c94952bda2fa4af45079163138a19cc3f4905319723c7c63b90cd0ee203348578f64a57b4af43348c1508de381c1b68d2f1b820ed470d8e94a2bf39cc6e68e15213e36745888bb924964574922929d176a32442378f33160232ec5898ee31b322d2c678915f1ce637346cc8cf11c2a427c6ce8b111772492c8ae9245176a3ccc5808c91253a385c5898ba71e6e32ec771901d011e4a34797816f130205a4828902b205a407c4e28d6b1aca2e646128bd3182a11bc2928fa915b607d46d68db51a3649a25ccd17d242232845cc8d57045a41547c94b9983462f4c60a846f17322f4c60a846f00160e9c77090451f5235ec6b78743195618e44b98e02973336d48648d1d1a3e2e6419d85bb1f521dcc56d90451b5204847c44b99986e39fc716528d834630542378e0706ee482c00590731d2940766e68d9919e22d2c60a846f1602331c65d8b5f16263b8c80e81a3182a11bc1bb920b001641cc74a501d9c0e3cbc4e9816920a2417c80e8f1f203e27146b28fad1eb22b5c6bb89031c1636948be8a0f139224dc94690df06062e6481086b72005457e7048a0d253e381c1b6837722be45f4956921121fe283c8b189c520a2414c8fb4f6582623c5a95eccbb169a28346768b01198e2d7c1f8925d232e0ccc28f888d1972407478f9211251a41fc86f830304463d645cc89c9126e4af43e185311ec94af635b9020a55b2d2c0b4851f23ed43fe5808cc7161e2d7c80e8f1f21be2e6487f9020a2bf2f4c60a85250c8e3c0c3b98e1b1d2941561ec8e0aa4bf2a9c92f4da597a61494323886d1f5236947b7515d9ce64a745da8c911e6637348128d9922ba33b46738e091c0e068c3348c1108de482c00590731d2945767398dcd176a3ccc8128d99169e1af45808cc715ca324494e8e1716262e9c65d8b5f22ba19a4608846f034634cc82a8bbf222d4576704915d22be3e5465189c110ce485c199851f168e32e478f8b7117364ab2912caaf1bd2320670090a2a2bf1e6c5e1905324b941563348c11169e1af45808cc719762d7c589905510ea219c8af8c81160232ec54b8065244a4a32640cca3251e232c3f48f5907c621147f28cb920b20f2c9458ff0a0ab41543348c11169e1af45808cbb16222d7c5898f950e761e6c54b8065205640b478f901f20fe35ac7d68f5913f6421406680c1141e08c474b8c8122bd41563348c11169e1af45808ae519762c345898bc31f2a21d48af928f0fd21e9c9585225a0fe4892640c15d190142166638903210a407480b905521be2e645cb8b9b19ba3c5c35b882f06064af449b89c920b54af68708f9b16de3d9a73fc56b1cfd40965a786bd1602331c65d8b5f19e24094797816920a2405c78f901f0f3627147ca928f1eb2219c48192bd1e2d40966788b4f0d7a2c045728cbb161a2f0c7ca87e721a226048289027138a4ac295ecb7121c12f0e65d8b0d0e760194813907f2561)) (q (ReplayFast.packedGroup 6 0x38d431e8e87223e3054292885917a6191c781800f1b7230b471e901d03ea36b456d8c251d8e346c9344ec79aee3c347878fd317162e2460a8e2f1b6a321c7cc8f2d1d9238fc08882eb21221ca47638e5c97333d644e290511bf942ae71590ab10b2387488f8bd3182a3c34787842507b2211450790971c7e2e6488f8bd31a1a281c7cc919915b609cc7d48e3d067640747e990909733376c0d18b9921223f4c80e92b8a1574a0c71e8d3304e63ca2607d2651fa23c3462d8ba6a50732f45a58cf11eb22714955d0511bf92e665e9833b1cce1dcc7d44dc3a402376c5f48be71b8548065f18be11b87492c6484c2d8cd243b2701ce0324ca3f447868b1318b62e9a617c6730fd23bec9474e038dfe10947178e350c7a32f46638ae715ca49947e88f0d1eca380c37f84251c5e38d431e8ae724ca3f447718c13185e343c6998c2d16323a1c70e9115248a2bec6e189a32402343c6098c2515ce38bc82e8c8717c62f845ea924b192219a487692690efd480671592011826309465e8bd517323f8c1d58e3f1a1a281c7cc90f30eda3ba42b792aa97332f545c58b891826309465e8f0d1e1e3f4c848883117321574148856f25062ff471f8d0d21e6310c60752019bb62fa45f381a324963ba4648800b08de19a48398e949b8710947178e350c7a3a1c70e8ae71b862bec5a7911f1c2a2e246998d0f1c5e38d431e8cbd198e2b9c7e88be317c22f549258c910cd248043348bd51a1e304c61290ed24d21dfa900ce2b24021e8412f92af1fc6328c7ca8cd119ce35943b883ab1ade083c33b83e306ea15cc3f388671ff237b46f78e3f1e122d248558a071aae40d43c28d83055e411c6af520195f62d3c88f8e1517162e245b08b63182638bc71a863d197a3f447868f0f1fa648042ae82910ade37bc673928317fa3d147ac8e3f212219cc6868efb197247cc6b28f4ea4032bec65e920117fa38fc75f8f990ed9370e6ed8be917ce492c648866908de068c6998c131d7e002c8398e94985f304c37f84251c5e38d431e8cbd15ce49947e88f0d1e1e3b8c6178ba716322e245c5911f1d0e385470e8e3d169633c46e18d1d1a6e34b46f68f2f02de05a48288fd30f36271488a924515f6407c6b2928d134642447bd8f4f1bb62fa45f381a324963244237905524221dc471f8e190b763f1c6bb83d92242425c73383f89f8f3e4c56b909704fe17cc733842d1f8d4a365738b19222a491465e8fd11e1a10947d68f591aae2b5c84b928d1ad6068c6bb9017197a2b9c7e88f0d1e1e38bc7158d6b17d22f9c5ef9155249649146488afb194611bc80f8f951ade21d47458315209a393a6e1c4251c5e38d431e8e871c3a447c71e8cf11c2a2c646098cbd15ce3f447868f0f1b863cc46b081a30aba135c4218def190e392479789d317c62f846ce816f130205a4828910d24963f4c811902d138a2bec648901f24b23c3478789a31fa642444188bd516ce2d8c21289832552260c4188bd517162e246bb88a31d8e369c63a872909263972954cf9315ae425c2a8886d2552369c7d78a811d16486477b52599c561dc461b8e189e6310947178e350c7a3a1c70e8dc319e22d2c6098cbd15ce3f44774876d1e6249645ef919322aa491457d89a3205e1e840b78fe321a2434c3f3820f18e140be2378c131dd20e9c678911f1c2a2d945b18cbd1e1a3c3c7e990911cce425c1ec902f18263ba4005907315ae45a46f6502f9f2611f44e28673205e414465c8fc50372434a798cc13084a38bc71a863d1d0e38746e18ee90eda33c45a58cbd15ce3f447988bdf2326455492289a3205648144e290511bf93cc667884251c5e38d431e8e871c3a3c346438be1221a268c79891669c073b3467b8ced169a380c5738be517d632147438e1d22aa39249228afb1da5380e5d38b1917123a1c70e9115248a192c57d8e031eb23eb44fd900319463e544e085730fce219c90b887502c60ccc28f888d204e40a48478cb9168e4a3458490e316e242bc8b58acf0d6e40d2801cb4d0e761e6c813905322162c22810cb4d23d31e8452e91e89c072d344e2867320a63bec8f44b99997a3ba4900876d17fa3e6471f505d9a66304c5f48be70346492c7748c911d03002c3348e6921d92ffe33481a31a66304c8768db915b23ba2941cbd517c2309422d88451c7e3434503928321e243cc72e8bff1a9e3a027a2c8cb19463d1482e80a297fb0eac64b8c31a0c601da616cd33182632f45738f0d0dfe10945d38be517d62fb45f78c2d186232546428e151d0e38748aa8e49248a492c95d8afb0b7e324454b8065203e19a483f8d65254e37b46f7915d1b723d6c737911d21da2efc8be8bfd2422345c68a8f8f1c7d41567e88f0d084a38bc7159055084a38bc7158fd11e1a35dc5cc90971c4e08243b690c908ba153c72e50559f262b5c84b8551173308b42f9904c9e9f2f5441890ef20de311c7a74f7b9ade231c91f5115a22a3672826cbe71cce413421689f70f9a3df47bd85bb1ae135ae6bb9017197a3c347878e2f190e2f848868afb1946407c7ca8d6f10ea3a2c7278bd51062101c87d879d1f8d48660549218a4b333c47178c8717c23e648868e3f15f64962815cb4b02de37f2902c46f18263ba40059073074e1db488f8e151fa23c347878fd32122399c84b8e271f262b5c8b48dec9ccf08b42f990449c4f) (ReplayFast.packedGroup 6 0x38bc94b8b331bde321c7978f9902d238fc80d8c96a5573b3492692ab255a013c7898ded1a621c6463e8d151a1249f41b68ddaa55b447c70a92ad253e406c6f68c971a621c64930525187e2494488552619c7e342c63e506d9bda34c48364f13a53e1e0c789506d910632b438c837718fa41b468492609e272d2c1f88f2f1e26433a65bc8830f7a305442c8bd30a4a3c0c0fa907b1c5236b456d8db71dc234d494c8dbb16663b244218c871a1243bc2288cb6a21b1ef42128e2f1bae321c69f91331a3649a2826ccc317f9419e73488c11f013cc67988afb169e3c3478784251c5e4a0c80b8e3f1fa6342c84892671ed616ec6e78d1f14ca14dc6438bd521e2419c737904c9e6338f4727cd39182219a4860920f1cd2321c4609132a09b395c7c35267833a38946d48f990a42376c5a78b6716c63c347878425212216ec8908e190dc6434c4c090511e2a40b43cd888d1ef63dfc7be8d87028a17cc8678e8b212e2704933501782de37f26b5c3e31fc53f1e4cf8d39240e483c6ed52119aee3c34212837d0b8e425c71f8a6524e7342c7c04fbf9d0e387488f8b6116ca3ffc4cf8bbf1c7a3efc69a8d0b1f0606741b38f991b5a2ccc6ed4fbf9c7e0eac66192831972335c3548fbea50749ec0b48dfca15733f472e5197a23e3854743902aa56b07cc61b8d94a05733ac6718e3d1bda483c38c8c871a1245ca63bce1d223e05bc63b818522662304734902b22c531de6ed920f1bf638f27f3c571212d481e5ea8831240d3ffe88f8e151d0e3c347878e2f1a6a3abc6438d0917aa43f493c92071c7a37b45038f2f1c7e05bc0b48cc31fa6407c61b81f31c31440661b8b691c31458e71e8c11206b19a486051f9966644cc6434eaf8a6e2ccc7578dcea40f342490390f0a3e72d3c71a863d1d0e447c3d0816f20423e5476687e721a238f46d2cead21fa321a713c6ff084a38bc8888ba717da2fbc799924b173238d431e50559c6a18f2925d24b15de378a888d1111c3a3a1c71a863c9c0749947e88f0d1c062c4c62d8ba6a56718f488f8e871c3a38f49598dc2973336745cc8b13161a3a1c5d38e1d17d63922607cb4b21a5380e7718e0317a6305437f84251c5e38d431e8ae724ca3f447868f651732303c62d8ba7223e3a1c70e8dc310b241542128e2f1c6a18f4743911f17a63f447868f0f256e38f47138f2f02de3f4c95c4e27884a38bc71a863d223e216470a8c151bda37bc1bb920b001641cc74a50559d9a33b45a6818920aa21642128e2f1c6a18f4743911f17a630547e88f0d1e1e35dc71383d9108a425c71f8da5169a33b442c8bd3182a47cc1f88f2f02de3c547e9888d2122433c19d85bb1b0e47e47d451f390b23a1c70e911f1c2a2f4c60a8ded1bfa05bc7e9909106763ea43b98adb1f32376c1b68e669b4b38f468782731e523e9468c926915b5389e6bb8b4d19da216488f84251c5e38d431e8e8716c22d945e98c15197a3f447868f0f1c56149432392b31f5238f456d800f1ca6389c4368da51eda359435782d51afe38fc869816f02d23f4c80d8e191a023efa713cfd11e1a3c3c71390911fa605bc6fd5055a0aa33b442c911f084a38bc71a863d1d0e2f4c60a8cbd1e1a149432392b31f5238f43b98adb001e394c8f9885917a630542928fa9001e394c56d8da90ee640f4323911f1c2a2d845b28f0d1e1e40d46f68f2f02de05a47e9901b2122388c2a88e3f1b4a359461d51f3a12e47cc7978ad720a227147c951f39b5240f47868f0f23e633b467b8cbd198e2ba48b1816f1302422c7e991011ffe340461b8e18a2c72d346768dfca3e738fc71190911fa605bc6fd50559c5641545a68ced10b23a1c70e911f1c2a2f4c60a8cbd1e1a3c3c212816f02d2414478a8fd3203627144469091192e3e4c19d8e3f1f5216ec56d8dab1f3214846ed91f31bda0fc456b90cf212e361c2f98fb4a0ab37f471e8d0f04e63ca47d28d1924d22b6a607cee31c06305437f84251c5e38d431e8cbd15ce49947e88f0d1eca303c7668ced169a41548b18b4d19da32f45738be517d62fb45f78c95190a492c70a8e87192238747248f51127e0ccc7f3908b1bda37f463b5163974e447c7438e151c3a370c42c916315ce3a1c70e8dc310b2447c70a8b19169a2f4c60a8f0d1e1e10946bb83d9108a283c84b8e3f256a2d346768cbd15ca4a7c8cb8b092156263295ace3d04e64ad4139885917a630546868a0723314ad66ed92b504e630546978f28a56b37b492e8a5d1fa64ad48485163a2c64a0c4e28e3d20a619a488590cd1bda35846978dc1076a386c74a50558dfe10947178e3524ca3f447868f65181e3b345a68ced1c0618f465e8ae71dc638ac62d8ba7223e3a1c70a8e1d1b864acc71e90550c8e21645e98c15253e465c6f68d5713f60ddc9399096a0ab458c85589c4a51b314403e8784a3e721645e98c1506763ea43b98e1b06ee0db474a503590b230541bb9034a3f347e47bf50358c8e2f4c4aa9272a57330dc763cb691c314aae9558504a56f305495b4b9997322e9c58c8e871c3a44525cccbe51c3e455263bce3d1a5e31da855d0511bf94ace42c92b2981f3b8c7018bd3182a1bfc2128e2f1c6a18f457392651fa2303c88f8e871c3a370c8558525084a38bc71a863d1d0e447c5e98c15197a21643238f03001e36e46168e3d169633c45cc84251c5e))) (q (q (ReplayFast.packedGroup 6 0x2e9c7868fd1177249949448e7324de32346e68e9d248a385469f8d0924022d3c7598fc724c6343c69c899f0cd230446f0877f1b7239a456c88c122e63dac38c8e07199634ac8f9917d1d4e1bdc8268c5d1e824364704504d986e329a8f9caff05322cb27e3cf0118b62e9c7868fd1251239cc6e68e151d662d3c9328aff176a2ee4937924b1e66323474e92011a1205bc3d08b2d23b63cbc14c84cd1c0e45f4704818524f1484673f87a11e02316c5d38f0d1fa22ee45da8b1b1ce649bc6468dcd2496491470a8f3325763aca788cb851ff14366266925ca02f34c480b4d759a6a3b22917cf95166e43327c3cd770dee3a4467e8ecaa36732642084eff88223bfc8d98e4a9dff083477f8d8c9ef71ef468490ef21f63b840ce8fab204f2f1463e505f803e46a2933cbc718f9405e38c8c7c985713348ce4f8f95b636a43b9903d1f1e30ac7c45283997a2c0c35e8fe310763faa798cd331bd1456e72a9265988249928ebcea11212475c2b3915aa4772d3c6358b43168a48ea8fcd1f91f79465e75089090e8e475c8adca8d16854ace67292b2a5330d3460a8def25313efe0b78dfea3f33ad486552b393a63c2a932cc5b24c94aae13b82e122f1449e266845722f1380e6858d59048639b26d9cb4f1b6548fe5a78d6f0ac648fa888c5870bd24392932d2651fa23c3437f84251c5e2e9c7019110977740dc7548bba9dc73d644fd8fac9c0749947e88f0d0dfe10947178e350c7a2e647018f651dc62e9c57384251c5e38d431e8e871c3a370c893911f1c2a2c645898fd125562b9c2128e2f1c6a18f47438e1d1b86449c88f8b6116c63f445a78afb256647e457d8b4f084a38bc71a863d1d0e3874893911f1aee3efc766915b0a8a465c79884251c5e3a1c70e91271aee465c57d8b4f223e38545c58b8916322b947868f0f133e2efc71e92831c7e342c80b8fd3212216ec9338f831a3e34c46f683f11e5e26040b4905120be3c5481190270f3622f44468f7b219e361c7bf879d201636a48908f871f12386472b8d65245e2df46ba901f194a4364666885f1e21456e2128e2f1c6a18f45a78afb1aee3efc7668e871c3a447c7868f0f22b638f469c8c11133e19a48608e69118248447e390911fa61e848f98ca319aa35aa8fcd1f9209a38fc6858bfd11963d142a28ecd1a6a304c6d28e3d1ffe002c3b68ad920e63e646568ddb034611bc29b8c7d17823a527ffcc13223e38545b08b631e5a3ba46c38def1d8a3cbc84582f497fb38bc71a863d1d0e38748938afb209a38fc1218f010c9e3c3478790911fa62ff466a8fe30ee230dc6ca4bfd9c5e38d431e8e871c3a449c685911f17fa2bec5a78e2f1c6a18f47438e1d224e3c3478792831c7e090c84890171fa52ff671e8d391822267c33490c122e61dfc29b8f99190d47e657d8b4f16c22d8c2128e2f1c6a18f47df8ecd23f22bec5a78e871c3a447c70a8f0d1e1e10944cf8bbf1c7a33ac8ad9283202e151471f8fd31a16424493385bb1f0634c46f683f11e5e414478a879b111a3dec8678d871efe1e746d4912116d238628fcd1f9223e38547438cdf19aa33ac6718bfd1c7a37b471f8c110cd2430438c8d0b20cd47e68fc85451e8947e62128e2f1c6a18f45a78afb1f7e3b347438e1d1e62447a959cafb15ce10947178e350c7a3a1c70e8dc3224e3c043278fd11e1a3c3c71592b323f2061457d911f1c2a10947178e350c7a3a1c6bb8fff1d9a15148158d77030a2d3c2128e2f1c6a18f47438e1d223e38545c58b891e1a3c3c63b8d391a7a34c471e8ded07e23cbc0b78f151fa6223484890cf1306361c6be8ddb0a6e373c460819d1c4a391c8058da90a42388c7bf8f851c7e131c2f984ff1fce397263bcd771e1a3c3c63b8fd3257147e68fc8e871c3a449c0c28afb16c22d947868f0f1ac634d47ff888312da38fc66192b506d6440466b8c9f05961aa47e98cb903e630dc70c510195f6447c5b08b631e1a3c3c8808c13169e1e840b789f118e23b143f38d8721a23cb47408e3ca2033f4c88052b599863c043278b19162629c40a492b5197147e6766854523f2220c4b690911c7e3f4c66192b51fc547e60c28b4f1c5e38d431e8e871c3a447c70a8b8b17122d845b28f0d1e1e465c8fc8d391a7a34c471e8ded07e23cbc0b781691e2a3f4c80d888d2122433c4c18d871afa376c29b8dcf118206747128e47201636a42908e231efe3e1471f84c709fe330c8558c9ea3f33c347878c771fa630dc76352b395ce38bc71a863d1d0e38746e18f0d1e1e4acc6bb888312da38fc8fc8cc315f62d3c5c48b6116ca331c66b8cd1193e0b2c4fa86a91d563f4c77d8cb92122328c7ca81f30e8e219c8569058a3f32bec7178f0d1e1e47cc7e99100a5672b9c7178e350c7a3a1c70e8dc3030a2bec5a7911f25661e848f98ca31f2a337c66a8d6f10ea3f8c7458d65026e3dbc2508e011d1e38948fc8ecd19d6458a959cf0d1e1e3f4c95c52aba48a30545e987bd10b24aac2128e2f1c6a18f47438e1d15ce370c42c87bd17a6305488f8e151e1a3c3c959852516963c0c56d800f1b6e40346568db9221a35dc441896d1c7e330c64b8cb71d9a4934789906c992f2d845b290911fa605bc1658c9f19ae37f2955cfa5249e38ac3b98adb001e38f47548cad1b722d2c8868d77255630545e98fa503ea36b456d911f1c2a) (ReplayFast.packedGroup 6 0x42246f68ccd19aa351277bcb191fa23c3437f84251c5e38d431e8e871c3a39246438e0b20262b9c5cc9201223e3d949328e2b1dee35f42128e2f1c562d3c6848fd11e1a3c3c88f8e151fa62d9c5b0863d160648f47459091026e0614684911f1c2a3c342128d3524f2304c14a8ded13a63cbc4c081692046336471f8ea711820d9c6d68ee91ac20f5c5798d5714ca31d40e59096a1233b348488eff1fa23c3478783c3186e386277fd21f081a414479791711bda356c7f34d7d9afa38f2727d26d1fa23c3462d8ba6a033165c5b38b611606406472a89a49e332d3c7868f0f1e3230dc70c4d7d830a2d845b28b031c5e35f471f800d198632e43548c3b1aee393a7f3cd310e3246ca90fc7c5170630dc70c4e5f9606407c0b48dfaa1232c0c91e8e8b026e06146848bd5247e397471f896d05aa281c7b78f8d0941397666c81691bf53bde5738fd11e1a1bfc2128e2f1c6a18f45cc92011c563a1c88f92651eca2a5c77b8e3d19b238bc7158fd11c7e35f60c2896d1c9d3bde3cd9051030a18f488f8e151e5e37b477b8dfb1d993bde68492789c1732f47e886ff084a38bc71a863d1d0e3f4c88f8b8b17122d9c5b08b1924ca2c0c7058ef70dfe10949328b03247a3a2c65e8f0d1c5e38d47b28f0f1afa2d3c65e8b031cba407c0b4916c9afb38f46be864b13463b348488e5d1546397c8448b81035229d42a34d7d8dfe10949328b03169e32f47868e2f1c6a2b947b28f0f194635bc4dd81a9212235f480f851f0fd21e9c72f8ecd19da4ac277bce2b0532165c8448a751caa446a958d25d2561397e62b8e5f1dee2a04621921e9cbb3c3478783c3186e3862726cf2f256135f67868f0f078630dc70c4e0b997a2c0c7e88f0d1e1e2a5c80f83c3186e3862860c37f0b963a5a8b6ccf11bf949b65da8bb91da6492c799926d1ce6385c573924519223c049328bc51c12490c5d3916d24c634e44cf86691822430473488c11c1645f46be859716061e6c54b9053203e335463b8e4c9afb46e47598dcd1c29363e4dd8ef2a1071cec3cd90531de23a5a6e5cc1121813c662cb8b0317063c62901cbd51a12281c9018dca966f2cdc6d04e0b9c1646e47598dcd1c29382e54b8cd91d4e328266ccb03001a330c80f516d9d7a3acc6e68e14a367061493a89b318f948f65a7812724792f1674e8c131a6a342469f9243174e3cdc5818bc5169e490c5d38b03236645b48be859719b247cc7598dcd1c2946ce74e8c131a12490c8d98e0706ee49e4148920b177a002c8398e94978b498c687899f0cd245cc88c90c114ca2f145e4877f076a36e47348e0b199636c481f8ad911823f847a08ee92266226462e88431aee413461b8c471ae6380c7168af5187226ec2cb8f2b195636cc134806521063d0a66cc79b152e414480f8cd51c6d45b674e8d35169e34249218b0315d22b9c6b4818524f2381c67289d31e5e26048289023163e1e6c42b8b2b165a35146b78127199a45b47f28d65001a328457a8ea71d733ae47b751b395d22b9c797898120a22c7c3cd91daa40f220c90351b9899a476a63bcb4f127e484626690cc9d7b33ac5a7893f099a433475e91da9da739cc937526d9ce649b4573915b248a3b4c70a8e731b993b4e5da8bb922b6492c6488e73248632f49328b031d664aec2df8ed3152e0194704901f20fe165c953917d1c0e484493185412231376e2cb8cb89fff49a43bf4ffb969e328c7ca83a10fce3fec78a90d0a4234aec3cd905119e238da8adce7324dd3c067808c5b174e3c347e8915b242239cc6e68e15213e31647808c5b174e3c347e88bb5177236749258c911e662f7c7398dcd1c2a495464692651cfe3ffc6ed924518ee38245a685371cfe0b2c52e870d17be373470a9255197e3c0462d8ba72372331c5828e7f16be1ef460a8537059611bc65f8bdf1e02316c5d38ceb236633645948d8f1b0e466c8be8d7d1a3a34946908d0b1942003472e8c0d1fce12b462b8efe9fcf3e9c0078dab195a375c74f8dd11f0d35f673f816f1afa34c47978e069afb1ef429b8c7d118235f47708fe69b1f39fc52e8d89219e36440988f111b1d336673f8a5d241a336475851b99b3245dc90791731c0e35dc68583f124ba338c65090cf165200347488ea3199e363c6c88b9d006639127ffce7f14ba2f7c7808c5b174e3c347e88e731b9a385492a8bb5177236749258f3324ca32345919013238645f47ff8d9920ba38246768b4d230646e47788eb0a423484460a8f0118b62e9c7868fd11cfe05bc9448fc71ce649bc6468e9d1a7e48045e888590f7a493c7d2926315b6003c6568bfd1a3649a295cc537182a019c2378d39249e19a46e08c01076a386c8228c670ca139763de8fa524d22b6a7f3c4ad1f4d35f68d98c571dfd31de3de853724ca34d45998ad9195a31f4685913d194140ae8be8a85086643126edccbf24ca2c147868fd1169e44f47f1919b194245f40c28f4508ae48d47044f458f422c147a24fff82de2d2c6788dfc9b4b1e8465f8b050d7a2d3c7f18f459fd623d46514bfd9a1231f438c8f2f1c0d436668492791e5e381a7e3ca5d02de484460a8f0118b62e9c7868fd117722ed49329289163639cc9378c8d1b9a3a749258e1524022f447998eb310b2470c7a8917d1c12191c95b8fa524c607d47978dad2416381a908ce7f14ba1e849088f0118b6)) (q (ReplayFast.packedGroup 6 0x1ef431e816f17ca2f446848ba71f4a447c0078e871c2a32b471e90171e5e37b286cc6ff084a38bc71a863d1c2e2e645739245169e3d947399265160649b425987a11caa43649328e550dfe10947178e350c7a385c5cc8ae7248a35f45f68f651ce649b40c28c951a7230443348c7b1cd223047539152992b39547e88b0302de1e8437f84251c5e3254581816f0f421bfc2128be51a122e9c88f8e871c2a38f4797923d1bda44047454c95990e2e9c64a8e151d0e38f4797923d22a637b47458d0b2201436671582990b2e47cc88d8fe3174e32fc5f28c851d0e387472451019a621c641bb91b2a26337b470a4d7d9c2e3d9457386ff084a38bc71a863d17322fb49368d7d18b62e9c88f8c8722621bfc2128e2f1ce649948e18e2b17a234fc71a863d1d0e40748808e3c96832e045a88b409afb3d947398fd10dfe10947178e350c7a2e6457387a1248a35f486c8f651ce63f4457386ff084a38bc71a863d17322fb4787926516061e847808be5174e447c8988cbd2386468c7158e3f247a3f8c74583c3169e18f452e87a123ce04dc65e8fe31aca343470a8e871a7e2eac12f864f18264ad471e8d0f0a8219a46168d330efe0ed47008e69206e49d42508d57223237b46658ec319ce3f8432b8f931f5a35447b780b3154636528f3cecd0c96479c90b50d9990a3a1c70e91492576392295acb4f02de45b270bce171e1a3f4495a8b1b176a2ee4944915b249632447398e9d248649b493290d91c1236ec90492629b7705bc6fd4da1927e368286ccc1f21b236ec8be4e179e1a3f44944915b15ce49147398e9d256a2c6c6849243176a2ee49258c9124ca2c0c936870d02de1e847808b4f1c2e382470c917d053231c48cd8ccd19aa37ec9318b370fce45cc6ab87191a8a381a70cca5d02de1e845a78d091c322d3c58191591e5e48f46ad8e071fce32aa70cd26322e61c64703925d099a377c7594c9f8532328a5e2c185182249d41da926aa3ff2d3c09391fe9c2f3c347e88e1717722f1295acf0d1fa2456c739926d15ce4ad49228a5d193e4a24739924324ca49b48e1917d176a2ee48ad924b19223a7470c92632122422a64fce091ea23acc6e68e14a203343c3238c1510b23e949348adaa56b3c347e88e730f424aec7598dcd1c2949b69368e271e1a3f445da8bb91da63dee9258f329c9b2c0c2cb8e4ea4db49b47268b1318b62e9a726d26d1e1a3f44944507d9e2a41fc83e8ae519e2393288bcc1504e619a469991169c9f393c797526da4da3f447868f7b24da3f447868ec71e1d3dee62d8ba69f8f09cc3238e3d1c563c662cb8cbd16062d2c678901f1e312fbe88d90630f112fb637f84251c5e48046438ba717da2fbc5fed24b1921376e65e8b031bb53b1e7e98c371d8d3bfe69490faa4db49b45da8bb91da6492c6488eff1ce6490c5fe8eff1ce63a749368bb517723b4c9258c911c2e490c5d38f0124ca48247e3926297fb45f460a8bfca1732e043338e7097fb39cc74e8e1724862e9c79b8f0124ca43647048bd10f7a21647d2924f17fa498a86cc59717a21ef45818859252e3e946b0800f195a436495b9262a1b334d46848c7d1aae405c70390d9130205a4811901f13a633946668d449b772f443de8d351b7634d46848bd10f7a149407288591f4a466456d800f03ea40346568dad1d4e3d0462f90b89b7736ec9508f7b18be2b6c007900d195a44cc75388831caa42e2904cbd1249d3f1e6848bd10f7a3cdc7398fc71ad2307c69a8bd10f7a21649048fa51c0e003c7978cad02d244cc66c8af49f8f38245fe8c150f7a3f1c950517b9a123bdc418917a97fb33ac6848adb001e43ec65690171c0e3cbc789816919b232840808f109f8f33ac3de8f3701ca21647d2800f195a405c7038f131e213ac642c8f029e2330dc7164e1997a24ada77fcb1b1dfe39cc5da8bb91da6492c648926524da386474e8bd11e223a7465e924316062d2c848917d0b2e407c0b4916c9e234adc9314e199c12249c8c18dcd1c294a8642c8fa69f3706b469792a2a12342443238d6919e22f4465e8105165e2cac9048e071e5e274c4c0816920a2408c66c89c5082a31d476a849303963e6a77fccbd1ce6490c5da8bb91da6492c6489265160649b474e8bd1211645f42cb901f0a3e3bfc70492a1197a2c0c2cb901f02d22d2c8b652a1a56e498a845ce731d3a2f4465e924315d22b9c8458bd1256e4a84931508b9c122d3477f816306662234845907f22da498c60d8e19254e2c7a70ccd0f1a7e381c69781ad1ffe4a8a77fcf511bbe3aca579c333211637f2950d0910c8e2f4465e92a12412381a848ceb31b9a3852904cc1f10b24824905526da4da42446be8fd0a1234a249364fb1826e3ec2841ccbf160a2c4c54b90830d1a3c7a6becf0d1626316c5d351e58b2e47948448064a03304dc7954f1982d237f277bc1851106373a5e1cd3321da36e48ae50799a6241e2705cb4f197e331c5828b5f0d7a33c47058cf115ca1e6c5e190511e5d382e7ca87e710ce43447fdcffb1c9f407c0b4526da4da3f447868e2724da3f4478686ff084a38bc5738e350c7a2e649228e4f0dfe10947178c8716323f447868e350c7a3a1c70e8e491c16404c6848ae71732480488f8e151fa649945818b4f1dee0a642cb8f191c7a40644578a9718e2395488d89c10fce45cc53a8d570e32) (ReplayFast.packedGroup 6 0x2fac5d3911f1d0e499480e8e3d222e3b346768cbd1caa2c0c0c490630dfe10947178e351c2e45c47e88f0d1eca2fa45f3863d1732492c6488ae71c6649145f58ba7223e3a1c932901d1c7a445c766818919da33dc65e8b891e1e331c5748ae5164600341e18ec704be29747718f591f5a49445848093131a1e9c85391051ff9418e831908919721e2444686732236474c0df8f5897ff2ffc07292a10ee6003c0fa8dab1c3636e483d8521228e37cc2e78c571d8e3a54731915317f610647c251a19c5646847635277a4ae14dc3de92770f7a395460a863d1d0e447c5b08b651fa238bc6188ecd164a38f472e8e5f1c7e2be44b68dd711823b849508d6f223610348288dfa9cbf1ef472a8c1508de447c70a8fd11e1a3c3c6758e5f22a225b46eb9249118230047709073254203947888c451e2637b41b683770ca149de715859724ee331466a8cc322e638fc71e8ffb223635bc23a92a11e22003c1218cad1bad49de7e88f0d1e1e2c0c8cd8ec69d27068c7498d3524ed2c963de8537182a11bc3348d391db6483c1da8b25109e410a5ffcfd11e1a3c44787501d9fa23c34787901d1d8d38ce5a78e1722e23f4478686ff084a38bc71a863d1e023c9c7608abf173238ca618cb3315b232b469a85371606061491a8eaf18fa38fc6bb8cc5001a30c25f7c8951e9138ce5f48be72496324437f84251c5e38d431e8beb1fa23c345d38e871c3a2f7c589911f1eca2c8c9328e3324ca395437f84251c5e38d431e8beb1fa23c345d38e871c3a2fa45f3924b1922447c5898b0316462f7c5f78e551c5e2ffc72a8e871c3a2f7c5898b6116ca3f445818b2318763f447868f0f256a3b1a61dd257030a3abc91a8c3a97ff38ac14c859722361034828911097df38f47569257197a2fbc5f48be724962ffc6484e339d9a38cc72a8b1316462f7c7178ceb20fa495c8f185371fa239547868f0f1e6e2be47df8b6716c22c0c7e9921f1bfe3c5453a4e339c7a38cc7e88f0d1e1e2c0c676864b23d23b1a719d25708de14dc334899f182249ac1da90431ace39545b38b631fa22c0c7178e331d1604dc71582990b2e446c53a9089198a45ca719c12710ea48f4719902d0e75478e71582990b2e446c7fdc40d20a237f279bce5d1c7e25b40c28cf71e1a3c3c5818e5f1aca3cdc91e8ffb1d16151409b8dcf1e22230455191e29e6f1e6c8288dfea0fb33dc65e864b1ff641f40324bef9c560a642cb8bee987735dc71f9151198630c66188c3aa48f346c6929122a2e3385c7398dcd22e22fa45f3915b249632449238b4d1696382488b8d98a487039477b8caf2541491e8b88c1524ca385c73992471b9a385484f8be917ce456c9258c9109c23d949218f371e02458460a8e7324863cdc591926515e6305465f924303463c6480985370f7a34d45998ebb1d5e002c56c83a71dc232b47ad903f254231f44a08d1524fa381c726902a95e738246758af3202614dc3de8fef20a645f47f692a1001e32b477b8f10a2c336643348273222e38248b08cbf1e1a490c5818ae5164633b45068fef1cc209cc3348c1509c2490c79b8fed25421dcc0078dab1b7214846e08df31f36347468f80251c0e38b4885851f242a3c7c6508d791f1e106426d8f7d17f2410a730cddb1cc145868099177241e45846f08e07076a36e4671903b001e3fbc9508fed1e2209741b08c3d1851376e6ed86330ce60ccc95851178346445a829cceb197e2c0c2cb901f02d237f27f6c0e51e213fbe65f8b0304ee28fc7f78fed20a6430486b4af399d632fc5818a0d15e641f490690cd1fe602c4346922b1d2e260278cc1a3182a395465f84e11eca3c349218b0317be3c6485d8f0d197e33c49218f371606399c65f8b0301ca33647058f109ccf39842cb901f02d237f285dd2a10ee62b6c0fa903d1b5240346d6920b1dd2326c7038d1d1a3e3934727917d1aca00346508f8f18be42ec20c8e671cae3e2a705c08f147e3fca66cccf11e2a37f278cc6471e323982923ce171ce62f7c92a8dcd1c29377e6ef909e996732f47f151719ce6385c5f38be922e2385c6599247169e39cc7b2924324ca2c0c66c8b5f197e3734705853723ca382422b9083247a327c655917d1ff62f146cc4cd99c2e39cc5ef92551b9a38528b8cc91249636746ef909e978b19a45e24ffb96062d3c7ca88670fce331c6758ffb22e1420e65f8b03152e420c66c901f19be33ac65085971b32342c8be8af5133e19a460890672545479629b8dcd197e3d947869265160634d47568b330346366456c8cad1eb647940b48a971e5e48f47038cab06ee49f468a91b321b239828f2cb0319b2407c65085971a162bd47c14e0b9ce6373470a909f1b3a32fc5af8b4f248649945818cc715ce2f7c76990131c1636648f2917d20ba382467690831f2a270443392170666147c5a38cb902123c7a8f2cb0323c943665818597169e3f9482891109da7427c92a86bd2025385e70b8e271e1a3f445da8bb91e663b4c9254d7d970a2e5c22c4c9f9606327a5f6cb831ff149765a6925ca4073e640ce81852406347c7534e178dfe10947178e350c7a385c5cc8ae717da35f486c926d18b634e460d87bd0dfe10947178ba7190e2f44794505f9d9633bc86b8ef120bd49b66be8ae71c2e1bfc2128e2f1c6a18f45cc8bed21b249b460a885917ca321c62d8ba697cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c8af879b152e01948428f1e9dbf2e6c8584e7f8f4239fc76f515f95f632f48af4ccd9a8a3cd49228b4f224238bc58685bf027e333479a924525761e8473f917116d2193c61b8e12999b2a648a1920103a23a7492a8e351d9a39cc70a863d1c563a1c71e906510ae2b04666847d0ce6408c818903319063bec4c9853517464a1486e4ccda54e3c24666918b0e3a3bec79d8579234941966998c131bda37bc14d915d20ca36e494e4edf8c9e30dc7094d459e6a49148908e2f1a8a3b7c6a291211c5e3acc70a91db1c5e38d431e8eb31e6a491457d8cbd198e35a45a79171178638bc71a863d1d662f5479a9201182630947438e3d1a1e3ffc6164bc39786339c82a8b5f25121af47438fd11c7a3c3473d8d33182612847298e011fed39ee73d86bd16be339c57d8cbd198e35a45a78f690f42097c7f58f9519463d64060886712063fe45cd8b71211d3da673f864f16d230dc7094e7b9fc6407c7f28cb90ad639fc54b87e90a4e3fc4327923f1f2a328c7ac80c110ea219c7cf8e8b20b22df45bf8e131cf61abc0128f68a0ab41546424edf9532450c9008eb31c6a385431e8cbb1786476a65dc5ed169e415464286bd19763b7c949907f00c9423e86f90e1a1c2423c1e54f699dc63d6484b8d770bce3da27fbd15d07ae43b25e1ceb31c2a3a1c5e18e3ca0af42942d04d459e6a49145a791211c5e2c342df813f1a8a3cd4922917125761e8473f864f16d230dc7094d459532450c90081d11d3a495471a8ecd1c2a18f47438e3d1786339c42b8ac11a8a11f4811903316f631d26a2cf09254e33346a2871d20ae3fdc3e181129fef3bec79d80471fee3c3c8d2843b167a17ec27c820b174a43725e1cc131bda37bc14d8bc2a24338bc8908e2f2342492c8098b1b1fa238d46ef863d1d9a467c80a8f35248a4af480a8f35228a304c6129013213e38547178e350c7a45c4586813f167232248878b2f16562cc441b920117aa2bec879816f20a239fc3cd864f247e424c4188b691c26344462886af0f0a3d3c1578d1d1d1e413c2b78ee8a1e72f546098c251e5e37b4905800b0eda36b47cc8e3f21e6330c7238afb17aa2d2c3d0889b0d4a3f8c91f8d6503e6161c8728d7f16e62ddc5ba8eef041635dc59d8fc11e2e46046e98551212d43ce73f864f212620c48798d2524d144868908e2f22ae367493d8e2f1b3a3e346ce8e2f22e2456c84f8e351fa238ac70a863d233e3f1c95e4f8da0aa49bc58691251f1a26040b490510f36271471a863d1d0e38748aa8be317c23ccc7398e2b162a2d2c578919f061e07240e890331f9637642df91a50af246fa7c6cb4b22d949ee8ed8e15213d44868098b1b1c5638d431e919f202a3cd49229055202a3cd48a28fd1169645c45868c89221e2f5457d912102de05a48288e7f24f61e6c3278e3f165a34345038d6f1f1a0abc5b48e6ea2432d2c8884e6fa51a384a7e3ccbd182633c45868dd517aa3f1c0b7898102d2414473f9023138a193c76a8d77108a283c71f90931a1a281c87890fb1cde1db4890920b1c2637b437187710b26274c6a28e4f199e2d1463f4fc799e22d2c6fe51579e6a49148a2902522ae3f1c6788b4b163e37f27e3ca992402321471a863d2579455e79a902519e2455c7e392baa2af04fc2df8f3516962a648a1920122ae07240e88e9d1302414473990330f36271471591a50af23c2278bcd1118a241da59ccb4b161a04fc7438e1d2142443c57d8f950f421e6c54b8e7f20a2193c7e38cd119aa407c59c8c371c252ce65a58b3916de2dc487282231e2d3f1e3cd9051169637f2892cb11162e449488a51db9b9a38d47665055a0aa4af2925d171249605bc73f864f16d230dc709524b99e22d2c6fe4c8d9ee6263c7b652bd9c923a1c70e4d4590ae351258fc98120a21e6c95d8b1ea04b409495e9142a3433c347e88b1b1e1a3f4473991a1191a33c47868fd117722ed49378eb3248a492c2df8f3323b61e6c8288e369f9f39cc7e751a19b9a385274cc0671d3149de5828cbf233534866908c7ca52b2f4c94a509b9762426c6ce4bb399c62eca84dd09b161a4952780cb5522d93c3e2df91dca2e331048b84f4596b22c0c65f84571e893e7660c8f9ca45f2d64266922e9e8b3d147f152659c2219427cecd351f3a29b473488c11d4d3d965e985251f5549466719250974f03947d34beb995a3f72719cdcd1b31377e6ef9012a2e331648b84ae797a2493a7aed20b1a5a3d72713ccad202d385e5e887bd23314ade5e892b6a2e345c470b8fd11c4e3c3270bce1717ce2fa48b88f33249639cc9374b999a5231f275cc18516061e8489e923d247e38fc745896d05aa3a9c09b8eb8a2e3385c37f84251c5e38d431e91711fa23c345cc8ae71c6649145f58ba71d0e2fa45f3924b1922447c7b29265169a2d2c76691171c7949969328e551c2e1bfc2128e2f1c6a18f48b88fd11e1a2e645738e33248a30545f58ba71d0e38745f48be72496324488f8b131eca3c3c7938ec1157e2c8c5ef8f0124ee499470b86ff084a38bc8b88fd11e1a2fac5d38f0f1606468437f84251c5e49948b88e1717d22f9c71a863d1fa23c345cc924b19222fac5d38e87223e2b9c71992451f8e395460a846f1e1e3c0480e8e3d0cd2445c5ff86ff084a38bc71a8e1722e23f447868f6517d22f9c31e8b99249632445738e33248a) (ReplayFast.packedGroup 6 0x30fc7565289987e4a22920cc3f2481464e61f9192a30b30fc8c24dd39ba645c2835cc3f20d538d661f8e349fab30fc7ea4e139c2645c2681cc3f1a05403e61f900e9ce730fc7394e09987e382294ecebb12823aba79dcdcd1c2a32d28c5cd0d0202466286ecccb1a55385e6ce924510b236748098e17248945be608899f22dd45d66989174a50b2f4c9274ba38c8e4a5277dc811254145d61bb836d0a6e30545e987bd22ea4622641cc1517a64922819c36d202e345493e5175a2461dcc68a91749def14dc77b5031a12e426a5dfc093177d371642183d71b8a3eda73fcc511a9a39fa75acc130572461c75a8fb697b72f5c5ed8d2aa04730fc8c9876d16654a5660a92949e3f115c812508597d231a46484f7b85c246aa824cc3f17d22f9c8244e938a6e3a4a8a0c86721023fe28d6ccbf04ee46b284cd0a1202a404c84c8f7b2281457e64490152401365e61f91da976f30fc8c9864709c23eac60292a0a26f44dc8b84efd987e38d28d8d24523623bf45d68bb718d2365a7d6cbe717c2387e70f91b095db069c6238fb29d433a8464c5001a16a3c9a6b8cd711166400282ccc3f0efe0ed48088ea9179e41648075025a22a48046428e49212f2fa45f38bfca16b2e1c62b8d92a2f32a6488a8f7b240245e265ccb21197246c48a49245064e42d49195291987e34248c29291226535c60b78c02976340549224dc399ae2e4c8674fc995323dec900909a9ef72fa45f38f7a9807326462b8c591d413ac63238eb09983200c6608e909e8f3cbc6f652af95f64aba891c7bd22453d7660982911eb9490e3de92429d27304c7495081919623d48404d739ab235cc7a34f2984e630547944f239aaa360479152478f7a300c923517f982e0dc48bf5251969a4942919cd39183648ca74dce9b1f912c7658e8bb11b852f765ee8c3f1ae1332e5ed8cca9943425c65051e9969a47a291ccb4b2471489e60d92269ccb35747324d4b8f92352a8fccc2123f12c9e1f38b2697432d645d04dd19a1237428cccbd123313c863118f209dbb306c76e5189982a462292bcc1324ad42266a690889c2f342470b517b97aa45ea6d1cc1b1b4549f6698927ca49313849245297983e4a5a910cb51244144fe5a8913e9dcb2d3c7724b11962240928a5cc1f1e59407e38b901e95ef2d7457b528f8c964a3a888cb4b222130b66088c2ca47b2bfc91e51ff95fe47fa943cb51250d488e60e9222a36b115c8da4e0598223812887ccf11bf9370660d8dc097672d345d951e198324782876cc1921d932ce57d8cb2a417304c9055099a132443a8accb5322b1447660c911ca137426c8a55099a1322bb28a1cf352285480679a92009bef37dc76c50df8f823faa91bd2371f0146c68d88d9ca0b32f645ed8dbca30330dc8c04ff1997249547438e3c99732c347438e3d1d652bbe5bf8aee9fcb109471f5171987e45c2725c5cf20c9424e56c8cb1186538e667781b51b11426680a8b0f162a42745ef9098a32b30446979194a3e317cc1b08f84a1ef47c487b518997a6462292bc1a317a61b5494b4cc999de433a832ca6d20c92fb66648bec989b06a46355001a00238f26a5cd4b189a444a773cb4b0b0e439277ecefd1dcd3b06760925698b7316c37f8e392322424a79ccc5b1e713c9e7258f269fb3316c7ec50999dfa42627edcc5b1fb52fc662d8bf0a13b3b0484e4c9999323c9a8cdcb03233540066758b5321a546be7938c9923aa392c8d78c6ca45333cc914528f95f633b48104e7f8d5e429285ace692169377605e8ddca44b34ec6a6922495ef2bec1ba8ca297df313c5f751f596fe47d2668c29121952dbe5b78b7119a14ace5a592b2a0af415c6194cd19696334287cccbd1fc53346663816f21a6439466b8cd1044643e457b8ff8a03f19c45dfc31918dd34066808b7d11fa04e487c50659a7242fa8e6ccc3001a47328aed1c31c55473667e89332399324e7d48bbd192542f686583d7217942262bd8d3d186545160c491d2985f305413986691be532ee3de92a09683251c5a04ccd9a6e1ca47964aef96a21d3489f50b58efa30ca8c3cc13230d491679a92449bc736748ed8e15213d3c6e759909f17d22f9c6ce8aed1e36378c88b8c90962f2c5c5868b15213e49546ce8f1b256e480274ed2891ce63a72793c4110c9e2da461f9171186e384a760cabf1dfb216c70e8efd1e4e3b02576caed15d22a6457790b49a8b44847178f35248a35146668cbb199a35148908e2f1d6638548ed8e2f1e6a49146178eb31e6a45145908bd5182630947178e350c7a385457d8cbd1fd2373474390891ce638f47e88e2b1a1e34cc1d58e3f1a1a281c7cc90ef0eda3ba42b78c4320ed30be6178c131c5e38d431e8eb31c2a2bec65e8cc7169e45c46e68e871bda37bc7398e1d1c7a34b414d915d1c5639248328db91eb6321488e919516be1af45df8d7f1abe360c80f86bd15f62d3c3b88e7f251e3e5465187e70ae619dc800501fa03e3f9465c8a971fe23e546518b6910ce0dd476f905899772a648a1920119763acc71a8e150c7a476c7598e151d0e419471e4ee3976a2ee47bd4c2f99ce38d431e8eb31c2a2bec65e8cc7169e37347438e731c3a38ac7248c8516be1af46178f59141e2114771901f1fca32e454b83cb1fe23e5486f886717364162771ccbd19ce1af46178f59141e3b8c7d68b5f15f6)) (q (ReplayFast.packedGroup 6 0x24243d0837524752fbe60b8beea1e32f548784bb598822ed2597cc4119de2d648308b2f1e3d340e6818bd71ed5340e6208ee11a062f2e5e58bcd1f493b166f691db08ae4972806cc41198e300c3d09255213e2d7c5808d9d248a3b4c5a78ff910ce3e5293ac13724ea4034498901115da10cc6834f639ec62ca47624cc19fa238bc71f9151212a33f46604d6d801647b259fc1771e99363662b8c591b2236325f5cc371ba540361bd866d2085459672a90971606300c2598a9b0e7e45948068b8317d6300c2598e55167e361c6b68c571b26305429b92430f7a13847938b6d1df62044621877303ea3b8481d8e290c3a3ef48f889311852410a806d00d08b12cfe5c0894708b1459667b8b4d07862fac8b291810849459684b8c150a6e490c2cb800d1606300c0b78e2f22ca38ac9078e731c6648e478787e7167d2fae61b8dd29b87425c59482771642331c5818c0319ee2d342598a5d171e2e1c5c28ff90262370c6f58d87003e083472a8beb1afa0f0c61b8dd29afb2e146be900d8c1e1f125f5cc150f7a14dc5f58efb10222b6c0078ee1201a32b430e8dd7064e090c76590b709fe3ed25f5cc411e4e3a946368d91064e019c27f8bea9f93310484f8d9d1f922c0c6018b9f1fea24fc65a8cbf0d1a3faa7facc41173e497484f8d9d1f922c0c6018b4d14ba435490b90cd172e404c66f8cd519d63fac92a8cb5240202f43de8d0917be2f0c60a90db001e36646568c7d202e355c5328ded1fea18f40438e351e7a38ba5cfcc41213e36746018a5d173e310482f925d213e36747e48b0318062d3452e8b0d197e47447598feb194a310484f8d9d212e35b466f8ceb19da308c8094ca5a19a3f8c5a68cf71606331c601810902623fe25cfd255196a48045d291ab20262e7c6848bd11af243bc7708bc2973f2e7c4258ca4973f31046018a5d169a32d449f90cd19be495484f8ba52026367490087bd1a123f2488f8b9f1aae31f44608ee117852e7e6018a5d169a24fc8668cef19be1ef405e91ab160612cc5cf8ff51d2e44ac0438b81128e39545e18459001e00346569133064e055c02b8c5b1941308e3de84e1182a308c3de85371e7d308e9508fa51802308c4608e6920e648cc6cc8e7b084a38bc71a863d1bda0ddc1b68e94984730543de853709c2375c63e8d151a16308c29b837706da40cc83c82a9208e3d6c8398abb1fba19444a08c6710d24312611ce071ce63f4471f8e7b08493cfe0079055195a36e463e92331a16366479f8ded1eff38d431e505f9882427c6ce8fc91606300c82f8947194a32fc7f588f51fc5417e6208d7f213e36746018b4d223e29748d3905f1882427c6ce8fc91606300c5a68b0d235a32fc7598feb1af231147bf8c591886308c61b9136a0bf495465a9201174a24fc8d580bd2026433468487bd19be33bc74b8d5718fa23047708bc2994b31045a6909f1b3a447c6018a5d24aa32d49008ba5127e46ac05e9013219a34243de8cdf19de3a5c6ab8c7d11823b845e14e97973e3fd474b82dd0502329262acc551b25308e52e825f184622ec4d3905e984720446118d9d212e3ef418d8df51b56187465d4f7f9e4e315c6c951a7980624248d34cbb99763dfc9099012a353313c3838f48993346a464c505fa0be32628ebd1d719313e1e7c38c98a32f465c64c4ecb9d9632628ead1d519313a167428c989b1b363464c512ba2563262896d12d1931472604791c89e1734b4668506199de2d6486b51b78d1a33ec8db52bd97aa40425d6cc030f422a645d6909f1d66367495e90129fbf343c60c8fde9fcb316c8308fe4967f2cfc601889b0b0e3c2c5b9820a97fb061480b4f1b90b23e9258bcb171e352ee650390ee976b2ed45dc915b17f939ae7358dcaa1e701f485250dba1b62b9c7348fd8965f2cbc86b4b2b9a7a055c6194b2f965e433a59ccdd919212cc65988e14a57b4aec9224b1b9a9e181c619524ba13e3674818d201206133466098cd09b3f0a446cf51a195fe0a647674d8f95fe20dc6c750278f7a34245e88c1f1e5a002c56c8ee1195a409c7d24ba5980629747a84b3d986e44da787cc0302de2d2c86851df9c2a300c0b78e8723bd41fe601816f169633cc86851a9812a06448d45293980629745a68ced141a3fac5cb90d6a11f300c0b78b4b221d422684486f702ae35227b4c319076e1c340198ce91c8a333c7b34ff797d22f9c6814bcf979e2f2c8084e7b96d230dc79c4fd997522eac7ec4f0d99de007c6cd4f8596d23ce2572cae5213e36747e44fbb8ace15d45a14f399e7232645c48b8b18ae31648d44e039d0e300c0b78e151c7a4acc6f6525d9806297492e4dcb97562ea48998dcf24aa14dc5e38e3d17e21dfc6e5521199c608649084e6d9a6a304c6848be11a7e343c334899f24d649e47368e030efe0ed47349103064e002c6958f2d18ba4132736cd591cd9466660f86471a1a21648cc4b319ce63732785c5871e1539f673e8b311d89301e60f8f2c9f733ee46038fba9f2f307415c8fb8978730545e14beb97d641248c98521033a3e5c7c283371b9d3e5e3938f9697d713845f58dd6a0ab1dcc0078ea9195a40ca5e1c7bd10b22f447d24e059a7638128b8cd37230d30fe6848e9c9a8b30fc6a25125987e449274ecc3f1d393f3e61f8fce9bc730fc6f151db987e476a890cc3f2241456e61f915a9d5b) (ReplayFast.packedGroup 6 0x332c00590730346216460a83771b7a300462286509b7b31045da83771f9e0ffc69681a31ce6456c88b8e3319962b647ad8dbd1a2a3054891908f1bbd354e7978e06a52f1ef494b4f0194c6475a7e7d1c11882456c5da88591ce6305474e8bd1256e38cc7e7800b1dc241cc7d28bc11e5e381c1488e949f9f470495b8e3324163cbc7034ccba382482c7978e06a0033c9c8008d911d49456e739915b199638ca8adcc4117b247046018ee322b649145a78fcf15f639cc5da8f011e5e328c7ca8e071aa61f9c4338d3106ee434483f90e522b2486c7048acf18260a448d78cd1001641cc74a4ccb98822f646018ee322b649145a78fcf15f62ed46638f01182239e4734800b199631047e78e73176a3c0461f8e0724ba38247568e6d1d39332e6658b5f251232fc870914116663e547f18dd31c1227044338d6524de3fe45a49224999731045ec8ee322b649147e78afb1ce6373470a91dd19693cee620893f1e7549be8c390cd19de3a1261fcc41176a3c0473c8e691182267c8bb8c3f202d3f3e620915b1ce62ed47e78f0124de38246128c131a6a332c8e08c4122b63c045da8e7324de38247978e0706ee482c0058c13052241cc56c8cad1eb649f468a9017177a3a52665ce331a1e39e4334899f1d5a1dfc1da8e691c0244649448e9d1b6240fc0058323077e0c6c6658e6b21fa34247368b311aea3ba47968d2b188e45cc42184d718ba28c45e48e89209a30e4621928118f23e747958ca8a4df31049228457099a32d46e68e14a1c32f646018b4f15f6331c5af8cbf1fc63e545b888671ff1321635e92ae9e032ed47398dcd1c2a2eb46208bd9230e3b8c7398ddf22b649146e68e15243a427c7328d65176a3c047198afb17be32148a0900d169e2d245b88f951382485c70492af1d0a068c2378669182248946e98ccd001641cc74a52afa0ee300c5a78da5197a2bec6638cf5255e3d6417590e121013b8e9378ee29e034704620915b1ce649147808ddea4df3104739926ea2832f646018cbf16023f8c6638b5f0f823fac5a78ca322823e52742ce85171e31647654e8598ae3a127bbcfbd1d463a4467e912a96333e8c2cb8e42962731045898b1922293dd65ee86c107f631ba786cbdd19f63c32714cc371c5139ae4cf8d391cd640d286fcc0315f628fc65f90de9a1b2f645ae81a916592ee65ea8d0d17714576601915d21294af662792bca18749dc6014fbba3aa298c5b48dd31f760f7c6c64ed7a3aa3b5a62acc551b213dce5af92709c3f310470f4c8f98822f8c5f0900e9ccb3104601926f1bbe32cc9224f0397a6216419d8f0297bb0edc60151d59212300a764c9f1180540de3528c029f7b0b2c6014e41902a300a750c4b318053e8e0758c02a30f297460151038e1a300a8e0c16f180541de12f8c0297b31e846014bd797ae2f647c050f7a56e2cc2758c5251d613bfe620909f2496367464992449d632f4c7584c5388a22f547968c531dfe1db2629cc5317aa114487b524b9882492a940cc411afe19a454c8ae9183234cc5ef8b211a7e343c61b8c491886300c71487a1084a38bc71a863d233e3a1c70e9281001639a483b8e79223a4a8c5ea8bad1c2a37347398e2b212a470c89a9109169e47ca940ca99186e316462b8e29084a38bc60183b716623b2c6868669183234cc69f8d0f2502267c73c90fd1e5a1dfc734920b1f3a361c86e88c119c244cc6bb8f9119aa33a47038e731c56470484a5281953230dc62c8c571c5210947178e350c7a300c1db8b311d9634343348c191a662f7c69f8d0f1dd2482c7968d8725022eb470a8dcd1bde39cc674909522061dfc86e8ce109263d9a881cc371c5210947178c191a664a8c7158c03076e47042498f24a503310c6248d0d1a7e2f545039280966319a460c8d331a7e343c5988c410cd22a645748c191a662f7c5908be11a1e386c8818a99183234cc5ef8d3f1a1e1dfc734800b230e3e8c7508c3724d22f545f9920b1c8243744cf8d4f175a38546e68e731f7a454a720ce01077e39a400588c10efe402481f8e41207a40dc6c28669183234cc5ef8d3f1a1e33347968ee91d92482c8ea8ccb186e31146238c3d24d22f545f98d2b09ae353c294843711322f746a18f6b1cca323c7b990c31eea390481d8bc91eee30a27bacf751d86410a881ce79223a45349518bbd18062abc6248c431d2a0a445d691031c2a37347398fd11c5210947178e351c5618f48cf8def1d0e38746b98d3f24d22f545f991531a9e43726b9c76d1ae634fc6a78d0d1fc241d483b8bd517ea351c796870b1be135ce71f8fcd248a442488a8ce71ae52cc61da83a706860fe473c914d2546300c5578c4918862cc47078d4f1a1a2f545fa8d471e5a1c2c7c44b3195322f7c69f8c491886383c7148bd5084a454c5988bac9f7b1094714cb691e713e8e734800b0ca647b28c3c6c3230d3dce81f8db115da2bac5168c389ccb0efc2508e651ee604dc7d14f6199ea024c0828f609fef31047fb800b1b69490e6758b531bf92c9e88b9096a54f32f408292a6a51739a487650b3973642ca840cb5f169e1e846518f951fd6219c7fc90812515487662085bf0d7a32d2908cb5924213f366618afb1f9945ee0c28bd51a12481c8bd8831243a2c9a818cc41213e36748188dcf9a6a44cc6e7853721352f3669a8c06989b2d745c08c4c9e3f))) (q (q (ReplayFast.packedGroup 6 0x34e473c85370efe39a48a08fe31182359474f913718a2009468f90a4a16732fc7f18b5f169e331c58e91db0ee2475422b90811fd63e5457b83cb10ce42cc7fc522fa48a2e9488a5109953242844cf8ae91fc6335465e8cbf221248bc89a4f7399ee3b347b9525f8a82497a686d09923622d7457f81a91a1a328c35e9178a383083446b8d8c9dc7428480a8ba523a6283488a515da2ba3b8a7b0c5411cd2230469c9132a0ef41dc7b05243a382490a953d077254d42068408c02a423461c90851d59f9a300a626d1d5189948a68e092289e3f3c7c6014b2fa30e2cba764cec91ec52b967718c031882342c572909f1b3a450c88f82cb198246042124b3f9f462cfa8ddd1d5237539f67648e7ca0c3461c8304fd19fa23ef47f24c2b97b230aa664d187199146865ec91a09ad735ac60151b7a36e300a8e4d1c91805473e5ec91ce981f47046074f699ed2300a7f8cc411fe12ece8c38bb29f5b31047d64bb798822eda811cc4120453d1e8e08f46a0b3310482c4e839d063f42824cc4120914a466209290a3eb47d4601516da38245b25eecbdd177d40966209024996b310465a5179988245e2773d1c11dcd38e68c38e389ef7461c7bd51ada35a300a5f6cbed180542666209098a1f343e460151cd9f7a473285cd1d5217134066808c02a4ef49dc6014b1798822c5a6a2cc411a89407e5ee901e96df2dbc601519f9882467a720ce411bb92bbe8ea8aeea45f461c5ec922e9e8b3d146014af797b22bda947d28f1805377e6208ddea5674704959523b97b2475491d4b41a3aa2d027c3cfbd1f0d49468c39250a55731049554f2fa3823cba888d1c1222143fe83b90fe9da73104769519ba336300a893cc41224d31de8c38c76a3732f648dc52bb97b24aea8f9cbd923e536ce5ec8db2a47b2f6491e523f9fa22f6491f514998824522659ccb318054a0e9418c029b4b36946014eb99fa23ae46015115988244528ffcbd923fd47a68f48c02a04340846015287a3824a1a90bd187242d3b3e5ec8ece9ee33dc4601522da38248b290dd21b180548e691c8c0297432e8460151c3a386300a910d1d524412e365ec8b8ca3f747ec60151939882464a8f7d1d523dd46368c68c02a3bb2f648ee51a597b246928d5d187235546765ec919ca3fb47f460151b5a36a300a8e8d1d11805472e8e58ee2a30b31048c251d3a30e474a8acd1c122b139168e08f2ea0d731048354fe39fc6300a89ed13d18053fae7f58c029c7f38fc7e84d89a30e3622778d1871de1425684a8ee29d6731047594fd598823f52776d1c11dd9440e8818e449d173a2c7e84b1d9c563b8a807cc41201d39266208e48a06f310484f50a19882428289dcc4122a944d66209134a27f475489f4ed5a0ee3b52750cea1227537ae6f58c029ff33fe46015151a2a23b8a8a9cee322a6300a772cbd91dc92cb65ec8b2c9bfb47046fe4e37a38238da6cdcbdd1b353c965ee8f249dd747547754ea39f7a3a8a63ad10318e93f0e81b8fc298e740dc63950e7a382439a86bd18721ad43568c390d49f2b2f647ca4f93a0ee3e4a7c8cbdd1f21433e8c390ce9b17440c6c54c6f97ba31ba7b3cbdd1ecd3a467de8e909e1341dc7844f59a0ee3d627aacec91ea9322e5ee8c8a9e972f747a54f4d9f463d3277ccfa31df13d0e7d18f429ce347547384c6ba3aa31aa6e4cec91b91328e5ec8ca2a28b3a8422c4e439f46390a7abcfa31ead2d0e8ea8b429e3b475478e4e0da3aa3832779cbd91de538865ec8e2098e32f646384de797b2379a894d1872252451295cd2b921b52c4e5898b1ca21f2da479c509d997a32fc84e4fd78a6e267c7eb50cd84e64a827e7cfbd19ae33547484e738ea239fa5dacecd1c6538265ee8cfd09b20fec645511d9e8a300a6c7cbd91b1d3f467e88ee2a25344a44258f26978f34e44cf819d0efe31f45e3911ca4e3300c58183c31fc632fc938515ba3aa361c73890009dc7461c6208ee31ac2456c7048bb51ce63f3c42c8c15169a0f5c8669253221e38cc1398bf7188239cc8878e331dc6456c5da836d1a5e3a745e88f2897ef381c5fb8bd11b412fde74e8b2317ee3cec1da8db92076410c0078fa7186e30f489b80e504ba2e646148361241d3cee73c91831b9a3852887cc411dc6456c7048bb51ce62d3488791c11e5d443e703836d1d3a389c8878dde9dc7456c7048bb51ce63f3c7714da1988249749278ddf174a460c6e68e149ea334bc6e04fcf99c63f3c7034b99988249746ef8ba52306373470a4d1f9a3e2e62690cd191a413b8e8e08bb51ce63b8c7a886691e5e38ca7a8d18723823b8c7048bb31ce63d448ad8bb510b2382460a8da1230e2ed48ad88591c12305471c8e85228e0ed470d8e949b43363400f8e85228e0ed470d8e949ea33cbc7194ee39dc639cc5da8e091ea231048c391c1169a381c058893f1b42373470a8f3b21ae460c8bb91591c65400662c9000a21f47048874f51a30e31047048e731c0e2ed48ad8dcd1c2a3d448c38c411ce6373470a8e09169a43347038bb5161a4a248c191771c6647045a690d316f23c3a7a8ccb524aa3d446ef8e278f7a2f0c6848e27001d3cee6018131169a331c67b8f3b16023fe408f8b951b193f3e6208c1519da33ac6ef8e3322ee436a929d18724a538268e08e0922b62ed47398fcf222e38cc6a98e731f9e456c5da91171c66) (ReplayFast.packedGroup 6 0x13846eb8caf1ec948e69258a9917262f7c92a90371b3a49145db9141186e44da59cd1a717262f7c92a924b15324a0c59c4bb7a34e492c54c8b9317be495465f8b01176e11bc91c929513063bdc460906f20e633041b683771fc6311c6b28c431d2a30144ae4cc1a06e36745c992392496469c94a8883190649146608ef71182391c0c2898315322f7c92a8cbf160238d431e8ec51b323cbc7b88e0719d63b3294acb932472492c29b91a717be495471a863d206e367458e92951d9a490c6cc919b1c6a2e4c5ef924b153249545808bb7163a469c91c92951d9a490c6cc90371b3a45d48599244a3373b149228bd3067630543de92471dfe2b6c0078cad1a4249a294ad1111c6548e65db8b931c6a40dc8099239206e36745db9013167249148d3924b0c8e4a5481b8d9d176e404c59c924524962a645c98bdf24aa2c0487c924b1532469c4c1903720262edc5c98bdf24aa2c0471a8f731b6e366464e91daa4732c745888ecd211e38ca588d03720262f7c92a8b2324962a6487f8b4d23060fc490b4b3997262f7c92a90371b3a492c54c928f16222ce26dbcbd31aca2b6c6db8cf124722d24623895c976f469c9258a9917262f7c92a8cbf206e36745db919b163a3bd49258a9917262f7c92a8cbf23362c748d381851dee23040ce8e47201636a4711913d1c7e39ec2124ef5a0264a0c922913d09c2191c5e98f651dea1dcc56d903d1b52388c71f8e2908493d169258a9917262f7c7a29254976f492c54c898321862c728d3d24b15322e4c5ef9255212a469c93b8b1ca0c32da45f551a7972638d48d3903720263274766908f1c65327681b901324962a645ef9255197e2c045918ced23062d349498ef11b19469e9258b9308de425471a8bdf1ee640dc6ce8a99234e3bdc460819d1dc237d464e8c4720c22edc8d390951c6a2e4c5ef8f73206e36749258a9901ca295c922918d20012ede5db8fb1248a48f48c68e8b200210948878c17188a310c63c5061a34e425481b8d9d20c235bc0728a57248a40046608e8517021c5c5468e0ca0c32e4c8d3924b1dee2304770819d17be495481b8d9d176e49147428eed1b32476c22b8e2720c13ec60a28fb0a34f42545c98bdf1c6a3dcc31e90371b3a469c84a8e3517262f7c92a924b153249c47a28ecca4e3492c54c925521be49c45f551a7a48a469c60a924b030a2f7c92a8a99235a316c212905524962a645ef9255235a30540c2853708de40dc6ce911f176649745948e271d0a1bdc6eb9249118206744d98e25181a302460592751d16370c8b25055a0aa2f7c92a924b153246b481b8d9d223e10cc2568e8b20023f246e18b411652459282ad2a1001e41546568ded1bae363c6cc51a79d9a38cc9258a9917be495458091a7169630540c28a99198e412c9508d6f095a40045c092211ff236341818eeaa34f2d2c60a818518b6109482592a1086612b47459001007a469a825c00f195a375c6c7ceed0dee3a12713ce39003e36325c9ce350c7a40dc6ce924b1d66426c5c98d091c4e49146608d8f24962a6481b8d9d1c4e49147598e352096450c5c9909b24963ae44c1917a9d732e4c92581851d7240dc6ce8e27248a330454c8afb21363acc71a863d1c52109491f8ecd099a31dc9088ebd185624fc66f8bb51b3235bc93792671bda1bdc6fc88c10e320ddc93f8e8b144a44da91fcbd524962a6481b8d9d248a2bec6848e331c8a2cb491f8e071a621c641bb920317fa46cc71f88c11d16330c83780a91fc6311c8008d651ca1412e58e91b91d9a44447194d8fa12a47cc58e8e29084a363c925818515322bec26692111d7a30ac8ff8d991ade06a47458ded20020a5409b86950e320ddc8258aec9b1f3b347198e45247a381c7458d310e320ddc8d94eb9a06e367471392451982492c54c8b931d6638d48f98b1d1d723acc81b8d9d1c4e4914660813f1b1e2e4c9258a9923e62c740c28b8d22862bec6ac909b1c6a447c63b8c2b19ae337c66a8bb51ade080c90392671fa2230472391389d733b347198e451c0e34c475c8e29084933065ac8b551671450e71a8eb31c4e35fc81b8d9d248a492c54c91b91d9a3b9c7195267a496426c5c9818522661bdc7424e27a1362e4c6848d3f24962f443de8c1510b22f0c713877315b6003c70d9039195a316493490c71a36499c74a51a7928e469a59cd1db1b312e4e759903720262e4c6cc8ba523b52e4e81b908f20252ed66798cef1769322e1fd8ce9092600cc6378c8b1726333c8818d8c97cf23342d08c331ebe21247464be998de407c3a68d8c9b8337045f48be7167137068d88be317c22ce2710c5ed1c4135ae7928d6a964f2eac5d48d33164e4adc6e08e591fb5427e9258a991bce430c65a4e4387f61b048fe8e431b1a2dec4e18c6e9e1332f467a845b1da93bfe81b8d9d248a2f4c77f4bb1a3aa470c5d84f6fa142428e31e8e871c39443e2bd910ea31b2bec66381a91702463271dd25d1c75422600382291a9a15ec625908921453d8e57d89a319453b4e54687171685377e1fd86c11eea2dec7a6519d906e46727c2c0251f09461e5908b0d1c5e2a6471a8afb0a8219a46088b4f1aaa476c7668e151d6611bc8c38ddf1cca40347698d6516e23e5491f92af10ea3a2c09b8f63076a380482184a11aae3dbc6bb8f089ec74a8c69d8e84a30f2a6465f8afb0a82)) (q (ReplayFast.packedGroup 6 0x18f4877864717822c748ae922d1b32469c6738ded1bde482c7088e94a34f492c54c8b21196a2f4465e8b93183e469c76a8e3f141e2ee47708eff23de3ea2877cbd11726307c612924b1f4a2b6c77090ef24962f447d281f51b5a1dcc6d88adb164232d481b9145202621645c98c1f1c5210947178c251af22bac6b7924b17a23e940fa8dad001e41a47298adb20121dcc6d89037228a404c42c8b931aaa2c5c60f8e29084a38bc6c08c25153230dc61e92691a36301c8c58c47188a35bc71785670dae2c7474581371f65462e89b87291062462c5108fa122ba350c7774aeb986e311462392691a36301c6c38aeb1c5e041473e8dc9141e35ec16e8b1d20323a2a575d13708da20c410d8aeb1c2e4252877d0ef1a4a49a277fcb93183e355477f4e1796823a2a8face8523ea36328a2d24b10b22e4c60f8d551c5210946c090371ab234d43de914516422f7c8138d0917a22f0c70b8cb51b0e4a5c3b9800f03ea35e462f8c63108636c481f8cad20f630dc6e78c7d188e35dc5108bc914ca44dc7448c391cfa3dac79591caa28b492c3de8e29084a38bc5c98a992136495492b8b331d2642540058d0b17023b8471f9151228a4742594cb5d0e8e3d8a8a2cb93183e492c9508d6f15322c0c8a28fa516522f4492a51a7a4962a6465e884507563b547f18b0119693bfe19d8efe97272e4c7178e2908493d669258a99197a3d6476a808f19693e9642c8c151f49301665f8fe29c8711d472150f1906243c25b8d0371b3a49149258a9920262eb46598bdf16e240327b5cd091a7a1bdc7b54fab9f5630147d34b93972640dc92591a7254e2bdc95391a71726343c71a924b1ab239946ac92a7172640dc6ce924b1be632745d6924517be49547148425230d399658e8c11193a3b34732827317a63c0c7948adb1a3249a257bd0131a72267c57b8883240e483c84d4af7a4962a6481b8d9d15ee49144cf8d39163a475473c8e691182496c71f8e2908492bde942924a9ccb492c54c91c3197a356466390371b3a49145d68e6515f64aec90e91d515ee2f7c3b88cb51fd642048068edf03f537ce42c8da2a54f469c5c990371b3a492c54c909518224a9c5c9924b0cd2304484a91a7206e36746b78df31ade2e4c9258669182242548d38a99206e09cc42c92a10ee6003c70d90391b6236e4623926b185e3d44809915d1f0a173c62c8e95084a400486389471f623a2a6f9d245053206a458e90010a82173c6f98e691c0223042508da52026220c69c8f6d17923a7a953d2a7248a09cc86f924b206e3674953924510b209cc3348c11212a2a6473c90db1ec236e472c920f1fae2c740078d77064e359c77d8b191d0a28bc80050dfa026457407292a1001e36e46178d7f0b9e40045c8cb51151a46ea953d09524962a6481b8b4f1b4a404c7b08b1d218647cc65a4f61a49639e473488c1133e34e44418f610a6e3a7a7b0d24b1cf23d8484d4da5a4962a6495d8da51969469e5c990371b3a469c95390951722437c922916f254e492c81b8d9d234e425486f924510b22e4c5c885411822495469f8bd11e8a3e928b7d24b10b215043348c11206e2c348e48eb3202614dc9078e7922de36e4427800f2541437e9258a991606437c4dd8e069723492c54c9095160640dc6ce8b1d22ba11d48098b91249639e4700831b1cd223043bf90091cb2267c54c859708ea2c0c3348c1115ce216486d92550a6e493c9078fd71a3e28fc8b98c0d1aee359c8a28d0b16322e045c18b851a9235fc8008d8d214a3c8479c84251d1620b47648d8723b92e4692291411c0f467465a51dd988a3eda953d1a7172640dc6ce924b15324a9c5ef925523ba4a148a09244a3bb2f7c92a924b08de2e4c81b8d9d1532404c8ee8da3228249128eecbdf24aa023c9258a99197e40dc6ce8b1d141e45047ac924519be2f4c79452a79726492c60891a71a1e38d454c90371d66426c69f8bd5254e3acc60890371b3a492c86d9245106e4772953d013193a2eb476692a71c0e3d44934877e9b4719a45e98da31a3230447a28eb0a3bb492c54c8afb23b93e1e7c38b911eed47be62d84251ade1d0c3838e8b20022d443cb91ef186e374a7a2cd0f24d22b6a8d3cc37226d327681b9013193a2e947594b939726469c7a29247206e34849258a9917262f7c92a8b01197e3f8c7a28bb7234e38d48ba8b4b1c8a2dbc7038ecd22b233ac9294d21a11e404a923cd9923b62f4c9258c15193a14dc3de924723122b6c0078cad1a4249a2786cc5b1aee25b40ab8195163a3a147418f0d07f603246c681b518dd3a8e7518e911b1a333c5ce803322052ce65c08c6aa4a702c49294f45a06e36749228bb724962a645c98bdf24aa32fc5808fe322822dbc6cc91db1e8a2e4c5ef9255206e476c22b924b15322ce48099239160238d485986f720422ed47424b6f96de2faa91cd24b15322e4c5ef9255160240dc6ce9239163a32bc8d38b9324722c7471a924b206e3954641901316223b348478e32995f491486190b32222366291cd1a724962a645c98bdf24aa2c0471a8f73206e48e42928caf20262e8c5c991a724722edc925864709c22a645ef9255197e2c0481b8fe307863d940078cad1bae404c8e48bea97472e8c87c90372026492c54c8bdf24aa32fc5808b23169a460c67692931de2363287ccecd1c6636dc87c4caf8c8e) (ReplayFast.packedGroup 6 0x3ffa91ace1524953dfe7bf8e86a497492c54c9235206e36745c99245228232d457d8ee497272e4c65e924b15321ef484d8c1f24962f0c65e509ba136495c7498d0b1cf610948a94c1fa49632f43de8b93183e355469a800f03ea32b46d68bcd1dd2379c84d8d0918fa355c5328b171ac243bc5c991af1c5210947178e350c7a3bb46cc8e831bde03240198c749bcf068c5c95235997a43bc5c992352002379c0fa8f091b5a2f326f3d2351bce316c21290ef2002492c65e87bd1726307c69a8a9925423e945e18c931ade426c92a8e931b6a3abc6858e8f1aee3a845728b83235e3a148448dd29f4b48d45c98cbd183e492c3de92a117863e9484d8bd3253a425462d8e309bcf492c65e87bd1726307c69a8de72296409c005909b1dc24a749505235a46a38a42125235a06e36749229235213638bc9038e2f206e367492292351d662cb45c98cbd1a6a304c75d8367167a36b46f38f2c9d773aec5c9924b197a061454c8d351d4e454a596cb1d169e47ca903d095240e48d484d8e2f212a2f545a78b931d66492c54c8afb197a34d48ea8e3f165a3e645dc8a071ade06748379291251a090c89b5207963a2e4c65e8d35249606149038b3c9d7732f492590371b3a491491a909b1532480c89e8e3e9f0f35dc7c35235a46a32f45c9924b1d762a6457d8bdf24aa30147148db30ee21094745814517d548d691a8cbd17262ccc56c8cad0016492c54c8afb17be49546028d650a6e43bc8ea81f31c5210947178b1d030a3bdc75b8dd32002312c46e8de4a46b48d47148424a46b32f45c9924b1c5e38fc58e8185246932f6877924b1532331c81b8d9d202632f45d692551602487481b901321de2e4c9258a99183e41dc8d790011d0a34dc796800b1dc237d46498b5f181a36fc9258b93183e2eb4877900120ee46bc7428d371e5a002c7708c9324aa40dc809911f239242547179181084936fe6df864701be45747a48e2f221e109290ed245243a32cc5a78da51fd645046518f95201a2dc443a8b9b21621c240fd8f9f23aa420283bd24b175a426c5c98c1f206e404c8778a99200241dc81b901319ea024c7ac50779b7e191c83b8c9322ba38bc714842499272f4c3838c92a0ef2e4c0fa8f091b5a068c64d4dbfa4962eb484d8b93183e40dc8098dbf03ea36b478481a3193536fe2708a99254236fc77d84ad18b638c48ae4f0997262a0459e4de7a1de47ac5c94bada06e404c6ce8bad164232d49258a99206e4aec8094bada48a2eb46f38d8724962a645908cb51e1233d465e90ef172640047148a81084a38bc58e8c37226e041483b80931b362cd467e8f551c7e35e48cc4de7a4962a645908cb5175a3c246f39279095a2c747178e29084949e65e88b93183e30949258c9315b607d46d68c071a3649a26f3d0ef200147ae54091eb1e4d2eb65e88b9321de46bc5d690ef17262f4460f924b1532346c69b8e7b18da10947938e2f1bce2f445c98c1f184a49a456d4de7992612b4383915c975b301c0058ee120022d7e5c98c1f2496324c54c84ad0e0e45747178e7b084943be92590ef16be2f7c5d68b93182638a42128e2f24962a6481b8d9d21de49145af8b21196a379c58e818524f22f1c5c38cf91b0e2e5c7a08ad9195a3dac8fa4cf996fe2a6457d8cc716ba33e47fc8e2f1ce234245ea920321f638fc6bc8cff1bd539c684a83031ce12f1e5e38dcf1c521094717924b153240dc6ce90ef248a2d7c5908cb51bce2c740c28b931826361c7a08ad9195a3dac74286711b19373e6e78e29084a38bc9258a99206e3674877924516be2c8465a8de7163a06145c98d35240e220c84a9031168231344608e8b1afe391c55181371ed9373e61b91369ce306a47384bc796be2c8465a90371b3a43bc9228b5d24962a6457d8747165949e65c9924b1c5210947178a99206e3674877924516be2c8465a8de7163a061468492791a6a06743b68bc71b9e3a9c7b591ed1aee2a1471f8d871d063a1471484251c5e38d431e922919fa36646f68ce90ff23d2a5afd25516be40dc6ce90ef248a38a42128e2f24962a648c69255206e367487792451c521094717924b15323e0c84f9283163a2fa48094f83a136492c54c90371b3a43bc9228afb1c5210947178b931f06492c54c9255197e426c81b8d9d21de49145ae8afb1726356490e8cb316522dc47f58d6519464abc6bc8d6f21923a143948beaa193068c60990c9001641bc6238e769f07404c69a853716663aec56c8cad17d22c748ea8db306ea38fc7458d0b062a3e0c7418d7714c62cfa8c6d18d21292fa684d8b93249638a40c28eaf1aee1bdc5428e851d061c5c0648be8a1df38a42128e2f1b022e4c9258a99198e2164877909b24aa2d7c58091450c8e3d9484a8b5117023fe418191fb1a6e36d40058ad91dc232c47d58d6f22b646ec6bf8b1b1d4147ee5c08e8523f63634338913e9d4338bc84a8e3f22a23a827b2d24b228a191c8778b932136216460f8c2517a63d9456d81f51b5a36d468d9268a28b492c54c90ef213640dc8a290131726355458b8e29084a38bc58e915d245a2f4c6cc91a724962e4c0d18859183e2f04905800b20e63a528d3cfa503ea36b4905cb93084a38bc71a863d1b6a482c69b8ded234e116c74251a799163a12877d24b153240dc8a2901310b22e4c6aa8b17183e38a42128e2f1c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x49047e68e2aa2bb38bc8ae4e039c06492a8efd1df24953bf67178efc9ae335c49254e839cf63a0a6cbd2351c5e365a6f1ce2f1882378a8edce2f23b648d2667cccf1882448294cd2992469441e57491069c7f333c71f50959c5e42527f4cae91e6a3fa26eccae91bb13afe7178e349c7b38f49254e8b999e3a2a58ece2f16393a6e79a8ae91d3537b66f69234a2a7333c8a94def9bde48d28f9d0c323e64092683ce2f249638d431e8e871c7938168a5924b1c5e381488b8f6f1c6a18f469b8d071b0e46bc74387291c7a3afc70f8b691c5e35fc6098beb16e6298c58e8fff1e6a2ba47178b5d165242e48098e5b21293ffe9228fff1a19341e7178d37182638d431e8d8b1a0e3fc2686d09516a242e2638cc451f6d341e6838d7f182637a400591e09a0f38bc6bf8d0718e2298c58e4d079c5e341c6868a63163931c67ff8c709c0b492c71791171c6a18f470291af1d0e387471e914b16d238bc36186530e5234cc7b78e350c7a2fac8508e1f232e49148eb89391e022c728ebc6c30ca6475c3338b909c0b445c8a58e2f182638d431e8d371b1638147f84e4996ba392275fcc132326068c3b68ebea3af38bc84a91d71ffe2c72850cf3515d2428484b90231fee40545948dc0a297315c62c8eca9b3f38bc91a8e350c7a37ba702ce2f1c0a343c6098d37184a367c5e98f1d2295367e7178d0f182634dc6c58d0d163a367c5578211200238bc5748f35199e3dbc71a863d1c3e49141ba8b5d1a6e30945468b431c1a3eec5a28b49199a3b3c3b68e9b17b647548c74d9f9c5e2ba479a8d0d163a3dbc71a863d182634dc6c58e1f248a343c8cf8c251b3e36745958e9b1ce638bc6678b1d0532343c7349071217e34146858e3f13ca22a47ab4e7380164782702d0951c0a24e41088e73163938166098c7123c238bc58e909500163b5c6f44e739dae4002638cd07182634dc38f90bf1cd2002c8f04d07982630948f08d0f00161db468392689e3b49a43b650139c5e38d431e8f1d20253ffe5e98d0f1a6e304c38f8fff217d463e6a78e3e9657333c8ea91c3218638fc6858c889b3b38bc6678ae91e6a304c69b8d9f1a1a2c747b78e350c7a362c70f92451a1e358c6128d9d1a1638fc8ea8e9b0bda2cac5a78d0f1a6e304c6128e69231e0f5c865876d1bd20dd49348b0718e12cae00591e09a17353c6858b2b21ba1682686cc131a6e362c6b18e5b1b3a343449c8e731cd238146678d0f182634dc6c58c25227a38fc6a7917118862f6a739c00b23c134366098e5b127247846108d0d161e38725f3ce7317cd396e49c8d0f1a6e309483286f714da1dfc7348e591cb623045e48c43179d36767178e350c7a351478ece871c39445e88b8f1d1b3942d67528c59216a3642610c00b1bd230848004f1d9c5e2e4c71a863d1e3a3f6c78e8c9b182649da7edcfdb1b5a2f347438e1d211e45225c9c03d235d49de0058d7f007a37a266fcd4f16553ab601e91af1d5a34dc7424f47999e181c8a94f1d9c5e48d471a863d1e3a3d1c0d18cde9e8f3f6c6d68f0b1e8d3c7601e91ae99bf38bc71a863d211e3ab466f8d351c6e3a1c9228e1d21424052756c03d182635fc865800b1bd337d46228c431f6e40026ced1171afe304c6ce924b1c5e304c88b8d7f1c6a18f40d18e871c7a34cc6f48e6900163afa6cece2f1c6a18f47ec8ff11cd23cc288bcee7222e38bc84a8d9d1e3a3ab28eec00b23c13c766c391af17022a345a88f1c9d5b3ab47ed8dad23c136769258e2f1c6a18f47438e3ca22f445c72a8d9d1b0e46bc5468b431c5e492c8d78b69182638d431e8e851d0e34dc3948e1d1c7a2fac8ee87472362068c7744ead9c5e19a46998c13153238d431e81a31d5a432c0058e691d0e4a8c70e8b1d2142470c93b8c88a22f38bc9258e350c7a2c9c7438e3c964f38bc71a863d164e445c70f50379fb240dc7f851258ea244926cece2f2496304c6b18e350c7a3a147438d371c3a38f48ee90cb03463f646a290379cd239e26a2ce2f199e38d431e8e1f1a8a45228eec66918262eac5d4800b0eda41cc5f8846f03463a52574ce2f15d13cd679a8e2f9c5e333e73d84249ec71d343388d8c9937068c64d4be79a9a45c63b68d371e1645c45f350cf974a47248e9519d899a46726c4d1c11b12433c6c68b7f83662dfa84cd1771cb23f6a8cec45720493da63388f689653268c3a38b291c423a6a58ad0a11f962c546e09013169e2bfc4dd919d1ec642626c5d1930eda3cb25edcc8f179e2f6c5f851c9941a4092779c5ed1de542668e490989897307462583851c020c6c6228fb6a24b353462886af0a1e415a714cb810cce212c85c8b7318d537366e69234961f2c3c71484251c5e38d2587c63d1d0d2ba65748e350c792ba658a8e871c392c5658a8ae9161e45e279acf35188244927b3c4931ece333c6c54ef99702199c6354c819a5e0094608829b19024a8a724c74718d543ce14d8f5ca39347248bc4d519aa243ca586c3191ee9471e2fe91c717cd404e850915f202a404c58690971c913d364548f4d097a3be26c4c8d71b112dfe1068b7f1e39305e60b8e01063647727edcba917563f6a646cf7f21413bc66768a0d1de13e0671a863d1d0e38748504f6f9ede38bc71484249edf3f2c71a8f6e9eff3dfc70e4bc997ae3f547ed8bc91a123e0272dca6d20ca396c6464fff984a) (ReplayFast.packedGroup 6 0x40948e091aa9f6f3c9c75f863d1c0a3734766925d1bda4654700831b188a310c7db4b6b97d62dac89b4f07864e3c1a7d6d273169a3eb486a8b7f1b1947265d291c8a24f449c8a54fad823e235c86a51279722449c68350859ede3afc31e92451c3e3eb484251279ede3afc7028dcd1d9a18f48938c6d12722c748bb8e871c3931b67b78ebf1b9a3b3431e8c6d1d0e38745748ec522ee30ac58e8d6f035226ec60e91951896400260ecb69183931b675f863d1d0e4472893cb69216a3dbc75f8e051b9a3b348938d7f1272084458e8f2723822c3c5468e1d18da2d0a893d0951ede3afc7028dcd1d9a3dcc31e91271ede3afc7028dcd1d9a18f4742909518a2353461a8c111a7639fc89286af20ae32048e38beb2252404a742cb1d1d0a2c746a68c11212a34ec7b78ebf0c7a354451b877f0b4242fc6198d0502ae3a1c71f8e1d23aa2ba2742ce9b1d0a42546288d4d1a763afc31e877f1cd2305c8c990a50efa3c9c70f8d6518663d7c9228d7710920dd474185351e853a168ca8ec51d0e3872893ce871f0238745748ec5232a1dfc7348e0123261df418d91271d0a4654700831b1d7e18f47438e1d15d242549118f2722f24654734877d11820ed470d877f0536304469d928f20261bdc53691bd188a2f5c76c80451e0a403a8bccb4d238246ac86b90d522f2334c08f8131236a2bf46c68b9b1ff13a1658e8e851d3638841ba88cb1e4e2fbc6e94c1d9d4a34ec6e990010a1e30746a58d93170e36440948df71f2d44767b78ebf1b9a3b3470e8ae91d8a45dc58e91950efe38048c9831b224e47fc745911d15fe2e040d48ba0a23b3c9c34a806f1f7130ae57f8b4d1856409488e84571de63a6a8bbcae90532468457f8c2b1d3644748124c6d86ea2ba2742cb1d1d0a2bea762cebf1b9a3b3431e8ae91bda3b1490890249aa3314475f863d2326354470f8e3f23aa4912939c8d724e53a1666f91d51c7d2e465b48b911afe2eac5d48ebf0c7a3a1442c8c1518da3a14702917722ba3a1442c8c1522ee09cc5d48bab228e1dfc5f88db9001e2e9c8c4909516462d945c88d69153238148ed8b4d1c51457654c918922ba42545d48bab228e1dfc5f88b231cd223041da8ea904e6305442c8ebf0c7a3a1c8ed8e1d1df646b49288ec1206637b277dd0951b72003c1398c371ba63bec7d3900104ba47045a04c6d98da3a1c71e90db185e1dfc6dc8bf1001e44b413988591afe368c7918b89163944b684a8ebf0c7a3a1c71e82731532323470291db225a31b45a68c89164635a45d38e2899132c748ae8b8919123bec8d6906096832d047454e2997d646b47148fe9210e3d4a8c4d1471b72003c5d48bab0efe2fc413991889d0b3a147028b911fb2427484a8ba9175635fc8a7877f17e211bc5b28a991d7e18f469e9006a13b2ea45d58d7f229e1dfc5f88e690efa0ed470d8e0115323afc31e8e55213a11bc18d86691822488c80091db23823a545d99116a13b2c7484e8cdf1c7e330c1d58c0316023f8a84ed1db169a3afc31e8e87191a387457d9245213a405489d8b0125263bc46c64b8994c63c9a60bcc51182d3f6675f863d1d0e38f25c8cb911fb22e245c58d8c9fb3452c5b48ebf0c7a3f6481b8e0508de3afc31e8e8723b638f45a68c110cd239e41da8e011c3636241088ead2001362618d8b4d08de311462190b51d2a3edc793836d1b12338c6f64fd99532381475f863d1fb22a647028b631caa2a6475f863d1d0e476c6468e3d17262c7457d9245202a3dfc87f8a0d24b92d8e803909496cb19a469d919116ca2d8c7098d4d155e453c1da8e690efa3d7c6198d83109235dc7418c731f86355c6b381772086150458e4b91a29645dc8a38db9001e2ea45d5877f17e209cc60a9189216a42546dc800f1c020c6c5c88f270422310c63850db84e6305486d9285241e39e429b92b9249e1dfc7008db922e63b2c606800f1a5237446a086d325412e465c88d6f219945de75f863d1d0e38f27abc59705323d5a861d1c321863222939c20d1b1934f629b8d3d1d0e476c71e899f1cf239a4460877d237a49cc54c8b1d0b2e300c6618803241e45dc6bb8ded1f9e3a8c5d952739c7e055c93951bd9a7a1bdc49c91bca0af31446a68d3d0dee1d4482b4fd99fb2387c7f8919f1b2e39a49228c111a7619a4951923515f5401e5818cc71d7e38147b991db191a2d3491a92451efe427480a929319da3bc45069007200a49748e891072152337291acb03223a3224676864b23d12bee9478afb246a32225c9c6691a7630445a6846f25460ed47008e1b0636488c8008ead9b123a54671911786da37b2702ce0517122e2c6c64e059c0a452a82bc6af20ad381670291171ede3afc31e8ead1b0e46bc7438b930d861ca43298b571c3a45b45b58b7d226e31ac7248ef90ace2ba484a8b1d2566303c94c9012a2db2d5c75f863d17d645b477c91972026425457492b31e024a6458e4ead9c0a3b9c7568b55222e38146098d03202633c45a58dfc9d5b17a458e4b559c0a3afc31e91171a6e304c6c58e1f1dce3afc31e8b5519ca37bc7564b55a48a2d546fe4d039a6e2f341a686f700162b646568d02981f33c46074c8d9c5e32327c0ce2f1f013dfe7178f7f22752ba65748dc0a46b38bc85992349d8b48d47178ec4980738bc6208c031c6a18f47438e1d17be49548aa8e15248a)) (q (ReplayFast.packedGroup 6 0x2eac5d48b4d1c0a361475f863d19922ecc6b08ded1a5e3e6c3bf83b51b722fc4754904108de0ffc6af925f20863f74632886d21d12c9e5b48b26a3d747ac5b54ea598aa3a92593cebf164e37346838ecd1b8a4a2c6c38e05186e30946e98d871a66306438f8b812002173c25690bf1c020c6c6228c4318f1374e58e8ed723d6374c8fe8b0d1b19309661b8f6f1d7e18f47438e1d251630946998c191a1e38146c2908523422f3458e91eb2002374c2e78b1514da41943bf8e691c02310c8c98bce9b8b3afc6e68ecd1c0a18f46e28d87186e3dd475f863d1d0e387458990951b9a3b346128c191a1e41246e28d87212a3afc6e68ecd16a22f4c6128d331832343c7028ebf0c7a3da489f8ded1bde2d2414d905921d92d465a88f6f1d7e18f47438e1d1b9a3b348428e9b1d7e18f47438e1d2576404c5368e589d373a6c5918a6d1cb141268008c4f0b9e05ac6248c4518f20c6c7009049209e41945e98d449eeb2c747ba8d871ede42548a3908517a631bc6c38ed31c0931be74d8c6f2026310c6d74f75a3d6374c3608c8b1eea032418c8ded1b063a0c6c6829b19f6366c67a901300823d725e7c8c1179d2f366c38b811c094a2e7b78ebf0c7a3a1c70e928b163a46848428bcd2386404a5e6cd3318322f34459800b15b236b47708cad1795470e70283fb1ede470c22d8f4d1d3546868d08b4f23e63a6a945cd3318324a2c72a871f2002173c25690bf1cd23804005831b2196210c7dc4e55a51640042e78c251832343c72a90bd184e49a2945cebf0c7a38149458f691bd931be7028a2f1d7e18f467a845b18de3e446c18cdb1f26355c1d290f31bd92f3e5e78bdb201e31745eb896d21e92c8e8428b13212a404c5918d449cb3381475f863d1ed244646f64daf9a66306468788b31b5e39649134ed3945e2bbc769913f1b1a2d1480f83191ad5451e8a38e0496472c8c8e79024a577381495d8cb3190a40926e2d0951d7e37347668c251832343c6e28bd31e3a47826e2cebf1b9a3b346e28b1d1b1640048428c251832343c8f0909500163c746fa8b0722fe36cc7454d8b963a381475f863d183234cc6c58e1f212a30946878f63248a2f4c78e91e09ec728bc1ba8f63247542f66998c190efe1db485e4dc59d7e37347668c191a6618f484a928b1bda37147b48e049b8b400462792230b9e0c6c6e291c4a5173c2c14d928b00153da638b8aef1ed236327abd1cd1c7d3f8e1fd859716063f8c7ab8b7b1e492e065c0913e964f2c9c6c391dc964f47747028ebf0c7a3a1c8ed8c8d1c3a38f45939073163a42d41fd8ddf188a312461b9073163a19a45938d3318262a6470291412362068c23792651dd1377e6ea92451bbe3c7c5b58a811e4d377e4658ddea28f28bc78f5141a282451c5408dd2a28f0fec78f9000a0e719a46098bab175230b43bf83b517e2386c0d1846f1d2947765d58ba91d7e18f474391db1c7a304c8f091dd0cd21db48398bf1034611bc74a4e059c0a490c8a34e059c0a476a8a3cebf1c0a451c6e68ecd1a0e2e446c3863d169a2ecc86b8ebf1b9a3b3469d90991b0e2d3475f863d1d0e38748ce91ab21aa40944e08afd1f29426684c9084a1af3a1c70e8ded1a5e4264842919d2356435c86a90250262047c57e91b522562e6c90d50c39db622cc72cce691b723964460800f179542666c38bb318223afc31e8e871bda387414d90cf20263b6c4598e691b723964460800f1795451e5c8914721323814861914aa28f2e446c38e051d7e18f484a9147229a2f4c8ed8bb31bda34bc794514da29a452a8a3cebf0c7a3a1c71e50c3a3b6430c60d8bab175219a442c91470efe0ed45f88e1b1d7e18f46c38bb31bda0db474a50c3a3b62ea45d58d3b191a430c3bf8bf11cd223041da8ea90cd2361c75f863d1dc6267c29b9237176637b2771ca991b0e3b8a91bc36d1abe261491b4ee39d7e18f47438e1d191a48d477150c38cd2304454c8e792546430c58e50999d7e18f47438e3ca29b361c70291db229a24e45d98a991d7e18f45878f811bda387457d514d9b0e381475f91db176630445d58ba90c7a45343bf8bf108de30448a683b51c3619a46f6836d1d292bee57d90991cf12bee57d8ee39dc649125c8cb911a0e449c8d4914b216a3dca8d4d0b5224e38145c8914b1d7e3734766863d23523a1c70e51a99a0e34ec84a8bd31d7e18f474391a91afe24e45578211163a3c9c62b8c5924e63c045d991371bda0cec14d8fad23923b446b89012a35342546838c1b1d7e18f48d48d071aaa34ec84a8bd31b8e1c7c29285c51da1355658e909517a6306c6aa925d2392404c45992330efe39a46dc91930efa003c9558cdf253638fc6808beaa4bb341c69d8d0f1d7e18f492e8ded232a30dc6248c4318ae3164939877f20223c0489b91ab23a6464c6919025188232e28d4cf2723520c6c2fe8e0124662ebc80991c924b92ebe620914d232a44c45d74bcb979644bc7ea4f739d7e38146e68ecd1ee635fc49c8211163a3c9c3ef927316b62ce27b9cf73161e38727b9cc1b1d7e38146e68ecd1ee63edc69d91c9202622cc919877f1cd2464c460877d25563c1c5b54fb79f6e3afc31e925d1bda360469d829b232a1dfc1da8e6923261df48e08b4d1ab22e948949217204a35840988b0523a22eec5f68e3f1a2e2fac3c98c32a383404c66f8e3f23a2) (ReplayFast.packedGroup 5 0x3ad47a48c211bd217f478587490efa49a469391131ebe1cb47464f27a16a3c9a6d6cd3f164e2f546098eb115b607d46d69268a56737349598dcd1dda452c6e68eed17ce46bc5b48c131a6e2f7c6bf8c211e594ace8888b1c97cf4a1c6e64bdfa12a2f7c3a88be697bf2c9c69f8bdf1b9a4acc84a8bd518263afc31e8d5d1c2646447018def1e16002c56c8f1d1dc23d6c6898eb124fa333a6f1cb271bc648026d6cdad1a36301a6e6cebf1b9a476c8fc92b7163937366e68d071d9a2c9c647877f230a3afc31e919f1f96312469990ed163a2f8c69f8b2717c241ac87b90951922310c7ef8b0f17a238748d08c689a6734cc60c800b07ae3ba2624cb271a6630648c2800b0ade3ba287bcb271a7e2f546218fdea56f3afc31e8e871c7a42d469f8b271a664adc6878c1315323afc31e919f21ee31247988ed315de19c46c64f319e4e3cc495e90950b2e390c8f58b6b1cda35b45d88de9250238fa798cb2721ee34cc33492b718263afc31e877f0a963cc481a9281177a38fc74a84d9191637ba87bcb2721ee452a8fcd1f91d7e18f474391db1c7a42d469f8b27164230b4700831b1cd2002c3bf8669256e15046878d3318323afc31e8e871c3a361461b8c451886315c9348bf3223247847748ded21ba361c6b08ce91ed200cc6708ca71e4e47ac7b38d9b25023e7463c8e7516ee2dcc0498d6f1d16390489a51f9964e3afc31e8e8723b638f487b914a97bf2f7c5934b2196422c9a5f0cbe1164d34fe69f8b2697c72f8c5934d2d989e37b46f78d2d188a47e2593cb271dda3812593cb27198e3afc31e8e871c79331e6638f6f1c0a38e460d801f1b19306e60d8ebf0c7a2ecc6f68e871a5e0a6c70e90cf2186404a663ce051c72331c00f8d8c998f3dbc42c86691532331c5a68cf717a62c0c1398bab1752306c7028e391b0a3afc31e8cc917663e6c76e8d61026237b458e8c011dae3fe46978f5116da2e143bf83b51d4a2fc47548e1b20823c9c1ff90451abe3a6482188d521d12f4e1398e051c724254334885917a63b7400f8d8c9dbb3afc31e8bb31bda34bc76e4f6f9c0a3dbc8428cef1d7e18f463b8e871c3931de63b9025233a2bf48f44f6f9ede2c747028e391532358c6468e051c72007c6c64c8d991a3f8c9228dd5236e36326b1cf6f1c0a38e46b1801f1b19358e54c8d631d7e18f45d98e871bda323470e8afa9edf381471c8d631ede3afc31e8b2f1c0a38e46dc8f9a965f42145978d87022e007c7528f270b9e488c743911ca447173c6b190951822488c18d8e011c9646548098ec50c9638ec70e4b2f9c0a3afc31e8b2f1d0e38726dcc01f1b193e6e3348c110a82))) (q (q (ReplayFast.packedGroup 4 0x38f473c8e69118234e454c85971606387488491d51c7e328c92d8dcb1c5e3c328eccb21164e4a3c0c28bd51d7e18f47438e1d1c7a39e469c8e6911821df48ec8b271cf239a44608d39030a44cc8ed8ebf0c7a49442a28ded23fe1c645e28e8aa26744cc4418b6aa3b3491488a91d916d6476c49f8185169a3afc31e92511ef60b846f68d8724de1c648de4ca3a3b6232c2a28ca297ab4a3c75f863d1d0e38f469f8b271cf2343c84a8bd5182249a43bf528f95323afc31e928f1d0e3872947cb2123b63afc31e919f251e405489a91b924894a3e8ed8b21251e48ba8edcb2723b6378c8479185001634d46098ee91b9a39146cf508f9642476c6e68ebf0c7a467c847915ea3b7476c6e692b3250e444458e52b396da4aca943d2871dda452a943d2871d622a646c291af1dce35fc69b8ebf0c7a35747a3915323be353c8498f0a9d632db459392871d62304c54c8f2724063c9c8008d2d1d7e18f48cf8d87235e47ac679822b23fa38dc64c924517ba4052696cd2d0456452a696c16b1d7e18f46968ce5071e439a901c185240638fc661800d1e5a46bc8e691ea9e5b2c9c69a8d0917aa3cb4629876d15b243ec6568d791f0e44ca758cb2718262a647588dad15b646bc8f58f991ead3c9e5938d3f17aa304c6c28d37235e3c9c627816b07ca) (ReplayFast.packedGroup 3 0x34e476d88b3053643aa69fcd3f164e09cc6878c1517a23c6c9348ada97ab2f546838be31642476c75f863d17c232447c08efd1d0e457c70e8ced18ed2f865f18be11642476c5938ebf0c7a34e46848c11191e1dfc8358c911f023a1c7e58e1d18d240945ac919d242237b414d92a3163a469414c88cb212a43c45b550a39d7e428c8124efd97c23bf46ec863d233e3f2a5eacb21164e476c5ea8a9923b22c742cb8b4d16064a3c6848ebf0c7a3a1c70e8e3d221239e469c8e691182475492291151ef6496c8b98dcb202e38fc53283271bda3a0c8ed8ce322961fe47044f7b96d6476c7bd85cb06fe36328ead1db1642)) (q (ReplayFast.packedGroup 1 0x37f45ea8b5323b533ae5ea8ceb23b52f565ea8d0717aa3afc31e8d3f1d0e38f2683cd0723b62c9c8098ba51642428a593cb27191e1dfc8c288c10cf2) (ReplayFast.packedGroup 0 0xceb17aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080000000000040080010000000000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080000000000040080010000000000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact eq.mpr (j4.mpr trivial)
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
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b117 : plus l z d 117 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,103,106,114,160,175,186,235,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b80,b87,b93,b117,b121]) rfl
