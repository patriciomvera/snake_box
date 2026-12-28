import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 452637237995)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 57056031) (leaf 58039191)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4407763) (leaf 66526963769429)) (leaf 4260161)) (.fork (leaf 4407767) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 42280214599)) (leaf 46732801122309)) (.fork (.fork (leaf 4210971) (leaf 473711993635)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 57285435) (leaf 127005338443943)) (leaf 4391251)) (.fork (leaf 140204578824383) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1005271996146404661023355322390)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 130307497500845) (leaf 135805726941411)) (leaf 4342019))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 16516702610843853027)) (leaf 1188499817268446144018875940960)) (.fork (leaf 123709085556881) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 708149458509379421723259224078)) (leaf 69823350956063)) (.fork (leaf 140203907735727) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 48453926946) (leaf 138005018534011)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4473315) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 29 11 (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 85218258280459)) (leaf 4227373)) (.fork (.fork (leaf 135805190037703) (leaf 4506057)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 460020114175) (leaf 66528037642341)) (leaf 110512261111943)) (.fork (leaf 4473319) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 7147429601283)) (leaf 98416693764227)) (.fork (.fork (leaf 4276505) (leaf 4555257)) (leaf 4342113))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4407755)) (leaf 123709890928845)) (.fork (leaf 56908557) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 56695539)) (leaf 645)) (.fork (.fork (leaf 4243837) (leaf 87421711769627)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 625)) (leaf 53332287299617)) (.fork (leaf 4227405) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 841863304062557166928214507588)) (leaf 639)) (.fork (leaf 688339998553290462583100424198) (leaf 58384695))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 141304358904033)) (leaf 53582199)) (.fork (leaf 101715094462601) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 112706183602245)) (leaf 132507057627309)) (.fork (.fork (leaf 44964896879) (leaf 4440525)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 727958917284696616160911966214)) (leaf 121510330736837)) (.fork (leaf 4235779) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4374811)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 444985893593) (leaf 4489665)) (leaf 4227441))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 649)) (leaf 4325755)) (.fork (leaf 4211023) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1138976170883411369896697168012)) (leaf 4301323)) (.fork (.fork (leaf 54663675) (leaf 57432909)) (leaf 55827081))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 58384671)) (leaf 66526426882133)) (.fork (leaf 52212482138) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 133605898084451)) (leaf 4440573)) (.fork (leaf 1247920940039705221736103870584) (leaf 4473289))) (.fork (.fork (.fork (leaf 58384741) (leaf 5021876)) (leaf 69827243728959)) (.fork (leaf 51132727140365) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 26 7 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136905775440055)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 57465681) (leaf 54843921)) (leaf 56351433))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 438945358537)) (leaf 123709622509769)) (.fork (leaf 136904298930329) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 95118293082253)) (leaf 911196408632676376074215096368)) (.fork (leaf 4587981) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 53926305) (leaf 55040553)) (leaf 85218258313243)) (.fork (leaf 58384761) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 137997233135739)) (leaf 68725718556749)) (.fork (.fork (leaf 92918464454791) (leaf 53332287348761)) (leaf 4309291))) (.fork (.fork (.fork (leaf 4588005) (leaf 62126769446957)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 40266702889)) (leaf 99509896388659)) (.fork (leaf 139103322218653) (leaf 4243789))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4366867)) (leaf 136903762026697)) (.fork (leaf 69827243729007) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 12 3 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 123709890863261)) (leaf 4243763)) (.fork (.fork (leaf 70926889525313) (leaf 4555239)) (leaf 4407803))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 56154801)) (leaf 130304007577645)) (.fork (leaf 45636067449) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1025081454921766890906921844766)) (leaf 4210987)) (.fork (.fork (leaf 124802288099427) (leaf 109410601984131)) (leaf 5021748))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 96211495673871)) (leaf 841863303177095435342177665044)) (.fork (leaf 136901614297269) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 42951385169)) (leaf 54303183)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 110512261243017)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4227369)) (leaf 62128917192777)) (.fork (leaf 130303739076653) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 466060649233)) (leaf 70926621139049)) (.fork (leaf 127008828317795) (leaf 4555265))) (.fork (.fork (.fork (leaf 4374827) (leaf 4243781)) (leaf 473980461859)) (.fork (leaf 4276533) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 679)) (leaf 55401045)) (.fork (.fork (leaf 53565813) (leaf 4309347)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 55630449)) (leaf 822024830477183337389646970892)) (.fork (leaf 57613155) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 132506789388489)) (leaf 139103322218701)) (.fork (leaf 70925010313297) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1109271653573455062323789299776)) (leaf 112707257376845)) (.fork (leaf 55073325) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 127008962797667)) (leaf 138005018599603)) (.fork (.fork (leaf 453979579121) (leaf 54499815)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4374829) (leaf 130306155323469)) (leaf 53942691)) (.fork (leaf 141303956250817) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 50064736314)) (leaf 4530727)) (.fork (leaf 14844279480323) (leaf 42414448713))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 68726792429613)) (leaf 106114751766697)) (.fork (leaf 35738356211759) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 141304358969585)) (leaf 54532587)) (.fork (.fork (leaf 96210421899303) (leaf 22541666164741)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1257824460501553204927940493436)) (leaf 454248047345)) (.fork (leaf 693292364427837485998026178580) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 931005867666333557035696324664)) (leaf 4440531)) (.fork (.fork (leaf 4334095) (leaf 4456849)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 861672762837914890463374573596)) (leaf 452368769771)) (.fork (leaf 101716972740661) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 68725987057749)) (leaf 4227353)) (.fork (.fork (leaf 58384665) (leaf 119311441666201)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4227393) (leaf 114912724066501)) (leaf 85214231765019)) (.fork (leaf 110511187435657) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4473337)) (leaf 62129454227497)) (.fork (leaf 4276565) (leaf 4358465))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 35736342732825)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70926889525345) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 96210421899279)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4325683) (leaf 836910939368709853920291733522)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 67626072694811)) (leaf 138004616012003)) (.fork (leaf 29138736029701) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 861672761804897222335639683100)) (leaf 70926620958785)) (.fork (leaf 575) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1049843277800703140339202981928)) (leaf 136901614280857)) (.fork (leaf 140204713140347) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1158785629216065251710269030484)) (leaf 4587977)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 106115288703129)) (leaf 172))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 461630923525)) (leaf 30238650343447)) (.fork (leaf 100617059360903) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 112705378295821)) (leaf 45631544647683)) (.fork (leaf 57105189) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 443777786579)) (leaf 14844816416771)) (.fork (leaf 35737953558581) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 134702322327605)) (leaf 106114751783085)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4555261)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 16408554645524209763)) (leaf 114912724066449)) (.fork (leaf 56187573) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 67627683438643)) (leaf 129208120270947)) (.fork (.fork (leaf 461496689413) (leaf 4243805)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 53332287348821)) (leaf 1049843277800734667185996464168)) (.fork (leaf 70926621089897) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 43433863553039)) (leaf 5014110)) (.fork (.fork (leaf 56548065) (leaf 4292877)) (leaf 4391255))) (.fork (.fork (.fork (leaf 4506097) (leaf 14844950634499)) (leaf 114912858317001)) (.fork (leaf 4309329) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 51132727140421)) (leaf 443509318355)) (.fork (leaf 99515801968661) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 68727732084829)) (leaf 53331750412365)) (.fork (leaf 101716973494325) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 460154348287)) (leaf 4309317)) (.fork (.fork (leaf 42682916941) (leaf 464584073995)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 673) (leaf 127008828350631)) (leaf 130306960629957)) (.fork (leaf 128106594902153) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 70927023743041)) (leaf 53332690001951)) (.fork (.fork (leaf 132506789404841) (leaf 58384767)) (leaf 4210983))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 56875785)) (leaf 112713566560333)) (.fork (leaf 4227429) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4211043)) (leaf 29140078370853)) (.fork (.fork (leaf 51407077454) (leaf 4260113)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 92919001325703)) (leaf 4456927)) (.fork (leaf 4407711) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 119311441764563)) (leaf 439079592649)) (.fork (leaf 50601672770) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4391269) (leaf 86322064891931)) (leaf 4456945)) (.fork (leaf 871577492225609516479488393248) (leaf 4243755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 467671458581)) (leaf 4309265)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 138005287166179)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4489629) (leaf 62127843434573)) (leaf 131407277777123)) (.fork (leaf 96214716899371) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4522393)) (leaf 98)) (.fork (.fork (leaf 100617059377319) (leaf 55531042086981)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 54352341) (leaf 139104664461493)) (leaf 4555235)) (.fork (leaf 99517816021045) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 13745036271621)) (leaf 141304358985975)) (.fork (.fork (leaf 4276601) (leaf 141303419248833)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4358445)) (leaf 96214716899343)) (.fork (leaf 631) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 451026428647)) (leaf 69827243532351)) (.fork (leaf 58384725) (leaf 4276579))) (.fork (.fork (.fork (leaf 4571561) (leaf 121510330736797)) (leaf 807196751205625974773244248070)) (.fork (leaf 121506572230797) (leaf 1168690358751333830316596068440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4571565)) (leaf 114912724033613)) (.fork (.fork (leaf 67626206978075) (leaf 132506252353737)) (leaf 54335955))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4489713)) (leaf 4342043)) (.fork (leaf 4456905) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1238016210762704572061983604852)) (leaf 57088803)) (.fork (leaf 57662313) (leaf 4506087))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 137996964618331)) (leaf 119309428007063)) (.fork (leaf 4555177) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 95118829920301)) (leaf 99509627953173)) (.fork (.fork (leaf 4358513) (leaf 85218258296859)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 128107668906181)) (leaf 131407143362735)) (.fork (leaf 132505178595533) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 35736342749209)) (leaf 136904835801289)) (.fork (leaf 911196409186092210184164016208) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 40132468775) (leaf 69823216607263)) (leaf 139104127393965)) (.fork (leaf 455456154355) (leaf 95115071168557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53328528793617)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 136901614280873) (leaf 66524279119897)) (leaf 4268551))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 35738356146207)) (leaf 4522491)) (.fork (leaf 443643552467) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 141303956250849)) (leaf 137997233119347)) (.fork (.fork (leaf 70927023349823) (leaf 86322065875085)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4456857) (leaf 136904835915945)) (leaf 95115071070253)) (.fork (leaf 112711552868493) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 140202699579599)) (leaf 99517413531813)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 66528305913909)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4325753)) (leaf 58383297)) (.fork (leaf 1158785629363652716749034520660) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1109252612881106658073752371264)) (leaf 58006419)) (.fork (leaf 4292907) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4424185) (leaf 23641312026627)) (leaf 4440493)) (.fork (leaf 4342047) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 96216999387271)) (leaf 4522421)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4374849)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 66524279136309)) (leaf 4456879)) (.fork (leaf 132503030833297) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 101717107974297)) (leaf 35736342749201)) (.fork (leaf 4276537) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 43756789853) (leaf 133606435217507)) (leaf 96218475782191)) (.fork (leaf 4497955) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4309289)) (leaf 40134925950981)) (.fork (.fork (leaf 4571573) (leaf 127005338427527)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4325757) (leaf 469148033815)) (leaf 134705544077493)) (.fork (leaf 18143888236565) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4588003)) (leaf 53332555767885)) (.fork (leaf 53332689936415) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4538769) (leaf 1010224360840251973481320742936)) (leaf 1267728283084220674327277207680)) (.fork (leaf 473846227747) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 136905775325399)) (leaf 72019286728707)) (.fork (.fork (leaf 69827243728991) (leaf 99509896421429)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 69827243663455)) (leaf 629)) (.fork (leaf 66527500738601) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 127004935774343)) (leaf 124808194449539)) (.fork (.fork (leaf 96214716899367) (leaf 140204577906811)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4563499)) (leaf 103915996749877)) (.fork (leaf 83022322917507) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4424137)) (leaf 136905372803303)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1129071441495734758279226654792)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 54696447) (leaf 454113813233)) (leaf 55958169)) (.fork (leaf 121509793800269) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 58384753)) (leaf 43432789811215)) (.fork (leaf 4522451) (leaf 4374825))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 112707257475149)) (leaf 5218380)) (.fork (leaf 48933703852101) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 118210990497927)) (leaf 35737416605737)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141304224768237)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4374835)) (leaf 461765157637)) (.fork (leaf 129207986053219) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 762606125262424593148619816980)) (leaf 4260193)) (.fork (leaf 4530727) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 72018481422339)) (leaf 671)) (.fork (leaf 4555201) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 135805324288227)) (leaf 132507192058031)) (.fork (.fork (leaf 141304224751841) (leaf 657)) (leaf 4538835))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 445120127705)) (leaf 990414901474535384244131266576)) (.fork (leaf 11545476112387) (leaf 831958574674831012416107118608)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 57072417)) (leaf 133605897429091)) (.fork (leaf 141304358969569) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4407791) (leaf 53331750412305)) (leaf 792339655980340863884071403552)) (.fork (leaf 68727329169461) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4374793)) (leaf 57449295)) (.fork (.fork (leaf 66526426882073) (leaf 4268551)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4391291) (leaf 70926621089889)) (leaf 4276521)) (.fork (leaf 68727060930605) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4260151)) (leaf 4391267)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 103916265447477)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4407727) (leaf 58219437)) (leaf 4456953)) (.fork (leaf 70927023611969) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 455858856691)) (leaf 139100905971885)) (.fork (.fork (leaf 120407060602907) (leaf 118207768879239)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4211019)) (leaf 445254361817)) (.fork (leaf 137997098901619) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4506059)) (leaf 87420906365063)) (.fork (leaf 464852542219) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 97318389293101)) (leaf 4391287)) (.fork (leaf 4506001) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 62129722662957)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 55614063) (leaf 140203907735783)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4227425) (leaf 53286355050)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 48934106603545)) (leaf 4342025)) (.fork (.fork (leaf 4391239) (leaf 4473257)) (leaf 681))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 112706183602251)) (leaf 91819355463811)) (.fork (leaf 4424129) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4456895)) (leaf 53778831)) (.fork (.fork (leaf 4276503) (leaf 56515293)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 58384681) (leaf 767577834835439091427274276902)) (leaf 653)) (.fork (leaf 1228113899115946189564484649072) (leaf 4391257)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 139105067032699)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571585) (leaf 62125695688749)) (leaf 1138976170883411369896696709196)) (.fork (leaf 101716973658265) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4538781)) (leaf 56531679)) (.fork (.fork (leaf 35738356211743) (leaf 69827109511223)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1143928535577249675704961974350)) (leaf 51944013910)) (.fork (leaf 4489725) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 138004750229731)) (leaf 58384717)) (.fork (.fork (leaf 4489679) (leaf 4276581)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4325695) (leaf 30239724216359)) (leaf 4596271)) (.fork (leaf 473577759523) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4555249)) (leaf 4276567)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276569)) (leaf 4555191))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 4440571)) (leaf 140204578889919)) (.fork (leaf 95117218521101) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 990405230067978467210733617168)) (leaf 4587989)) (.fork (leaf 1049843277800734667185862017064) (leaf 56711925))) (.fork (.fork (.fork (leaf 122) (leaf 34638307581975)) (leaf 118211393167559)) (.fork (leaf 1223161534459014884902752075886) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 475188568873)) (leaf 139103053652125)) (.fork (.fork (leaf 132503030849709) (leaf 737863646672391243276268879882)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4538837) (leaf 1138976170440675999679115264076)) (leaf 4358529)) (.fork (leaf 4432411) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 441898509007)) (leaf 4522397)) (.fork (leaf 136905641205941) (leaf 4235779))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4358443)) (leaf 132506789159081)) (.fork (leaf 130) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 58384687)) (leaf 569)) (.fork (.fork (leaf 53330676293661) (leaf 70926889590881)) (leaf 4276563))) (.fork (.fork (.fork (leaf 55450203) (leaf 4292891)) (leaf 4596271)) (.fork (leaf 53331750035473) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 109411541508227)) (leaf 136904298930377)) (.fork (leaf 53330676293663) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4342109) (leaf 46173003905)) (leaf 1129071441495734758279361364040)) (.fork (leaf 52883652708) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4407687)) (leaf 123709622493385)) (.fork (.fork (leaf 136905372803241) (leaf 643)) (leaf 4309293))) (.fork (.fork (.fork (leaf 601) (leaf 45099130993)) (leaf 65427317907539)) (.fork (leaf 69823216672815) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 70926620958809)) (leaf 132505178546321)) (.fork (.fork (leaf 42686259806) (leaf 112705378295877)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4325659) (leaf 70927023808609)) (leaf 139105067163771)) (.fork (leaf 655) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 66524816023605)) (leaf 4407759)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 437468783299)) (leaf 4325657))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 123709085556937)) (leaf 4407799)) (.fork (leaf 4588027) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 47830836387863)) (leaf 136905775440087)) (.fork (leaf 990414902064898750246514917392) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4342099) (leaf 117110136348821)) (leaf 74225826193411)) (.fork (leaf 138003407855771) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 34638307647519)) (leaf 24740152582149)) (.fork (.fork (leaf 4227361) (leaf 47380054034)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1084509830141125496230477217846)) (leaf 469282267927)) (.fork (leaf 22541129293829) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 55974555)) (leaf 965653078595662189055595044870)) (.fork (leaf 647) (leaf 475322802985))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 64328745918563)) (leaf 4424093)) (.fork (leaf 935920755438411884356153589818) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 54712833)) (leaf 57645927)) (.fork (.fork (leaf 42334217707533) (leaf 931005867666333557036501762104)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 67627817787491)) (leaf 926053502972486242928262037558)) (.fork (leaf 76425118900227) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 802244385921482852506127581188)) (leaf 106114751766673)) (.fork (leaf 1079557465668652625655670014100) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4506083) (leaf 16516641038191779955)) (leaf 67626341195803)) (.fork (leaf 4555253) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 26941189365801)) (leaf 4227449)) (.fork (.fork (leaf 4440533) (leaf 4588033)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4522453)) (leaf 663578176264681548157429039108)) (.fork (leaf 127007083520135) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456951)) (leaf 70926889607285)) (.fork (.fork (leaf 141304358985951) (leaf 95115071037483)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 577)) (leaf 4260105)) (.fork (leaf 4522457) (leaf 851768033450251791294456725528))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 123709622395033)) (leaf 54494462076)) (.fork (.fork (leaf 130303739125805) (leaf 51129505521691)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4563499) (leaf 4555237)) (leaf 136905372803301)) (.fork (leaf 437334549187) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1049828770395719859609753681960)) (leaf 4407783)) (.fork (leaf 140204578660475) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4260209)) (leaf 53332690051153)) (.fork (leaf 4358505) (leaf 683387635040034771392100712452))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 945862961526514563876414799934)) (leaf 141304358772929)) (.fork (.fork (leaf 123709622493337) (leaf 58384705)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1267728283084220674327277469824)) (leaf 4473241)) (.fork (leaf 4325697) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 39058595863)) (leaf 56171187)) (.fork (leaf 99509896388629) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4440523) (leaf 58384737)) (leaf 871577492225609516479488393296)) (.fork (leaf 4243835) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4391293)) (leaf 4391279)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 871577492225609516479219892256)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 673482905652448238364382052364)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58399683) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4440477)) (leaf 4407743)) (.fork (leaf 66526426865689) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 123710025113807)) (leaf 125909315919971)) (.fork (leaf 123710025162959) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4972590)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 118211393151111)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 452503003883) (leaf 136904835670185)) (leaf 58384685)) (.fork (leaf 4325729) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 53332555735117)) (leaf 54876693)) (.fork (.fork (leaf 106115691372719) (leaf 585)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 140204578889967)) (leaf 250)) (.fork (leaf 132506789388457) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1084492905179650891422031331382)) (leaf 96217938911367)) (.fork (.fork (leaf 4374801) (leaf 633)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4538849)) (leaf 931005867666333555936184696888)) (.fork (leaf 58384693) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 140203773255855)) (leaf 1143928535060736335292688089166)) (.fork (leaf 64328477483107) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 450892194535) (leaf 125908377215173)) (leaf 140204444672231)) (.fork (leaf 4325725) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4292961)) (leaf 4424165)) (.fork (.fork (leaf 31339772813353) (leaf 29139004465157)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 118209782145159)) (leaf 67627683438675)) (.fork (leaf 4588017) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 85214097530899)) (leaf 40669405231)) (.fork (leaf 4522423) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4325653)) (leaf 911196409186092209084383756336)) (.fork (leaf 48856629288) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4292929)) (leaf 4506061)) (.fork (.fork (leaf 4473317) (leaf 1105924)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4489723) (leaf 53328528744465)) (leaf 111610833232003)) (.fork (leaf 4227417) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4358523)) (leaf 1138976170883411369896697167948)) (.fork (leaf 99516339658901) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 49796268086) (leaf 128107668906183)) (leaf 470758843163)) (.fork (leaf 665) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 131404458745903)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 57629541)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 467537224469) (leaf 57990033)) (leaf 87421443301511)) (.fork (leaf 4211071) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 2698708711537573147103288501221146424141955106)) (leaf 140204578857083)) (.fork (.fork (leaf 58203051) (leaf 4407779)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4587983) (leaf 4571571)) (leaf 4571537)) (.fork (leaf 583) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 132504104607917)) (leaf 135804250415255)) (.fork (.fork (leaf 136905775554777) (leaf 99517815234611)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4292989)) (leaf 70927023743073)) (.fork (leaf 4276535) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 51133264076869)) (leaf 127008023060679)) (.fork (leaf 44) (leaf 47245819920))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4505991)) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4465183)) (leaf 4309361)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 137997098901595)) (leaf 4506063))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 97318390276241)) (leaf 66527500640329)) (.fork (leaf 464449839883) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 57809787)) (leaf 105015105675311)) (.fork (leaf 4473267) (leaf 55777923))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 1247920940039705221737177874552)) (leaf 56138415)) (.fork (leaf 841863304062539150880236142612) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4555259)) (leaf 52229017165851)) (.fork (.fork (leaf 469013799703) (leaf 136904835899561)) (leaf 58384727))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4424089)) (leaf 56892171)) (.fork (leaf 931005867408065628105368862776) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 911196409186092210183895384112)) (leaf 906244044492244896076461097006)) (.fork (leaf 4571549) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 141302345474265)) (leaf 463241732871)) (.fork (leaf 635) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 911196409186092210184164016176)) (leaf 69826572574767)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53762445)) (leaf 4506085))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 443375084243)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58022805) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 136904298930391)) (leaf 48934106603603)) (.fork (.fork (leaf 113811198697607) (leaf 56924943)) (leaf 53002939))) (.fork (.fork (.fork (leaf 56367819) (leaf 4571575)) (leaf 1153833264669796396540917596242)) (.fork (leaf 53959077) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 119310501748873)) (leaf 58186665)) (.fork (.fork (leaf 4489697) (leaf 1228113899115955198962762645616)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 141303956299993)) (leaf 105015105904687)) (.fork (leaf 70927023825015) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 881482221023039860632889884708)) (leaf 4555181)) (.fork (leaf 137997233119323) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4440501)) (leaf 4473301)) (.fork (leaf 70926084153425) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1143923699357457876775989264462)) (leaf 615)) (.fork (.fork (leaf 4424177) (leaf 125909316690019)) (leaf 4243739))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 140202833862863)) (leaf 141304224555201)) (.fork (leaf 4522497) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 43891023967)) (leaf 121509793849421)) (.fork (leaf 55528894341157) (leaf 4522493))) (.fork (.fork (.fork (leaf 4407775) (leaf 990414902064898750246649167888)) (leaf 70926889394241)) (.fork (leaf 4424105) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 132506252353741)) (leaf 4407731)) (.fork (.fork (leaf 623) (leaf 7129)) (leaf 55024167))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141304224686305)) (leaf 653673446877058986333161201670)) (.fork (leaf 138004481728715) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4276489)) (leaf 4456961)) (.fork (leaf 65424633258023) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4227337) (leaf 106115557138605)) (leaf 4358451)) (.fork (leaf 1059748007188411278803332268172) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 70926084087873)) (leaf 138004481663099)) (.fork (.fork (leaf 53017886822) (leaf 4465183)) (leaf 4391281))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 127007486189767)) (leaf 4210999)) (.fork (leaf 53823291506) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 478275953455)) (leaf 134705812644067)) (.fork (.fork (leaf 4391295) (leaf 841863304062557166928214392852)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 34636696870927)) (leaf 599)) (.fork (leaf 4210975) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4309323)) (leaf 4407703)) (.fork (.fork (leaf 4292909) (leaf 132507057823917)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4260137) (leaf 42334217674757)) (leaf 101717107974313)) (.fork (leaf 68727597867061) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 26)) (leaf 1084509830362490931464203714614)) (.fork (leaf 70926889607261) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4292987) (leaf 1064700371882249584611597336622)) (leaf 31339772813337)) (.fork (leaf 136905372803273) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53689057392)) (leaf 68726792233005)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1158785629363652716749034913876)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42817151055) (leaf 119311307448473)) (leaf 140200686117039)) (.fork (leaf 4358441) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 78624276406403)) (leaf 45501833335)) (.fork (leaf 34636696870935) (leaf 53746059))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4342101)) (leaf 69823350956087)) (.fork (leaf 55530505150469) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 100617327796375)) (leaf 464718308107)) (.fork (.fork (leaf 62125695672361) (leaf 33538661785629)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53331750395921)) (leaf 55056939)) (.fork (leaf 96218744217647) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 131403384938543)) (leaf 46843117578)) (.fork (leaf 35737416622125) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 140204310323383)) (leaf 4522465)) (.fork (leaf 4342093) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d46374cb198de03946384caf98de28746384cad98de1b2c6384cab98de13c46384ca998de295c6384ca798de0abc16b4ca598de1f0c16b4aff95fe31ba651cc6f058a31c2650c48118dd327e5138c6e993b0ce46374c9b94161aec07b4c998d6e15742db8285127e05ba64bc84305c9325600a8c93875a14ea62ecc5d18b229bc01e85c9061e0c7c14b819d0e323192635cc830ad222cc50785e1149631aa63dcbfd12461b4c2bb8c8f17fe2fe45f985e708d631ec62c8a6f18ba2ffc5fc8297033a323438c835118ca11fc18f83a10b9212d415a8147192531ee187803d07da0ad418f814716660fcc63d821e992714ac10f4c8f91fa2fe46474c9191fa323e4b6821e991b31645378b5f16b60a5c0ce871918c5322e31185e708d62ccc01e83ed056a0c7c0a38bf70a56087a644c99b0cba0b2a643cc5914de0a5c0ce871918d132165d5866a99071afc1148c819902320c5548a6699072e145c384ff14561a3c1ad879099032aac5334c7f960228ca63ec30f07da11aa63dc52b102931e647e862312da205463a4c77830212d4349852b18eb0fcc5f6821e98e709cc0364c7193a231b2637c68918db1ea42224c6b98d62b5c5d68a2a98d72eac3354c69985e30d4633c45b16ae1eda632cb5916ba318e22d8c2d0f6d31866308bfb1245318618f8b59124630c422d4c5f843e2fd44914c5d9402316e4c18c5994de0dea62bc7210b0d31561c0858698a7154c2c34c518342161a627c9870b0d3136323858698970a6c2c34c498f66161a623c4550b0d31160208586988728f42c34c418dc6161a61fc25d0b0d30f62c3841f03a530ee2c389c103a530e62c382db03a530de2c387f303a530d62c3849703a530ce2c388e303a530c62c3858b03a530be2c381d903a530b62c383b903a530ae2c384690fdd30a62c380d90fdd309e2c38a150fdd30962c386c30fdd308e2fa86789843090433c4c1f8ee219e260ec4110cf1306e03186789833297c33c4c178fde1bfc2c34c158fde0dbc2c34c138fde224c2c34c118fde14e42c34c0f924a1fba606c2210fdd302e02387ee981329043f74c0790fa1fba602c5150fdd300e24f87ee98031d243f74bff8fde234424a4bfd8fde070c24a4bfb8fde26b424a4bf98fde0b2424a4bf78fde1f8424a4bf58fde121424a4bf38fde28bc24a4bf18fde1b6c24a4bef8fde0cf424a4bed8fde21a424a4beb8b0e07dc07d4be98b0e0f2c07d4be78b0e007407d4be58fde1fec1d94be38fde12741d94be193de19e25efc32d0cf12f7642b867897b713ac33c4bd9829219e25ebc9370cf12f562f4867897a708cc33c4bd18ec219e25e7c4050cf12f3602b867897970fbc33c4bc98cf200fc16b4bc78cf20d2416b4bc58cf221d416b4bc38cf2142416b4bc18cf2059416b4bbf8cf2181c16b4bbd8cf2096c16b4bbb8cf21e0416b4bb98cf201e416b4bb78c4203ea5dac3d501f52ece01180fa97632a3407d4baf81f6090c46f4bad81f6019446f4bab81f6298446f4ba981f61ffc1d94ba781f612841d94ba581f604141d94ba38e6619e25d0c38d0cf12e7e4588678973b0ecc2b380fa9737043c1d94b9991e60eca5cbc5a307652e560fc83b29727007c1d94b9195120eca5c7c74107652e361ce83b2971722fc1d94b89876601740004b8787661bec0004b8587660dac0004b8389aa074a5c0c13503a52dfe48e81d296fb17440e94b7b843a074a5bcc3f103a52dde02181d296eb0d3c0e94b7380fa074a5b8c9c503a52dbe33f81d296db0b7c0e94b6b8ff2074a5b4c49b03a52d9e0e98a9d0b0d2d960e9874f0b0d2d8e1d581d296c3074c4da858696bf074c167858696bb074c246858696b7074c51b858696b3074c1a1858696af074c438858696ab074c442849496a7074c293849496a3074c0bf8494969f074c4b58494969b10fc16b4b4b81420b5a5a4c9e905ad2d1e34d82d6968b0c0c16b4b4390460b5a5a0c9ab09292cfe3348494967b0b1c24a4b3b8fba125259cc49509fa1fba59bc4950bf61fba59ac24b09292cce24a82890fdd2cc60e9814b11bd2cbe0e9893911bd2cb60e985eb11bd2cae0e9823511bd2ca653f82d6964f062416b4b2592e20b5a591c62b05ad2c8613f82d6963f1e7c16b4b1d887a0b5a58dc9e305ad2c6634b82d6962f0bfc16b4b1590360b5a589c2d700f619e2588c2d7138619e2587c67b05ad2c3616b87f50cf12c2e16b80ff0cf12c2616b858d0cf12c1e16b81db0cf12c1616b80090cf12c0e16b8a9b0cf12c0616b80f30cf12bfe23282d695fb06e446f4afb933e237a57cc66111bd2bde15f88de95eb1f5c46f4af388ee237a578c0e711bd2bbe36788de95db1da446f4aeb94b6237a574c6fd11bd2b9e1b688de95cb237c3d180fa95c7237c04f80fa95c3237c4f280fa95bf1a6446f4add91be208407d4adb91be047407d4ad991be16c407d4ad791be00ac07d4ad591be29d407d4ad391be229c07d4ad191be156407d4acf91be13e40004acd91be05540004acb91be25140004ac991be17e40004ac785ae0d4c33c4ac582ea0b5a561c95f05ad2b0630982d6957f09ac16b4abd88560b5a55dc001139a237a55cc00105d2237a55bc02700012ad638d800095670df40004ab191420002557c0010b960eca556c21500012aae000841d07652aa6000807707652a9e00089bd0765) (ReplayFast.packedGroup 6 0x321e64386929cb331842954c638a9a318a71ace35122d2fce5998bf29caf285c540831e9cab36bc3c385d717120b92729c00309d21d42728c2e50bae1e1a727cc2518520d32726cd191846348c48c8da90626392e1d685ce9c9334445ea869d11b6391e44a8e4589d2000a721c31f12460fb470a4e419c5a37c271fcd5f0bd938f66198c3b187a116c18f89230c7e1d7c2668e3b9502285a700c4131c0138e63af89229c6f287c10d8da89c6b1edc44f87b09c672d3c5a980049c6303a4717c15b076938b66a38ba89b5f36bc6414e2b894e18cc1124e29875a1b4270dcb5d186630e461e845b0f6e386c4914d6990c226945998c7516ba35a42bb8a2506a230cc61c8c3d08b61edc491889f0ebe317e3d88a17122e22da63ac2010f2e09dc08b8c749ad33194266873908d615345998c791ad2179c62f4c658a9a113c31f889f18c9389e2668c63889e18fc44f8c629c4b294413b821e9b9b33bc6e64e239a821dba70ccd69063e30bc6ea85e71c32116a710c7cd107d387e186873497cb30ec5f2831e9b6314f425d4dbb990636ec6408db10fbd387615e8a209c37358c2f38e198c7e11ac26687389c2f1d7c3cb4e1588d6179a6d6cdad1361384e68c89189b63367c6d883a69b3f33b46cf4e1187ae0c02707c15d00e225f2637cd3518dd38366a5812e9c1728945314c7196f62e0c637c4310f1a31bc0a68c709c13352c10b4e07951e381617c8c878302318663082b518bb00f462e8c87061d37c606488ab1be22422701cd550c993806318813b097637fe39487ba9bfb1ca42098dfb8c6212ea6fcc0531bef372c3684df5992223240224c5b87da316c0614df3933a214a6f8c97902de0b8c6f64def8ae61c026f6ca3f19fe1b926f5c7e310d537a65078569098a25f403888e902ba20042bf84869bcf121c0ae80709bcb0f5c0c14be5986630f422d8c7d9246316463e85e69b5f36bc1484ba997522f945f48c2903b9378e6a6879a9bc3045c4d24ddf8f5603c43008a689bbb20542bb4c618462051c630846a9b9b020c52e8dcd0f09376e60983d29bb335642584dd78cde374e51882510e1a11246414c5f9baa3184235823118be0c7c29588151ba537565fd89229ba72ccc1f98bef124537465a385dc9b9f15cc0ea4dcd906e0cd26e5c3ad1269372627481449b332e846cc4dc799da073a6e2c2871b8723a40f3880111a937065b284229b7f23dc58482f49b7b16145c782d29b77283c2b484c51b731eac4748a69020e18044d880f09b1334e45f08a990786287c15e85cd001a36226dbcaa911d2041c4d880f10c0229a43d584c518d6186c6dac68f1b672e1427f4db1852236be534860101e226c46d6c10711d136ae41682710c7a2e8467783870dbe369c0e74d799af22a8a6d4cd4905c624fc674816a9b4f0ed46cb81c49b4b365449a4da3819a0f5c1d74da1877a056c4a34d9f9a22236a6ceccd705e6207c20b4d919a722f446c84d9b8c7a236a6ccc6df0389365e4ce81ec9b2b0eb45514d93906e28426c8c1911199363e0a284e90bfd36360ff88fb143e1de42a04d8b87ae112a6c4c8cd0a9e2f2a6c3c99d077936162b985969b07201c6364d81866a35fe41b821a9afb1de44a38a1f133a23ec1de81ff19ee199a6bdc6d11af30eb400a4d77878613a40064d75954635ce1d68a909ae3283c2f04c838382243c0d88c8297e72fcc5fc83f3043e25b408b4c6192462fec6188c3718c2358c3db8b5716ba35ba630c739099a0a5c31f830f07da31826b7c45b063e31646b6c30f07d935ae6b187b69ad30a5c18783ed08d6100c2f38a1712462a046188d67899a18fc22d4d658446032445589090f4e298c51285770c46323c25a83a108fe104c31884bb0e521eec09d82e49ac729bc38c4c5998b2067262dcc5b017135864598c82990324c46404c6d851631b26afc0af13e5357635183089ab720a425f4d59824a242a6abc5bd042135561f380349aa729f43974d51871622ba6a7c563035935364c886549a970aac3df4d4988c203426a3ca0b0d75351619188489a87138409f4d4187ee012269fca470dd134f61aa88809a7714740bb4d3992c2185269bc26f0f1534d621780889a67042c4784d318b3e07d2697ca870e7934b61cb88ba9a57266c32e4d2985721f42693c47301c534962b68c709a4706cc6384d21932a31c268fc65718e134761598c709a371f2c6384d1998e2110c33c4d1798e202ac33c4be197c231c268ac5b918e1344e1068c709a230f8c6384d0f806231c2686ca7918e1342e3958c709a130e246384d07915a31c2682c55f18e1340e0d58c709a030bac6384cff98e220146374cfd98e204246374cfb98e216746374cf998e207c46374cf798e20f146374cf598e2005c6374cf398e22a0c6374cf198e20e546374cef98e21ebc33c4ced98e2113433c4ceb939631c2674c68318e1339e1738c7099cb1d6c6374ce387fa31ba670c04f18dd337e5268c6e99bb1bbc6374cdb86be31ba66ccc6f006e0b5a594cb2918dd335e637873105ad33565068c6e99a71af46374cd1909631ba667c4e318dd33360a08c6e999724b46374cc98bbe31ba663c22718dd33161fc8c6e998731c439f8c6e998331c41cc8c6e997f22f46374cbd98de15c46384cbb98de06dc6384cb998de197c6384cb798de0aec6384cb598de1f4c6384cb398e2)) (q (ReplayFast.packedGroup 6 0x2ffe69782829b77335c0938b17049939565c482e50bae1e1c69781c11caa36ec4b283a69ac32c5c66b88a5081e203c1268e9d9d3a10da6e9c1071ba52ea66a388e517513b3e5d08c1d17be1b7c0e2836315bb37cc0f64c698f4a33dc4f64d699496186a762c94b1d8a1e1441b8681066a2e4276ecbcd17a22d9c4748edd019222ac48487a714c621844d28d691baa07046348ad915b62b747678d61099a13145ff8e3b05ca15dc369841314ce18c425d87290f7604ec3088b85170e200427f8a2b0afe1a3c243815d00e218d44be830d074e32142f08a4b0c360cac36b4c699dba032445589090f4e298c6b481c116ce37546348bcf179a2f4c5e88c3906a228946b285771c7238ec3e684cd107e318c5338c7504121ff44ae8daf1b6e0e9c19586d698eb3b7406488ab12121e9c5318d6916ce375463a8c3906a228942bb8c9117a631a471c87cd107e38ec2668c6311d2359430888010afe121c0ae807114da299c0e08dd119b22d0c2a68297037e1aac47e896d194e2f3c5e68bd1162237a476e80c9115624243d38a631ad22d9c6ea8c3906a235945338bd103822f3c63c87fd12ba36dc19586d69bd30e9c641897d1bd236bc53484c5190225743008c6b0ffa03c436b8ed911aa2af476f806d02b2140419d831114060a642448783082a10dc5878c7f10720c544bd880f1a4e21543628d451aaa24843ef80c306620c6c2e38eaf027221741eb84da9dbf29b46608ccf19a2331406181e70fbe0bf42e387070dce0cc42ec80cd066625dc0e682d119fe110263ccbd31dba032445589090f4e298c6b48c6916ce375461c8351144a15dc71c87cd107e31d426c8e3b099a318c5338dd119c233645a18ca7166e2f3c5888ccd15622ad446783a50e8e2a4c1888a0308a21224280825f161e31fc098824c9ad32d846b44c759dba032445589090f4e298c61c8b671baa31d41a88a2518f215da6e8caa914cd36d65018783161d31ae635861b1b692ba64a48503062211441408867049a01b45788ae915bd31b6301850298eb3b7406488ab12121e9c5318861134a30dc4918c35063e3b3c2668a81142e1d7c63a4c7f900e31fc6368dd1161d3b760e08bcd1caa0e9c5e88b8914ce0b942eb87871b6e0cac36b4edb9a6a185a76cc4ad1ac13b5e4308a629dab1f3426c883e9da71e9c4844ed195fe094a62dcc5b063d3b3e5ad8b5f18c5323e31184b5074203b4122818f060a00bc328892910861eec1728729191e12ec2bb86310da6104a766ce191d9731f46b54c6598ca31a2764c79508293b1e2eb8268991b13345958b2f16b62d7c6468c630d560b540618cdf03ad379e6f38634972334fc52e8b910be5317e22d87b7113e317a642ca0f0e6a32126b0cd6119093b1667786810105319e5f08d39119935b65b08c8d1ada0c7a6b1c075196a226262ccc3918660a5c62c8d6318cd3b0e6eb88e89d8337943a54ebf89d20f0a75ecd7911b531ce5948d39162e334425c8c729d77124467c89b69d6b34e466b8eb49d73356460e82c1013a293a75bcd59183a0b044f08a4e9d6b23d466785fc9d6733b446d8d791911365e1de8d9719113ac64ae87fc9d5f017c18d821e9d5b0a5c3554eab835222744dc4ea9896a39645fa821e9d4f2f84333815711993a961998a9718013a8e69688409d4306544fc4e9f979e34e45f08a91126a15ec40b8a4e98f734e45f088cc9bfb0eb446c4c9786a2381c122818f060a00bc3288929192e1eec63d8dfc98fb30b461a8c3708b631f418f4e9d8f2a0cea6e5cdcb11b136861718e8b14ba387444a4e5f979e064472f4e699a722f8452a8da11cd13a6e69c8be10a7e0274160857b149e3a666e4800c9d2f13146b0866a9d2b324c5484e93927e33a41d7875300060ed41998a1f057a2674080821b112a03a46f680a7047a351c0d28ba89c8700b43408a5c98c32ccc6304c8b9916390a748cdd516ae3862747c60305b139860d48e609c3730f44918c3b0bce386c2354d6996b235a2707c4871c1e0e9a746c3d70199386e61c8e1a9d1733a449f869c9c37386c5ab8b590f6e0c7c6b18be587da0a5c1874e1b9c362f9271dc8fd12da1e5c10f8bf517ee248c18f8e3b0ebd3a266718a9e97e71334227863f113e319a5ffcbfd12462ffc5fc82010e7211ac2f38bf29d0f350411f4bf397e60c7c540821f142e3a163af82769d071e9c0904e818622002c5b14e7f91fa15da6c1c5dd1b05397e5f08e5e9cfb304c60b86249cbf34e44664dd598d211ac20185e7142e37544918e5f063d39ee6a483b69b9b1a046e64e79966631841d086d308fe15dc1a88e1b18f139de6a48a9e9c7323f4648879717ea38e273aca8101b539ce59a8b630daa180c0ef4e718ae6078a737c5190ff9380670082e49cdb356c3d64e6b8c6220941324e159c2a248a734ca550a8136866d086669bf315d45e98df89ccf23a4400857e9ccb030c22d8c590d55373668e87271b99398e3c48d009bf3247c3dc8df900bd398618d805e9cbf2a0461b8e5d899a1edc72dc89f089d31a62a68297061e1ce41f684cd063e113c31f889f18d1390e25a8c870c460fcc5f78bf11c8538f670c8623096a0e84369847f0aee0d4447e8e3d0f2d31de2738bc9028538ce6a48e329baf16646eb4dd3838e374a702ce050049317662e865899070a446414c6198c231da703ce070585) (ReplayFast.packedGroup 6 0xd4425a8ed89c17382c1a84c6b98d60cdc1a84c97992e0a140b74db182de31846d84c5998b21a7c1324e8384ca3a0c7614dd785ca1ff47638dd69bff0b946ff813aa0b700e4335505988b6030c31f88329c6b38d422d4e5b81861edc72d88329d5b3ab40614e079c0e17dc28950578ee6144a742c9231d0a087a62ec923107e31742f34e179c2e248a82ac92300aa025a829c96d043d396672c821ea0a3011425a87429ba3011447e88c89cdf37447374b358f2a28a459a4b0f8f2a182c587504f8f2a0d12826c79510bd412e3ca8424a0931e5421b50478f2a0142822c79510d9410e30186d5166932fe30183c9197d41063018254a07f180c529503d8c0619ca81dc603018940e63018080a06f180c1ab50358c0602d2819c603054140c63018262a05f180c4774c3f82b621dc61f502d82b6282409c4c0182b616546004e6382b6398a5e5c15b099e2f2a815c15b0d9140a60ad8aa0a04f056c329502589d21ad409c502389d207ac6004aaf89d2275c557502189d2230a80fc4e908cd40761d683210271406e1d683c1180134061d680851a0140661d6868d155d405e1d687f6a02b03bc0b48b0e95bf03bc4488adea02703bc516501181de1b72807c0ef048d4036077880296c727c44738b62a01727c44aa8b0ea01327c4299500793e20f6a802c9f104e9400e4f886d8a00327c419f4fff8b2609b46804ffd8b2620d45e54ffb8b26263a7fcc3d70c1230fa7fbc3d709b604e27abc3d706ca3d5a7fac3d710162aba7f9c3d70a953fc61eb81fc9fdf0f5c0d74fed87ae04027f5c3d713413fa61eb84fa9fcf0f5c22f4f018d660c5c7804fe58d66219459a4f038d660e7c7814fe38d660a0456f4fe18d660e427efc6b312853f7635987e89fb71acc28f4fd98d661a927ebc60d07762d8a7eac60d003632fa7e9c60d0c5e2b7a6e0c60d04c237027e8c60d15093f3e30687f09f9b18343784fcb8c1a27226b4c7df08c61392640c7df141e32026d9ca2b0dae35a46d94fc9906e254c61f4fc7906e004c6004fc5906e273c6804fc3906e17345e54fc1906e12627dfc83703753ef614f8f009f772a947804fb990f637027dbc9571b813ed60b68dc09f671d546e04fb182062d8a7d7c1df16c53eb62c88b629f57120c59a4fa9868e32fa7d3c25f161d3e962108b0e9f47141c5874fa1879a3c0a7cfc9511e053e764b98ade9f37062c56f4f998a6a2b7a7cbc167187d3e561a58c3e9f27143461f4f91818e04e27c7c8ed18013e362168d009f1722dc50b4f8994a21e5a7c3c20113493e1645580c8990729a46414f839a7e193c6ae83350b06017c60689b69d3f356474f4d89979e362271ccd531c71390e69f8e429b9b34fc59b8c211b9931d66ae8c749d732f4c75c4f819a6a333c10985790c2d3a2e6978e8a9d1335247444f7f9a9200127becd4d0fa93dee6ac8a4e9ef335643ae4f779ab21bca7bacd5908013dce6af82369ee3354c0374f6f9a86131a7b6cd43105d3dae6a189129ed334ac2be4f679a5626ba7b2cd2b0cd93d8e69588d2958f2b1c28d4ca399461f6a7b0ccc101a53d7e6a286049ebb35343134f5b9a9a09ea7accd4d03093d5e57188889eab34d44954f539a6a17627a8cd5d0a8d3d3e6a4850e9e9b345c0ff4f4b9aba1faa7a4cd4910f13d1e6a4816a9e8b354c3854f439a5e11027a0cd2f014d3cfe6a985409e7b352c1034f3b9a7e103279ccd3f14b93cde69f823c9e6b34fc02f4f339a5e1a72798cd3f0be52abe55784aa9e5f35745354f2d9a6a05e2795cd5d0ce93ca66ae80f89e4f354c53d4f259a5e0c62791cd53041d3c866a985ba9e3f354c1f24f1d9a92075a78dcd5d06ed3c666ae87109e2f330c45a4f159ab2044a789cd590b4d3c466af84069e1f357c49d4f0d9aa61cb2785cd5300653c266ac880e9e0f2cdc4674f059a5625ea781cae311813c065b3883a9dff350c3e44efd99de020a77dcd3f0ed53be66ac80529def349c2b74ef59a560712772ccd71dc9318e5f08c629de72f9c6a887c09b7734e46dd4c8d9a923232768cd331da13a9e69c8ea698e334d46384d9f9a66367a727cd491c9d37b66a48dec9d77357475d4ef19a5e31a26e0ccd91b81358e6ae8d62997b35244708cbd0b1136fe6ac8dbe9b232f846c84e5f9a1a397a71ece791c793bbe7778ef10fde25042c34ef19de2074c4f585869de3125408f87ee9ddf3bbc7788495120a1fba778c1d30146161a777c7ef02a6161a776cbe11a1a318a775cd5906c53ba60b7897912113b9e27486369dcb34e4036828d0bf93b8e69a88469dc32f7c36f8ba119113abe69a84de9b3733b469982711b3535ce6b988d898ff2a4476fc3ad0f793ad64868b171d6937a628989090ee61e9a6d9c68f1b662aa45334ea18fc621ac20c8ea098b3063c630c2451c0f381c07683a118c20c3c62c84b51bd2188a6ebcdd711d13b661d0847e98d71c0c63cc0a9192f16dc761c55d0d6e324664884291d85323e0b98dd19ba2323c7668c969bd33b341a84dd19c36323a648c3f517120b92632c73918ca133273ccb5916c239e26dbcaa914cd36be6ae82d098eb337c17d854698c734e43334e39901a25fc0194c8b9a861702754c82d1d7b18f475e4c61896a31847548c8b12453af66998ced1a563af44694d658d0a0ea2766cb6116be2d6c7664c859a6a258a71dcd5f0f41))) (q (q (ReplayFast.packedGroup 6 0x33146688cb519ae2db4843873b03e60f1c00c8fd9200e402471d8b03208642941e78e029c77413c6c18873194a2a9c7d180211ebe38ec0a8907504093d6e73b8f7f091e3d6a764cc93212144e62d0894b05c63cdc6f6883d1c5932665d58e969923326464851379ca2375c8888a67226e36b46ef51379ca244dc82e90ed1b062af46528cd71ca22ebc6998bcd0c7a2b845d58e97095a243409e907b1476056428090030a9a31947e786a11a4e215455a8ab31902339c6888e551c8a225489c8895095a360c09e890d20f60cec7648d271e0a14047e88fcf02b23f744338cd71ca242146738d27198a374c3738bfea10b421444a8b5916e62dc465f90c71baa35348744dd59b0636d410c8fd11f9e37546968ce717fd37567ee8fdb1e0631bc2ed90891cf6142c5675085a10e421406785db1e0637545a78ce51fc9375665f8e7b16aa431c0f08acea2733bbc89c8b571baa188c8748c9118c235347448c991c16296482b912b224d44e631e8bcd1a66395472288951a223f3c7288baf1c323a0431191390c7a2f346998e551c8a22543a98d1119ce3f6c6c18baf0432448c8948f411a5a1b9c7818c711ba544e66da90e922522d047f251379b5a0cac6415135979a18f4688896520da44ce7238bfea24344846cf51319cae385a897c1371d0544b66719102a257129478f4eef99223f3c66b8b4f16662d547778e331faa385466286231ba61b9c7a08c991c1639fc6ee8bed20a544a66488d4d1cee32647059125224f216c82851258d0e3c7a891c8951a22339c68b8ced170e32b46618fc5212e1b9c5ff51219fea0eba88fcd83216e024c6da511d974642a288dcb471f4544665a68e80a22f2f3488acd131b79444e5e88d131b3544465558a6698d72ebc635510f92424292886ca3b169a1b1c2918fb3196a41f2885cce5214944261ec8fb297e715345f951079ace2d746b551059cb24142881cf7f1d12123c56751019b5a377a87fca3b0a9a404c6b38ead0052336c7dc50fd809a360a87dccc5219a0fa40ac8fdb1e59351e6148d469f1343e45b08b5f16b63e2470b8ec7186230dc71a50f9a1a22d845af8b5b1f16395c6178c351c6943de6b28d131a2a37ac87acad921e143ce5958b2d1e461d5c79050f199022eac70f50ef96622cac5a38528a1db2b645d58e96a1d72e2472850e999ce3cca873cb891f8d43868708d6ea1b32b646408e1f1712379c6ff90d8a1cb2d7c5ad90e39d5a3994870cc2d1ad5437e25c881f18b6388286ece6f1cce379c56c8d7121b72eac70f4db3970e36ca86cc6111ccd435e685906ca1ab342c5e68295050e434e8368d7518cd43465af8b5b0a9a389a867cad915b636cc70f8d709d2734fc6a48e929b4334fc49f8da09b1b2b8468b8d8c9bf3356469f8df89c9334cc6768e489afb34e45f08d7c9d672f5c6998eb29d8b308459b8ec49cd32f746a98e689b5734ac6998daaa19b335c69c83e90bf93a6e6ac8bd31d3539862908d3f1cc13c1e6538795001e3c1a865cb010f2a19c451950c9994e180c5498f06a18f32a430187650ded384e5b2815b140a384a78bcc2502b60fac78b50c5995203bc49e86f6a1872c0407781c91465430665489f10bde1bda85fcb0113e226cc51950bd9856164c4cb80de9e9b2b842c982f71e9942ee61583d708de037a85ccca90d66016c37b50b796021acc2448a32a16b329c30687471e0d42ce654860d08121bda858cb010c1a1f9451950af96ca20dc2688e12a15b309441b87371e2d42ae61588370f9e037a854cae1106e23ec7a650a7994e079478350a5994e074478350a3995208e437b50a196020b345194ca39592269c651509f96ca0c4c709509d96ca02ec709509b96ca1abc7095099984a00ec78b50979856196c06f509595c216ac7a6509395c2204c7a6509195c204547a64ba595c212cc7a64c699a5e1e3c28b8c6898eb335463a4eb790de2f4c75b4da797ae34cc6898ba119da34ac3758505120e369c1694eab99da34cc2908eaa9c9b2d943458e4c9d472e94751508f984e356c31d4e6d984e39b2846cd5709ed36765928d391b392f9e6a88be701a934f669e85d4a11734ec4754e239662388a743cb311d0d42265958d4f1171421e5958d4f036942165958d4f1331420e5a88d5b0ad5420669b80b0959734b456582e0a0ff335c69c8776a0fb335c69c806ca0f7335c69c8416a0f3335c69c824ca0ef335c69c85fca0eb34c44884be99a6204a26a3cd4717d2163a839cd3917c215ea838cd3917c226a2837cd370491376e6ab8ddaa0db33b469988da9b8f34cc6e3506b99da34cc4dc4dbd9a6633b46de4beb9a6633b41694d419a6633b42c24d9997be34ac6cc4be397c635045f587d8959f351c5678a3899372b3c64d4efd966e056c4ad8efca0d32cdc274860f1df9419e59b83ad04ce3bf2832cb37106e1e1477e5063966e109c77e5061966e05c477e4c8f91d2079c64786850e99374e4748dd303cd35964748c8f1ac937ae1d38deb0832150a641c3a7190603c43004e1f8382387c3354e979d2e0702750cea10381417e0e0830d071d41760e084c50ad139d618f8e75107d2f965f2831e9d8f0c7c1c98328990f0fcc022881511913b661f98351190e3b62761c3f3008a321c3a14ddd9bba0fca6f0cde107e531e61a8851318f228940334e0586a20114702847e98c3) (ReplayFast.packedGroup 6 0x32b45ba91031fad47e668a8ca1199a360c58b8ed11aaa3b548fc8ef098f341dc0ac833b208a3f8c7688d551daa3bc46a68a5918f143ee8f28a67175e382c4ea8c97194238a46498ccd1012353c6738c6b1b062c5c8748bff1a9a1b346968b970dce2e646e983e9132643ec6d68ddf1d2e0bcc9128d4f23f63fa46f28d831aaa3bec3408525244e205c8378c37186a314c7fb90e6a44b48947685233a4663d8a91acba1245e48ce75f8d0d001a319a918cd6700523ab2917c5051911465e8cb800ca45b14143668f6b1e1e307477c8975126630545f1522b927e0b8c5c84c79a1f6078463c522998421a0477e4ed58b6a2e6479a52279aaa37446c183e9199a2c5c73e92270a0241e46af8e151c2e3bac76a91fca44f3f3c73b8e1519ca188c64350fb87d22c5c83b90fb0a0232b47e78e76a44b25240af8fdb1f9e3cb46568e76a4473944880d101190148565d5921d1756394490a8baf14ce486c1959206a4433bc45cc8f36971b2e347a1521f9b920a9a90ecad11ca2482284ccba30866308c5e590929ebf04dc1478aae9dc71b9c7714e95979e343414386e718ce3a545ff521b9746339c5e78d0d17c233b431e920b0ea63654722920521522a4490c84331d4e3e4a90ad2151ca2375c6c18b19226e349c533832b156a2acc903921b095a482290dcd1719ce33b46888bcd0c7a482c72292191abe47946e78327239622545d18753240a0ebc5338abd18d63e1c5d78e0b1b6e360c58c8dad1bbe3a5c09e890d2436360c6d68ddf1d2e24346738a67157a2c643bf8a3b05aa44f48ff90771ba632d43738f41242e35346488e831cee39ec4fe8b53210d486e2a6921b1a2e339c6768d11179a18f49058e452432373c23c8ba30ea648141d78baf170e35147af8c211846439c7ca81bf063606a47308ff70b8e24fc4ff909921563e327afcd8323ca33b45e6863d24161d4c6d68ddf1d2e24345d18ce71a2e299c6528cd7175e3f0c58091351a5a290c3738c791ba647fc0ac833b1e06413c58786b9010e3d7a90dd13d0e0a1dd45328fdf1fc2400c7e78e8723fe41dc82a8dd3196a33443738f41242e35346488a590d9a3a0c73d8c791d5a021c5a991bb1ce942ae65490aa9ebf00847af5219984a30ac7c651cb983a472a8f0cba31012252c8f05217826e0a3c7fa52158d8a299a909cd712203440482e5211979a483e4b2920d8c7a367a905c9651b3d48266dc8e96a40f36b46415205982e30447e15203983a0dd47755201834e39728ffccc521993b8e1bc8ee29c4b3b1c71251fd9ba2188c8298bed190d47e66a691f9156a47ee63282d50e7238cc73b8e8919be39946178c5aa3f3374470a91f91fea29b482951f99ba20c6c82951f786363fd28facb4f16aa3ea28f9c1a71ad547c660e8eeaa3df41dc8f6c75720f147ae3c78bd11a223aa28f4cbd1198233346cd8e0e98d31e3c6348c951ec5479e8888db2a3cb36e487651e3886642a28f0cd5310b6339c6c651df97923dd28eecb4b2149476e8208f50a3b32d2c8854d9797b63bb41ac8d96a3af3ba47c251d599b23e8a8cdcd032335474e7b28add1eed47465ee8c631d4e061c5f951cfa1521d4a8e6c55707b23a028e5c1610b663baa8e4c557081e3c528e3c43b238b14bc5f951c3a00a1dd28e0d0a9066946fe8c58eeca37b32c46578fa2a2bb31948ae8d6ea37721143b68efea2cf2f4c6ef8cc119a233146668ead1b86459c70751b9969a3ee28dbcee115ba3baa8dacccf20ed46ce4f0896f17e546c644a8ef0a35f27844b79150a35746ac79951ad9af241b28d5cdef09a546a6176876d01963bfa713c54d0412229471351a78a9a2c9483e8ee50412389a8d2c209114a3a02870cbe5070616bc87051a3963a333477251a190122e8c6c6517399b645ca8cfcbe5030e02748aa519d99ee42a28cdc28718cd46665f286950c5245528cbcebf1ec5465664990e8a327306c8c8cd1b215d463e7a684d2a31b1b1c7d9518b9b0e424a8c4c6c7169a29cc66d8fb2a307336c8c15185a30a2f92709cf3f1c26251a8c3c9471836346c709518592de27848aa51838e4a3eca8c0cdfd1b5d35f66be8f3ea2ff33ac0868d8ca2f345e45f2517d9ce23d3467b8c62a2f72f3c6315179887614bc8aa51779c3a3cda8bacd0b18c545ce0708b451f6545c62ab83d922a145be04e818706d2455a8b6cb2518b945ae58b8ccf20f945a62768e7698ff31fc7a95167841644ea8b2ce291e61458e1049150a2c3155c1ec890321c5457e238915d99c63eca8add07d163a399c707515997ca45568aa8d6ea2af3994756915596ae35aa8a9cb17121a41ea8a8cd6b1acd453e0b18c6d2296219c83e514d93ba3c2a8a5c54d0b5e0e0c7135149a15e451e2c18f28a28b21545335143a0be399c6f35141966644fe72c8ddca27b2c6409e8f04a17732a485d4bfda1522a647b14bf99f0e2fe45fe8e84a2770a546a04c71984201fc834512997da377273cce7918fa188a891cecd0c45449e5908b251606383a6eacd131a812dc629f9072a10b26046a0507597ee3962701ccc11a1a341c5818c8f162e410e1f49078960739bc7334e3b995230ac1d682b701bd40267948dcb1dd5401e5d58e969fb32f4c3328ef89d9722941048eca9eb739dc7bf8f5b091e0d9c7ee8acea10f2af459184ad0efe360c09e8ab51e0a28ec486907b199a)) (q (ReplayFast.packedGroup 6 0x481c6768d1112ca18f472a87531c8a481490c8fc90866424a939cd4d0d9a39dc66f9156a4e3100c9328bfb1cad441e5ac91069d9708247658d66a4df1e3c6738ba521523afc0c68f6924db2e4c5ff526b80524542717c9d52329424e6739093215238bc0c692699caa45b65cb8bfea3db27540a79194a4cf1b9c5ff4e91895a44f270cce1916b23a426cbcecd1c36382c7698f851b2e30dc61a8e511b5a377c82e8c811c2a31945d5905984b23b4c7c2905d1ae2299c64e8e511d2e2e8c82c9207179a18f4290885523ce20b42828ef5235a2a6400a8cc11a1634147148dd71ba6390c47a85791a9a3c926cbcd971d9a386c7058ed31f0a39446d68ddf20ba32049338bab1d9a386c7058ed31f0a39446d68ddf20ba35c45338e971a2e2e8c8f68a3b20b2481c6768bcd0c7a148442a91e7105a14148d68ef51a16341454c80151bae374c9028d9511ea084c6e391b50b6645b2933cecd1c36382c9328c17182630445d58e5e97532a646bf874b1fda3d3c5d48f46a0b3286453351ed97e62d9470c4e5f9da63e147288d171746397c50c8a669cbf481c6768bcd0c7a14847e187530a5a218c92a906d0f32341483752658e7238526cbce2b2429489e9138f7a9ce72c645f988dd0e2645c47898dbf168a2d0c2078e7299e3331c67850578bca3baa8ddcd4502c2151471091bb1cd546be5af8b5b235d468667391a0a44f3a648394cf193263b42771d0130159494e60e847d1df13a166748d2f04763922619cc3d187230cc62fcb5916ba317c7c38b331d0a385c929521594ce2ebc90a4f4398463f0a76fca9119263b7c7a18cf11dc547f659991fca42b48547c28ed30da6104c6fd8dff0c22495c91392471dae360c7058b2f165643b47338ddf1bce43d46938ab520ae2ad469384131bf637fc3088e671bce43d48768ddf16562cbc7c28ed31dae360c58c832b1c1e34445e6863d20da486c1d78eb11b2e353442d893f1dd232f416a89bf1f9e492c80184bd1ba243cc29189fd23fe39ac9328dc29b2f104c6fd8dff0c22399c6f3926121e9415e8f38bd1174220b48f58f631c1e2a6400a8b1519263654714850520ae353442d893f1b2e3ba47588cbd23d20b544df924b2006374472f90cd87d247b48665057962a43b46ef86111dae3e1c7788d2d14861b9c5cc8d1721d2415c6e18f3519ea33046868d15132635549028eb11da241541f49058a4cb1b9c90b522d9efe330c6728de118421a0401690609cbf370c6838c930dce339c5ff4d9794b2216c3c78bd1105a2e842828ef503da40ac6f98d87002a324c54c8d930e963fbc6c58feb1d7e2e146c18d0d246a365c72f8ea7102e3bcc6738ba517fe10cc5cc922ca0b3058c4a490591fb61f1c637505996c243e482c92491d8d498e44a8f40a4c334445e6863d20da391444a90e8a4bf339c89a525d974620248ca525b8c7a41b28cacce7232a424292ccdff0c21489e90a8f851da6491c76b8d830da6104c6fd8dff0c22215450c925723ce489c5d78e0aa44f2f443088b5b16be43b47338ddf1c1e18f441691ad1982342c9138eb0a1f718645d0892721f5389671a8e24a0b315345af8b5b1cb630b482c523797a248da92bcbaf1c162b647338de721b5489e2828bd1105a2e8430c8ef5002a365458b92271b360fa46828dc2a4ab18f491d525397da3782721c5211c863984873525195de3ba286dd0db1ae1493e05b91baa49b35346bf8fc11f0a3b4c20990571c5a228c77485a11be1492e87c8f8924932fec8885247a3ca2ebc7055245969e2d547ea51ad9742141437591ad1de948ee685923aa48704c46da51f794da47da920cd7b1e6d3866632854d0806385470c8f8b186230dc5ae8e349d231534748523f969e2d5465f52159ca2485291ec809233948ee91d90d698f341b491dc3251a8146766448eb3233a2a6291ccc1d1f8548565d592152426299c91c8a67174648ec4168a67175e47947058c791432299a63cd2070c7a09c46768d8317a22e8c68b91e518d62ad42828da71dea1d2c54c8015240a36548368dc719ee34146aa81a9005a374c7528c2f22223e2c5fe8c9d23ca31ac40489d5192e31e474b8dad1bbd48ee75e8dd6a47321548f35139881644e291bc2711a163aa2913c63d19da2e845e885050c323bd454c801503da36546d38d9b1b8e33cc90281a90b6600b46008c2f186a44446b58f8b1ace416471a873914763884912c11b20f13f5e70e8efaa3f31d64116854517c52bbe5d18ceb13aa42a275ec82d17a2349c50c92071a163af263ccccf11ea3ad42bc8a3b0676219c2a68c6520663854792862302320bec64390591692339478350fb8a0a20f477a9019002944465fb8e851f0d48565d5921d1756488c90a8e5122222f3c6868b851b06484c6738ba323ce1e3c4168bfd1ec62024219874b153200540f68feb1b163fbc6c98c931b0e37cc8158bff1e66319c7768ea714862e6440b8ef3245944467288dd71b062c5c6db8baf23ca484c7058d1719ce2e8c88891e717a2299c3c7882d23d62ff47b192071a9e20244ea874b153200540f68ccd192e324c7148df31942141455a90fb19ea341c9028dd307d2264c63c8aef05e63a5c6d68dde95df341c6e991e515de36b46ef4aef9b06264c1f48ca1199a31ac58b8e9715de47e44a4815f18da3f6c7ee8fcf10ce3cb46378e3320f2) (ReplayFast.packedGroup 6 0x37947f48ff11b2a37d45cf8ebc9beb375c6678aef1432325c903863d217a371c8ce906f0b6606a440489df1bea376c0be8119242e34b47924de19da63e1470d8e511b2e21548f38a3b1bc239449478a19240d37866f08dd69b2f299c5708d96a54335dc63350d397a209c431e8d0b21a5365e36984131bf637fc3088d9725423e147698ed71f0e30cc5d08c5f15b22d6c5af90f91c4a399c82a92491bce3b1c70f8bd1105a38d4219914d16be2d6c7c28ed31dae43e49248e251f0e41547638e35086620b45e890ed17423c441a08f67153200548548d9519ee366c50c8e0e9e232d7c5ad8f851da63b5c87c92491c4a3e1c82a8ec71c6a10cc78890ed174248dc50c8e0e9e231414788514d99021e3c6738bfc9f171b346e68ef11f1e2e643278f3498bf4a847c28ed3175e382a619ced716c230cc7054f1196be2d6c87c924916c238947c390551d8e38d4611882d17a243b45d086191dea00540f68d851b2a40ac50c8e0f0c7a369c6cd8dc719f216cc788909ca2233bd4944c0151b0a36546e381a92511389687c924916c22d7c5ad8f8717ea30c471252a1a42a3b346cb92a122221e3c5d08e5123ca31ac5d78d1719ce2f4441691eb17fa49d47b192070c3a20241ae84af08661d2c00a8ebf1bca3fa46498e2924f2374c6638f6d1bae41bc58e8f8118be2fcc7fc92a31f160bcc8a692a69f173a5c6d68dde9f03305c60980989edb3fc47f78d8b1bca34347768bff172e290c5cc8ef31eda48fc7fc8bf724322ee421c8efb012a376a91fcc17182610e2888d223193a365c5d08e5123ca32945558aa917a244445d08ebca223375c66b8ccf22222d445aa9245247e220c7ce8f811ba6286490382711a0a3aa2888cccf1b2e3944950882d17a2345c5d08baf23ca31ac90a8c651d9a286490382710c7a4a5c7548f6319ee1d2c00a8bfd1b2a20242198dc717e63fe4951911102fa3e2c94f8c87164a16cc7104c8797422f44416929715562aa4643929d20f944664168bd1174233b4138863d04f214b46f28fc30e9625a477a4e5b99fe42a294bcc13182e33b431e92050a5a10e2954ccd71586329455492a89b5718f4138882d17a22e8436f8dab1b324a5c3a58dc7054a3a92643cc6b1f0e41541388cd7105a2b0c6528aa9190e45349538e5b20fa056488c9092990f335c5e88ac3194a2aa463286231ba24a8c70b8e5d1dca424c5a38b4b1c4236ac643514d99ae2b0c6528aa91dca1a1c1c1900321261a842d4914c9cb73b1c72e8d2b1abe207c25c8e751cb6082c76752a9969a16bc95252a799ae2b0c6528aa9185e44447c58e35253e2d34952d09320f94a8e6e8929322614a8671592149fcb2d1c31c8f1309b23f9294fc3830b5e38d294ed0031f313b266738fff10123b22941cd0b25054a6e2bc8f249e07032c1768f02a53318e478952979b2a005494ac82d1de94a4e5fb8df4a5232fd46fa528f973e48da946c82d1ec942f60cd8d0518f1378675a8ae59b723a5a8cbcbdb105a465c8cd4c8b826e322a7ffc17b10b63bc26cbca671b2e3e1476986d3082637ec6ff861124ae479c7ff88551746184473390ed15b2379c70f8c8119ce345c572817b0656383c6768d110c7a2f346cf87531e9e10cc8544fff9b2e3e147698baf1c153a3e7478826995b3f347e785291efe48b45a58cad19863ffc0168de09fff34446768dcf1bde3ffc8358f4110fe42f2930c17b127e4982880c3830b5e3a026cbcbaf1b2e299c72891e72202345c6738ba30656481c6768d110c7a2f349058d951e9e10cc848528b88f23cd47309289805a3e3a943c97f1e094a167228eab1b7a00b4811528398ce4a060068a911c8a3aac6de802d203549fe5e6906ca4fb3b54778518f9746339c4ea918f1b5149be57d9208a127056419d90b7161d38be5d18e2e9e871d4c7a18f4e9d97216c92e510396322434648c4ad20ed38be64b8c911c5d365e7289212a20339448808e1b10aa479a7a7c7531b2a391490292191f2d3d1e7a38f4f0c5a38b270dce51242542b67e48bef21593b365d58ecd1c36382c7698f851ca236b46ef905d1ae2365c5d19103240e3b2c7668e1b1c163b4c7c290931ca2440c9038dad1bbe3a5c70c8a3b0efe48545338ac31b2e49bc7159214a4df2f3431e921b1caa375c1d784ad1646379463e8e83051e231c4ef8d370e0e41dc6628dd29d9747ac8f34c7d8256137478251039d9a386c7058ed31f0a424c7288dad1bbe41745d18d9719ce386416a92151ae2299c5618ca51b6e440c1958a66a207479c3c7927b1bae440c7698f851ca2299c5598dd7186e36b46ef8a67194a386458a8cd71c2a3a5c6668a3b121a41dc179907917460b549328c35185a34bc76691f518fa3b2c5b6802916d2317462d86df1a2a49bc4ea8c97002211b47ad510399ae2c745e8882d17fa353c4ea8c97002232847198c7d169a338c8818fa3217e072a93dcce717b649d493b52799a0e499a93bcd0d1d4d49d65d1800d0e8a3afc854861d191149c66f98ef8a1273b3470d8e0b1da63e147288dad1bbe41746b88a6721262f445e691e70656481a849cecd1c36382c7698f851ca236b46ef905d1746365c6738d17242a35c48498ba319ce3b3470d8e0b14ce386416a832b23ce1e3c4168bfd1ec6353c30e843313aa0d7400a8c97192638a40088ca11c6649c49399220a127)))) (q (q (q (ReplayFast.packedGroup 6 0x2ffa8c3cc651abe389c9008f3f230e38828afcb4d22bd48567d182191da148062a692311d5a30b49004ecd9d5a337c6b3923108e246e282acce323713b0676082789f0f347c8045163964a3b948b1907c9be3353408c8df0a48f284c1858fbaa47b2e7c5eb923ca08733148215257964e45c47828afd1e153d6e7198f5a9c1720645f9529399a23b9483e80291d01363e6c78f3e9873391444a8e8aa0b32eac82c4f69974214147b45059a0b230e49498e0b0da6104c6fd8a671bfe184492b8e67248e39447c28c371dae3e1c82a90ed186a3b3490a8d27156a38bc86c8ce71fca4a4c36984131bf6416461c8e0b14ce37fc3088e2f21b22acc55a8d271cce491c7288f85242a2b0c8768ecd0656383c9408eb124c23ba46888ce71a2e2e1c61b8c391c163b5c7c39055186a35b45958b2f0da6104c7658c3d1876434424982d521de397c7108def245943466b68c3b16c22cc45958b2f165a43e4868924b1ba239d42918e8f103e32b47774fe5a3ce2e7c715927b105a2f4464b8eb11ec62ff47078a99002a07b430e90fd10120d7458e8c931c5237cc8978fe505aa3fc4910512f986a30dc1608ef911521ee47e34fe596c243e48688dd11cea2b0c5b08639103e43bc1b083ff200a3f92866ccc521993bbe25e8f0a9c5f349c94986d3082637ec82c8c391c16299c6ff861124ae399c8768c35186e215450c91e71c1e2e7c5eb882d1c5d4a8e5eb882d0c7a4a247b15245979e49da949cbab252530f660e81610b662f646de8dcf064e472c6248ef8a40f36b46414d979b2e320264bcb9f23d531fe8cd8d0318fd4a4e53390591da63e147288e1b15524a4c8f38b9f23ca31ac90a8ac3194a30d46168c371d9a349c55a8ab3192e38ac90a4c97905a2f4464b8bd1105a349c82c8a67186a30dc50c8e2f240d325e9118ce724f6367c8f58f631bae187487e880913aa481c00a81ed19ae325c2368b1d199a324c6f992791ba6482461e8501202649148498b4b1f5530f661e907720f20b548fa8d5f0eae37449518eef0052046c6b7912f1c4130f683c8c3d1abe44ba904c213241144be1608f7a9ddf339c54c80151b0a42a46498e291f16353c7328ce31eb530f683b90790eae30f2741cc9324f138be31e91109b3f2e7c3c78bfca46f2e7c91b5293a0b23b4c7c28a67242a21549118ed31f0a39445c3832b240e34446738ced15662ad46938d17186a30dc5d1929305aa18f45e68d9f250a1d4c44a8e2f174a43a493c8d4f1a9a42ac73b8cc31f194a4e7698f851ca234449408dd71646339c5618ca5155230d461b92931c562f3494288951d06319466b8d110e0a1dd4532900f216e402c5a689dd23ca2d9c61c8eef1f613a0e7418c7d1d2e36b46ef4e838c7a2f346cf83af1b162e8c6738e83225e231c14785451ede12bc5d25293895a3a5c6d68dde987725fc0cc8c3a987b31946e892a31c4e388261dce211ba14a066888c35186e2f5494092769d1f35347f88e8f21e5467667f8bfe95cb061c71051e39a424192948c86f1dd54a8e94892a29fff03d47ff8c952519434e0c890d29ba34a4470b8dd0a3fb337485352a3a3fa4a8a82ccbab20b1365e6dc905ca0b3416453351a396963e8a8ffcb1723fd48d65ed9234a5072f5494152a197b6340c9508c88a43b332494d5059a0b2487436984131bf637fc30892572346479c90a8d97248e39445d78ba10f1e3e1416a86d30826382c5978b2b19ce2f444168f6317fa005430e835d13aa324c7148ee9002232f46a69220a3471b4c2098dfb1bfe184490e905923462ebc688896519da345c6738ba30c7a2f348f18d9ea347468c8768e670656383a8d1cbaf1c15463e577818d02f6463c67c8e8aa45b385c9165059a0b2487436984131bf637fc30892471ca2365c766921523462e845728bd704e2467461d8c3d105a18f49448f62a33b2b941388bd717423e1476b82d50da6104c6fd8e0b165e2cac86c8d17105a18f4282922f252e46743a5880913aa10cc7fc8ee92526004408c8cbc95cb1b4c2098ae51bf643b486c8e671432383a572cbaf1c153db669691f6a223141488851a38c22495c369841323ce468c5d78e0aa34737ec42a90d8a4d7455c668907d1dca49aa93acb15199a243483b4ff196562cbc6a6893f197a3ba272fcbaf21d2382c6a68b2f165632f289acdc31bbd416671592149bc30c6c79d521d9b2e0b5490a8ed31f0a386c90e8ba31bc2488c67390591da63e147288de12446339c90e8b55169e2ebc6528d97226a486c1959206a26b375c66b832b1566481c7d49135198a1b9c6e95059a3ce1e3c5e8882d17fa353c4ea8c97002232847194de19da63e147288de1243a36b46ef8b391b2e416460b8c131822397a6f0ce2b242948767698f85243a39448f28c6b175e48546cb8a3b1d9a37849118ce71fe22e7c3c792751c56485293acbd1105a47ac93a8f6317fa481c3a580151d7e1874404835d095e10cc6f28fe9192638a493c8dd32346339c68b8f6ca347375c8378f811f264a4c8d182f315c9468e58e8cc715562aa48d190772552084c56f8fb09beb24349044ff19da63e147288de12446339c68b8e1b175e479c5d1832b240e33b46888bcd0c7a482c8f1c75323c63d3a6f0ced31f0a39448f28c6b1c36365c12c8ecd193a21548f38b9f0c3237842828bd1105a3bd43a58a99002a) (ReplayFast.packedGroup 6 0x117487c8deb082637ec6ff86111cce379c82f8c6d10ce0cac75a8d6923ce0c6c2798a35173e35ea97ccae11f354bde5a48aab1552333457f816321f22ba297ad0111f554bce9798e56a5e330b46178e5d1cad46969628ccd18da219c0b190f918ca15344a48b5716ba4b046dd9101234a38849798e571ace3ab461892d125e24142979cbfb17ee3852978c16309e628d41789186a5df1ee4290889d17b2472c976cda51b8d4bae5ad918918ca37aa974cb2b166214a2973cc6125cb2d6c5af9150a5c711f4536901ca5c335344808b9105c636c296fc32b14cd4a5630c9294a5bb3efc6c98be310a13d1e48d82dd1e8d44c65968b2b1e414b1e9638bf517ee4b6c8988b3318b643946f552dba58a2fdc5fa8bed1bba3b646b692d0a5b322a43409068a5af2f3c5fa8bf708fa4ab460d81871ee92e768f3832b14cd42ae536831b20492ba658b8d3915d135f65708d7c9ac334e46ac8d6098ff2f3c1438c7e9fff1e3c7ff51a19aa64682896ce3316b644b2754c27117a23aa2767cd2b1ab23b3a886cb230b5e4432866cb17219943165aa90c4a12f32a484b50c7959a431a859cb55216543065aa90c0a1472d5485150b9959a42e25d3cba7215538ee5d38e3a97c730545ce8be2959f2cbc5a98ace99372d4c5978c9aa5ab4b1c62e90529c2b4b1c70a9052a5a7317431152d19c2a188a8b3ce6722cd35ee5e88d7aa4c30dd49304e939a5e3a4a6d0cd2f1b4136366a98d8ca1a71e74869522797ba489a88cd1191b054a5e5e69296a133346484c4ed587c23b528bfcd5322fd2ff65cf8bfc9bf301cc6fc51b78dbe46da91ec34124793af668e8ebc9b9b14146e6525397a6494a6cfcce71b3d3b265d18ec8a15b30945d790aca35b2f5c8d64c7d957e31f2634c4c318d148ce5ed9232a4372ebc90d522f974248ba8d4c6a92351472658d91c8a29b2f6c631523586b248d2967cbcd24a9472e5ec91caa2e7240c8b95085979a4212884cb452211366e5eb8d9aa0872c5c821505588e241528cfd19f0e7145d65ea9174a4772f5491d519b979e466a8c9c79d2325435e5ea90d6989f2e243668819186a30dc6278bc318320b047bb85e5126a3f1c6fe92ce989f2e2468a86cd103230d461b92cd189e3a945e9914ca59f171c75d4c4f903208bc0e68f79189e3aea966c8191446171c7bc8dcb1d754476673843322393f969558fe51db144fe9628bf117ee44fa965d2c517de2fd489f5075a556188c83a8e591ade2fd470a52c9a58a153470c8d670c46395c5f88ddca58f39fc962cb8920b14b0e2d992b4a58333440d38dbaa57f0bcc0be8ea19ad22eac750513b979a341489d52bd85824ab295dd175238b3a9c8e252b9a2fa427295bccd120f14ad65248e24a347329c8d152b392023ba2958c1991e254abe60e81611dd5456655d8ab91f4546de5ef8c1d236d45565f288190f3a4552788cb4b1e21434e68d8c1b20112ba6636886702be335c574924320f131865d78b3318c241d472c8bf522b2434a8eacbaf18c2434c73c91d518c937ae5d790d2a37746ec70b5187a30e385a7a1cbaf1e853d3e5d78f4e9c0b2ebc56c82f31c09416e5d786d31c0a448c8284ed9975e3b62710ce211c2d43e687c8e169d433a8482d4d659aca37aa61fcbaf187d3e4e5d78f929f2f2ebc7cb4f95975e3e527fccbaf1ff14ab65d78fc8a5572ebc6304e579cae385a572ce1718ca2b945f951079c2e395c8b78e212332316a8cfd19f030e0274883529d96b22d748714c8791ea436a8ecca9523b14196340906498e334946385291983a4a4294fc75317d54a9e4379050a3072d148c14e699a1a39a2839c28720e53c4666e831d077e4292678cb1519e137466e88f28a29b347460c90089c6b20c43278eba9d8f0efc65084ed19ca39da924cd791de935ee30c882d1e6a35ec77a4e259a222faa8b4cca10022337c48091689b9b18646e64c5f9a263aaa619c649081e3c22947ce0f17ae36f25c5cf6717163222603cdaf180e3ca26edc2951d5d3af62ad8d151e5145ae0be916aa5532f44138863d1b8d48863c7928ca3cb2d0c66e910e98d72c5418e8cf09c5b343c37a8c629bdb306c7bd4e4b9a3a1d9c63887511e512dc65e78b70a02f405c7258e2d1bd93b4e6b88e1f1bbe4172869cc611c2a188a6d9ce9720ba35c47f890d31b652b5e56b905d1ae248dc6d94bf9a0a22fdc72c4ed796662e2494090589c2f100c70b8bf51dae2fe482c90531cfd385e76b8bf920b2385c73f4ea19aca3a8276bced71da63e1463590eba1d647927f8caab14cd49865e78c1d0cca4982656c6f522ad48b65de8bcf24aa36545488d0b19da2e8c5d78be11e8648b45b84eef97c22f3c6768ba31a16360c7e1854f18cd3bce6288ef2a45b2f846858bcf24aa3914676921917461d4c9028dcf0c7a2ebc5de8c211e863f1c0df8c4724593a3e533885523cd39d67f18704a097412c1e34dd1a0ca160a925d06701ad46ee3828fe10efe31942a291bb05da39aa916c1a91cbf0c6c7c850d19bf6434450c8a66a1a337fc30891431ad243448f3518ba31631ea898cb33226143461958a669c3f36b46ff8eb0a4b3496470f4c3b97323cee79d89591e69387e70f8e671bcd47e634091f8a4c345bc91352819d8641447f2cbed1cb1489658b90ed1bbe34146898dc321ca0fa49124e2fa3221de479f4cfb99f6)) (q (ReplayFast.packedGroup 6 0x4682921cd691902479c82e8b9f1d52383a575cecd15d62bb483d91a71962490a80bce2110324be45708ecd22a60bcc2568f5920a20cc47dacfb523ce2e7c3c791949f6b399c6b8905d1bbe383c6e1812d1d76001c6f7896521d12c2e5668b1702c6319497e90f912923a049798c6d10ce41145708ecd121a2c2c7da8b89258a2b84766816318ca4bf487c91a51bd6104c6fd8dff0c22399c96492f5252640049798e5d25a2206497c901705e612b48288f5906623b741608e150b8e3aec3a88e451b9242147bb8e0f0fce352a80bd2c51712058c94992f918ca4bf49798e5d18da219c87c8949159a2b8476692c925ea46946f584131bf637fc3088e6720024b448a9910120a2405c5c492c502c6469463292d112924bf487c8ecd18da219c56691532202414458b890d20ee4a4c9798e5d25924bd46f584131bf637fc3088e67186a46e41988e1517124be440c8c6521f246946f584131bf637fc30892fd25e615342e38a231d761d447228dc91d7a2f0c7bb87e722ce41746b88cbb14cd405e80b8b89258a058c8d28c6525a2252497e90f918da219c56691532202414458b890d20ee4a4c97c92f31cba20646f584131bf637fc30880690a9a0cc476e82c11c2a171c75d87511c8a37248b38f7720ba35143f38d71227a479a80bcc8120ba383c5ec8dbd1b9e0c9c75b4fb59c42389c5a28fb49a9741746b891e69eb3379c82f8d691902479c82e8b9f1d52383a65dcabd23cd46e65c48de720be35a46408a6720ba2af47078dab23cd4be68d28c6508ba385289ad13520b93af65e98f74961732d45b49078a5272b3458b816318ca4bf487c89491d024bcc63688670a9a40440af8cd724023ab48218cd119b64a4c85c907915e23b345738aeb1faa2c2c7dc4ecd82c643e46db89491fe23f8a566d2c525ea058c63292fd21f2252474092f325e246946f5841325a236dc636854d2022335c6c190a1169a2b347c28ecd258a058c63292fd21f225248d292d11d7a4be488084f320a14be60b18c6525fa43e44a48e811b062b347c28ebd234a37ac209901120aa17c47744ecda4023ab47668cd119b63ba497c91b920a2353c408809319763d6429b90a71f553d66962816318ca43e48d28deb08263e1477492d120a232ec2059045129a01647ac894b05c6352c35690171e5e24d46aa8e4b1bba30846928efd0cfa04cc7204e4b9aaa058c63292fd25e631b465389211f4e38845888c1d23663baa65dc40b02c631948d292fd25e641144a6901118da3d4470a8fab1aaa24846538e211f4e05841718c1d23662c4477589351c52405c26b8f309d7b2e240b18c6521f2360c8d28deb082637ec6ff86111cce3af45618a669d7b058c63292fd21f225247408d83169a31b46db90a102be335c75e8b111b6a32945334ebd9712058c63292c925ea400497e92f31cba30d48d28ebd1976388460e881904160b047ba83270bca24d46e78dfd210a3ca468e8fc699774b145668f8502c6319497e90f912923a046c18b4d18da36dc85092f31cba46949688deb082640440af8cd7164a389c6da90551976329c77492f91bba414453b82fd1c953af60b18c6525fa43e44a48e811b062d346368db721424bd4964815f19ae383c82e8c811d7a38845928db5194a299a75ed2c51b06058c63292fd21f2252474092f31cba46949688c1d10320b0475e8ddd19c2385497c92a725ed3af62ad8ebd1b963dd2800cd151a262b266408e0f20b92b365c4816318ca4bf487c89491d02360c5a68c6d1b6e428497a92c919ae39449098d97240e299c6528ac31f4e2c8c64b91e6a5eb4b140b18c6525fa43e44a48e81234a4b4485992f519c2453c6ee52f595c2058c6db90f918da219c82292f51d6a2b3297ad2c502c631946368867199e4bf497991a71c4243e44a48e811cba46949688db702be335c6c192f920a24bd483b907f160a48045648fe320023274533500182be2b24437816318ca30748d290451faa428c2bc9001208a192c6a68f25193a299a800d2f71c2942ce0b18db721f2411447a89d9159b3fc47cd4ac995922b347ea52f599ae057c66792f52166058c6db8c6525fa40048088fab194e3f545648aad154e299a556c64115594bd60b18db721f241144a48acd2146084c7f150b3994a32747ea52f9969a058c63292fd25e640448a586c71f714bde22e92cca5934b245334c0784fa346c68a8331180d453e8d28c6517da38528d2cc6525fa4bcc6188c3717e54b260b18c6525fa4b2496291a502c631942a692f125e6397461b92d1229e414497b8e2125f242cc9188e1508ba4bd2859c16318ca4bcc8d292f10a9a359c87c8aab1552333458e8aff18da219c822815f19ae41e4821890d21663e6c64f8fd516de2ba2964d2c515562aa46668b1d15fe058c6328c6d10ce43e4822894919ae360c8508ac31f4e2c4c5a68b4b168e4b247408e21186230bc77292d11cae377469092d9258a333458e8c6d10ce3b940b184c105e641e4828920110de12a42799186a5b33e6c1399051236612a496c909aa5fb4b1459992fba59644a696891291c294bd651a8c4ea5ef058c8d292f10a9a31949798d672022389c97b8faaa29f2aac5548ccd163a058c87c9045229e0bcc1398f9aa5f3058c87c8aab1552411497c8b8902c64694978854d18ca4bcc6b38e5d186e4bd470a92f72462) (ReplayFast.packedGroup 6 0x479a700ce010c212dde5cf82f11b1a3cfc67f85ff0ef242bc75f8bc31911395e39c92fd1cad441688292c4a20335b45628ed8a28345049624d6d8e722d6c5af8d6d185e30d48a84ac58e7239649558d6d185e30d497350119c424b4c6b692aa95772d745b392c998ca2fcc9794c05971221bc60e8c31185e25bc254909b1b92408c7758c051bd932c683d8b811b06335c6588a3b067631946db90491c422d1c78a88f9212632945334cb19702130466b8ee519624b245708b5f1b062aec6c18ac314cd2aee55d8b471f46456485f8f991556299a55dd2c516be360c7108b0b25a64b545f68ddd2346299c55d90bf15563e62964ccb116be360c6328db71c422d1c5708ff115be3e6c7cc861f21963c5447c900aa34f2aac5548b5f05e609cc7cc50459c422c2c9694e6399de2fc45f7874b03da3fe468c8d211cc52c2e5ae8b5718622fec6b750a1a1423e9a97accd702c6057c6368c6510ce4bf49798db725ea2c2c6c190a1208a469c5c492c5208a058c63292fd25e64bd45b38bf3184643e48d28deb082637ec6ff86111cce4b249688c6d10ce25248088ac51abe44049008b7720a2346c2548f5910de42bc8da85e521652b160b18c6525fa4bcc2a68ac5258a40448228b0b1b064bd40b191a518ca4b446368867228e41449478cc11ac62e240b18c6525fa4bcc5b38bf30f3a346c6118c2f234a2c4476684350c3a464c84f85e50b06419c7ba8f2b1812406a766cb1102c6319497e92f316ce2fcc3ce8d1b18da209c77590d30bca35348578d4f224a2b847664d63a0f613045708ecca51f4bd48228c6d10ce41fc2608ae11d992b16756904525ea31b44338cd120fe13045708ecca34f38845928e27168e469c83d8cb1098236d45628ecca28f2e240b18c6525fa4bcc97a8b6717e61e748089045184643e48d28deb082637ec6ff86111cce4b24636886709523d644379193199e179483e90b396223baa808d04502c6319497e92f325ea31b4433854d25f248047568cd120fe13045708ecca08b4b140b18c6525fa4bcc97a8b6717e62c2c6118d83234a4b44822894d18da219c2a6901102be252466b90b3228e4144254928f1aaa358c63681631b6e2c2c8508d8318ca4bf497980912022057c66b8b251c4e2d1c78988f92371358e710896f25f221bc9008ead19a2358c5be8a1320f242e47d58b09160a33748538fd5077e2a545738ca2a51f4b140b191a518ca4b448a3905118da36dc58590a11b064bf497992f516ce2fcc808815f19ae4a3c5628e1312de38845928b471b6a329c7d54e13a58a2c2c6c1928f158a058c63292fd25e6469497a8b6717e64b448a390510952308c7098b89258a4a3c5738b0b1b062b1456981630a9a319497e92f3259243e48d28deb082637ec6ff86111cce4bd45b38bf321664b448a390511eb23ab46689201095231b46db90a1208a25340af8cd7198634846ee8ca716963f546da90a3164a284c7108f2f1e3221bc7258d4d1b1d384e857909b0bca384c962816318ca4bf497992f516ce2fcc5858c2318da36dc8508d83234a4b440af8cd710de10d47109069164a2d1c60d8ddc9c27384c63681631b6e2c2c8508d8318ca4bf4808815f19ae2c945a391b89c2738845e98eea9ac73cbc6b18cc31a9a384a8dccfab1837329c6da528fa58a2e240b1854d18ca4bf497992c921f246946f584131bf637fc3088e6725ea2d9c5f990b325a2451c8288f591d5a334490084a9184631b44338ecd15e212b483c8b11164a38844b7886f1dd60c9c2f28dc91b9e42bc2ff8cf91e7e216c947514785e609cc7664f59a002346c611827d095246443a9889b0b063cac7948331111e320482e8e0f210a44ec7364b0b97124b140b18c6525fa4bcc97a8b6717e643e48d28deb082637ec6ff86111cce4b249688c6d10ce15344a492c11d5a2c2c8808e2720a238845708ecd1d6a40047ac84ad05e2451a7acd2c51712058c63292c90a9a4bf497992f518da219c9608ead21f246946f584131bf637fc3088e6715c23b3475a90011616389c71092f925a2252488090511abe2d9c5f98d1b00d23d64962816318ca4bf497992f516ce2fcc5858e271c42306c8d292d1129243e488090511abe1534636886725823ab468d858305e242ba7accf2906623d6460d8c2f190246e482e82f1227a383c8c88d4517b2415a585cb0b17124b1458b92f5024e31b4433907b1b76333c660816318ca4bf49798b6717e615349608ead1a3643e48d28deb082637ec6ff86111cce4b24968809120220bcc57984ad20a209f480b840f1f7a356c9498d551e122d0c7d550179c420bc48a34b0b95c23b32949cf2b0ea2001c7228def251e0cc4566cce7171a43a2947cde720be35a464091e7251e41728a3cb8904fa346c63290f9234a37ac2098dfb1bfe184473392f91eb2464c1989146a5eb2e24962816318ca4bf487c91a51bd6104c6fd8dff0c22399c96492d125e631b443389491cba3a0497a8acd252640045858d4f16da410c80b816318ca4bf487c89491d022c2c5b98b6d159a2c5c9798c6d10ce057c66b8aeb17124b145668c6d10ce058c63292fd21f225247408b0b16da410c5b992c925ea46946f584131bf637fc3088e672526400458b92f31cba379c82f92d1012224348a98d9d095a41449218b8905fa353c6ff861106623ed46aa8f131a8a))) (q (q (ReplayFast.packedGroup 6 0x5647ea850095d313cc0bd8d1524b92ab64868b171d6a41e46408cc102f6497274ecb891296492c63292fd25e6389c6c191b5082637ec6ff8611234a15346ef8e9d1712377c63292fd25e6389c6c18b1719ae299c6528aab236a104c6fd8dff0c22399c6f38db721f204c409383e9121a39746e18fe321b62b0461a83791f4a415c55e8e0f155a479a74ece9d1aae103c3b68e5d1cd638541478137125e29b47b582931dce40742ff89ff188e171c7b88dc31d5a3534821901720d13a765c48c6525fa4bcc7138d83162e46d42098dfb1bfe1844733854d1f423ab474e91171b9e2ba274ece0f199a415c74e524ba58a469463292d125fa4bcc2a68b13168a2d0c6b3924b1bb92ba623c894b234a31942798e611c293e8663292fd25e6389c66890171d3b41e474e8f08a0072e246c18b1725ea46d42098dfb1bfe18447338d551c963c24707829d199a3b42925c6811a42492c3ac4efd97124b1463292fd236a104c6fd8dff0c22399c8d292d125e615345f68a6d0aea37747c88b431b9e3c2482b90171c1e445c7564f6d92023c6273acba319d60b8c69190211e8d3e2e5c48c6525fa4bcc8a591b508262e8c7c28ae1234a15346b88f8b17122b8473a8bab14ce360c63291b5082637ec6ff86111cce2af4291832b1eda21545334f6d9eda2f345e98e0f1c422dbc74b4f6d8a46299c1958abd15c239d46c18c6525fa4bcc8d2854d19023db489e8d450e2638846278ead1dfa29b470a4efda36a104c4fe8e6b026e0a3c63287131c4230740bd91a51dfa319497e92f32296360c2919153200604f448684a50e3e3e848348d2d1aaa40645744efd9bd229646fc8e149edb2e242918a6706562af45708e7518ca4bf4979914b1b062c5c5d58aab236a104c6fd8dff0c22399c6db90f91d2e3f4c70785010c7a392c905907b1b2a26245748f049f17479c5e8882d0c32141494a8a99002a07b46c28c931c5237cc7c580151c521d2c6c591b50826141430c882d18ca4bf4979914b1b062c5c7c28a67155636dc8d290f9193a333c0be916b02b20cec43390031fbe3f847f1904920664104743890d1eda2e240f68df3153214145e88d8318ca4bf49798c1d183644bc6aa8efd1cb93db671091a91cd604dc7b68f85236a104c6c18db71fbe3a1c7f091a91cd6319497e92f321f2355477e8e5d1d02231c5a28f6b1e123544426855525b23e827b6cf351a9a3c947b68e149f17327c6408d4f086627545f98d671dd230d46718f8b1d5a334448091db1c42307489751db968a405c8ed8fb6a5b3232c6f44b6f8e2644f28ddcd7123ce20b464f506990ce41046688f5119ba380264fcd711902367c8f3512d8a023f3c0ac8fdd10b244b273acc6525fa4bcc8a58a671556360c6db90f90eea39d480190b8a39f339c8e7920aa29f453c9628b8918ca2eac97e8dad1bbe3a5c90991b508262e8c7c28a671b06469496892f31b6e43e42a68e151bba2fdc18d8a6d193e484c7c28a6720d2479c5e8882d23762e2496285051746186477a80151c52324c6c28a9918ca469470a8bf725a2377453391b508264bf4979854d1b3e463c88e8f8b1a9e20247748d671d5a41440f48ce5169229cc18e90c91f6d46ee50c8d96993f481c5e68e4b0a42371c6e78d95155a479c58c8abd193e365c6888ecb20a2358c574913d0e0a1dd47ef90051d0e46ec94590670d9a38847568b43239a405c7894ae998ca351438990671c41327e533921310aa479a556cb890a422f348d2882d222144865e68965224135e66bc92a89b9714846e34d61824e358289acb89236a104c6fd8dff0c22333c66291351901478e611868123c54a9e0b08c1d05823be2560cd83162e335c533813103463c246528aab1b6e43e434889db1fc62b046da4e419c1636745e68d131b7a373c1938c65234a3dd423e8e149c17319497e8e0b25e5434e5848f50989f2e2497c8c6525fa46d42098dfb1bfe184473392f3190240043668c4f21a62fca762c4f31d893e9e0b08c65234a37249298e149f97360c58d8e01194e33845a490b501223f2c66c8d8307b23c4c7848dc10a920c5442c8fa7156e422a77ecc6525fa4bcc2a68e0119763ab497c8e21081e2d0c2ab8f089977026c4c58cdd1ea13a6660e8ecd1d313ed66aa8c6525fa4bcc2a690571c4230747668e991a1e3ab418e8e00a487319497e92f30d2a18a45f95065984234748324d9da34a31944c68e149d332f3c1608b711d323dd2575cdcf1f21407e5a18cdd1e123cbc8208090a043408480f822d0eb2198c5f1529382c2494a830cc211a4a418280bc9211c0136ee80a90a6a0af13647004c1b83da37cc2828c65234a494c70a50698656299a6c7cab514cd35865a18d609c97469463290a383523852569c2a51c29384e3628a6695cf4b148d28c6525a24bf49798d5f2296480471390511c422f4c60e886f25f23baa85cc2f322a53f5685c8fd4994742d43bd4b0598ca4bf4979854d1aaa4be47568f511613337470051b99e262d0c7005067926a469463292531c29382e3ce8e0a9d9b356463292fd25e602745724d63901a32628dad1a523694a3e18e913ea28f2fdc5fd92d49fcb44a47f252fba5f64b12894d2c5259635b48944e01a58a4b2c632914f25a237725b0cb8916c22ccc7338fe51c0142ce50c8a66a36b319487c8dea9eb341746b88c8110aa) (ReplayFast.packedGroup 6 0x33ac5d98ea718c6351c7748df105f632b47615053979e49546ca8a910ea63bbc5e792551b2a2a445f08ced17461d4c9028d0b175e416473f8c231d4e414c5fb8fc8a387148486a8dc29d3343c46b491e716322af44068e991abe3b349218e211d5a1c4c80b91c322793a6600691751fa947167078c8320ba3a5c6b891c520a23a645c491b5082637ec5d18f851faa2f3c5338d831bfe184463292fd25e6153464e8e8f022220b48e8882d1faa2e8c5e7800d1d7e349c7b151d1a33647446e18cf71982343c2bc882b1d5a026c79284590f6a40cc7ee8f031f9e209c735870f1ece2a6457790a91dd2353c2198cdf1e3a359c5678a73225547465c4811114ce32747ea8bcf1b0646d42098dfb1bfe184463292fd25e615348e88c6318ce3a9c7108d5f248634dc6e28e5d1d5a33242bc8687081e284c04d8f011e493a666408d0d203e2a446498acd0d9a2e2463291b5082637ec80f8fd51a1a2a446498acd1a9a2e8c67387452152353c2a692fd25e644746b38bf31f0a2bbc7748dff0c223ab45398e991996370c0bd92789d33338c7ea8c6523b638849258e98a03f2e249628ce71faa34345e78d83236a104c6fd8dff0c22319497e91a525a24bcc2a6919b1dda49dc6338dc31abe490c5728bf31cba153c7568b1b202e103c50990991996407c6778ddca38b35c45d18fd5179e319497e92f31012462c6408e8f105a0d047b38a9903da42a46c38cf7238a318a8c5cfd5179e319497e92f31a1a339c8c590a90a7e1d145f9852f18c5470e8e191b89e033c0422c52bb9faa342c5e78c6525fa4aec979514f9faa299c6d692071bbe3a5c8a78ad71caa1d4c7228895001a21545c48fd51a1633b45e78be118ca4bf4979922319ce3bb493b896524f22fcc5d38c411f8939565c492071faa48dc8a7863d24262f3c72a8e8f24453f565c48a671b06319497e92f31faa39446eb8b171c8244dc1959201240e367488b8dcf064e2b9a720ca6715664b145c48c6525fa2eac7ea8e1b23ce2e844168bd11c8239446d68ddf1d2e41746c18dd71bea4bd48d292d125e6384c9038d2720262e247ea8e511b5a377c5338e1b23ce384c9038bd120ba202450c91baa02741448a582f32172056419d90131fb6413c05690b3244646ec6738d4f1ec6005464992791ba6264c67890571f16319497e92f30a9a35348748ef11a2a34b475686a718dd3e2e7868f1f05da35143be524999d604345fe4e13a58a31948d292d10c7a09c47098b891faa325c911827118ca4bf45d0882d17a24bcc2a6924901363ab48898d95002a141477a524997123f546eb8c6525fa4bcc8a58bab1ca236b46ef8e971b06325c9118eb5202602b4433903311ea333c1388ba1105a2f44792857915f2374c7938d051a8a49246cd4e13a47a41425dacba71f8939065c48fd51ca2299c23692071c3639045da8e1323ce47ac06e92229c832e247ea8e5114ce375c6c18b1708da481c5e6863d18ca4bf46d68ddf20ba4bcc72080dd14cd390691191bb239e44dc5e492011c4e39047104fd5971246d42098dfb1bfe3e148a78eb11faa2e246c18b17236a104c6fd8f851756319497e92f31b6e46942a6914b1f16417492c82f322a6056419d8fdf1fc2412474391a917124b1463292fd25e6452c6c191b5082637ec5d58f8b24b20bcc8a98867208241745d18f851bfe18448d292d10a9a058460e8e7514ce319497e91b508264bcc2a6843313aa359c7748ca1156a44b273ace75236a104c60e816117a62e8c7c28a67234a319496892fd25e62d945f982c120ce4b1460e816117a632848968d3b03d21d646ee87c5115249c2833cee905c61d643e28df3254e1ee470a4e759ace39d47749067171230745e98c6525fa4bcc8a591b5082637ec6ff86110a9a0ac43e28dcf1be6459c97c91a518ca240458292531c294be675692f91c163baa833c7590d0238546ee831b0f723394929906725c617946ca8d5b2326459c7b68eaca35338848d48e6b026e3ef45b28b4517e6400c77e833b168a360c58b8cd714ce329418a8ab1161d3bf678490171d5a38542e38efc9f7b319497e92f32296360c1799153067641248098159121a2c5c87c8e810d0e103c7de8d5b1dba35547848b431c013b7609b91a518ca3bf470a4fd5a58a469463292d120a23f5474e92c518ca469496890511faa492c7108d551b062c5c57092fd25e61534756920119a23b745f68ddd168635849788ac10a9a319497e92f31d5a3374900833b0a0241a487f8f071fa2235c8444ac1a0f224345604edd98ca469470a4fa18f1e479a74ec64f1c29492e8d28c650f7238527ead2c51296202466b8ba314ce32946c191b50826469463292d125fa4bcc2a68fd5129620246c18b1717462eac5708a6718ca4bf497991a50a9a492c74e905d1d2e35c44868fa118ca2b845d188091d3a41746b88bab1d2e4bf49798e271296360c58b91b5082646942a68d57081e1db472e8e6b1c2a3b741478137125e29b47b5819705263b9c6c2901d0bfe4a544ff8c470b8e3dc48f391e11d5a35342569135202e41a483e4fa19f423ab42798ae9190221548f38d7b063638527eace2117a630748d98fa720ce3bac38a85e5045e3efc6c98d8b0eb2178c34082e317c638546ee8ee9051e04dc33292e3194233947b58c5107f62fcc72e91911d5a423c66892c11a6a)) (q (ReplayFast.packedGroup 6 0x380416a8b53169e00442768f7e9e0343346e151379ca244dc6eb8a67194a2ccc7008cd723ea333c6cb8cc51ba61b9c666920712ca3c043668bcd241e391444a8ce71e8144de89b8e4114ce32947809268a26f39446d68ddf20ba484c5338c81226e39446d68ddf20ba320453392371432481a89bc85523cd3b7e37382871dbe466a720cb391cae2d745ac86950c524542899c6e712ca066c89990d6a4d33954728921314ce479c9348bd50656481a934ce512426339c631800d152239146498d27173a49a272ac78f24db339c5cf8bdb18c600345488ebf192649b47b14f01966638046608d0f23ea335c6eb4acf96664b2c96a92d317da3772781d0b314763ad2656cc210e962a640f68df31d6e3fe44b78cac9fbb39649555033813a061c8a851d18a7e2f3c8384df191523baa8dbd1b723cd33fe5fd8bf7245b3f94562cac51c2932366468ca114cd32b669084a9215d3b663278727220245049798e15186230dc97392e51db13a1673390b302c6377c7078cf11b8547fe8598a3b23fd324666282131921473e5d18809239d39266868bcf19ce2eb468b8ced0c7a25949058e951c923a143a983af1c8a42ec198800d1f8a318c93b8c41215939266978e48a21f375c728921b240d306e5d186df105a306c6938ef49ddf130483f4c1ba496306a6a5d1b5082637ec6ff86111cce148430c8d4a9fa746946328ad2a0c301fc8304d759a162dc46ba9084a29f026c78c52c59b92426a65dc98b1fe23f546db90f91976026c20d9041258a209c570914f1fa6221c8924c5d863635ea65dccd5197638026ddcebb0b8e38526a3cca7168e2c6c7898d4707a223146dd51d7a36a104c9038e5115de475a7e4ce711f21351e58d8b47062a3c22932d1b5082637ec6ff86111cce379c82f926523ce33ac6b48ed31a1a24fc0bd8e8b232a06345e28e95176949968da84131bf6414c8c58ddf20ba38665e891baa0a72f6c30c8ceb105a2ff28e1ce091eb92bce7868af31e4149565ed8c62a0b33ca46238f4a9d730bc484d4f779eee2f0c7bc4baf97a22eba5f9cc6525fa4bcc17e827d17e5352e7078d4a975f1e3c4168b9f1ec53ed66899084a3f3343c5b84e81870e2f647754c33963630ca8dcc2a517b211f47ba4b759ea22dd478d50d38c92434a85accdd077e42d27e5ceb11ba5453e793868719314b166db90f902224b12859ce2b1fa931b68da84131bf6343c689918b19054b160478fe29d3b46946328e9c97f32fe4962528997124a22888cb8922214a0694092c4a5472e249514ed397123b4a8c5cb891c3d43465c490d09b572e246d54e1b9712386a941cb8925054a165c49284a5172e2494552239712488a761cec32589414682892c49bff2e246ff4f8f97123e3a752cb891d493f1e5c48fc6a0472e24811501b9712406a600cb89180137766ee92c49ca32e247284dd79712375a8e2cac3156a36d465c90c8a03f308c8574fd5a58a2e247ea91a518ca4b4480f9051238a46d420990d1174620248c54fd5a58a469463292d1203e41447ea882d238e2f3c6c192fd25e62e841a08f6703da361c8a6907119ea33dc29f854f21322fca80fd1c5203e31b4859914f238a3f546328d5520ae38847668e98a39b36b45c2cddf1931407e632914f238a3f5480f8d5520ae38847668e98a03f47148598c65229e407c962815f1292024463292fd229e2e846c191c5162a3f545e78b85234a4b4497990f90a9a47347e591b91ace3a046a28c23081e4a54784874b15322d0c7f58d931bba10cc8fc501f9c4218648a78fd51d9a20b49258ece9d3320b430c8ecea16742cc74c905d1bbe2e246c191c519e246d42098dfb229e2e847ea8dff0c22370c69391969d33319497e914f174220b46958fd5179e4bcc6408c9f0f1e10cc919853f17e5453e5c4914f1b0647147ea8c6525fa46d42098dfb1bfe1844979854d1d3235c482e8ce71bbe407c00687451b9244745f98d671f6a2ebc7ea91c51f6a31940af8c6d1f9638840b08eb8975f33c469392ba9d332e748e252bb9d2a370a8a7cb89238a46d42098dfb1bfe18447338de720be453c8e28a1914cd453e6b48b9ca38f319497e91c725e547165c48fd5238a46d42098dfb1a16453c5718dff0c22399c7078c98a38b2e248e2800d1c8a453c5718fd5179e46d42098dfb1bfe18447338d2724b6383c64c51c59faa453c0c88bcf18cd453e5c492c51faa31948da84131bf637fc3088e67234a4b448a78e51238a3f545e78d0b0c7a4aec7228d2720d94aee5c492c5236a104c6fd8fd514ce360c63292fd1bfe18447338de720be469496892f30a9a003491b921b2576414474c8b89236a104c6fd914f1ca23f5491b8a671bfe18447338de71d1e35c486d905d1bbe342c6768ba3175e37ec6ff8611179e2f847c28c9d1b06416492a87531b2a481454891c3199215e455a90531c3249946a3811115de319c7538c631dd2153c7e18b131846308460e8fc917ee31747778ce51cb2443c65690509ddf39646ee4d47979e49546ca8a9117c233b45d18753240a3e1470c926504b23c946a38eef1a9a2f3c92a8d951522373c0038be119da2e8c3a992051a162ebc5898c23245a33fc6758ea71dd23f2417d910b184e455c6aa8f4a9a8f2f3c92a8d9515221d4c7778bcf24aa365454887531afe3f046858bad1f0a41646118c21245a) (q (ReplayFast.packedGroup 6 0x479c97e8b3916ba2b3c8cf8e571bc24a746608cd51caa320289bd2fd167247d45ae8acf233e2f7424591370f7222a48a04b5d9a4e2d7461c8b9f23ea2f6c8a78ed701ea32225aecc39173e453c76b8b5d23ea2f6c59c8b3325962a640f68d8718c633dc85482f123a24ab25acc82d1ec52d768fa8b391cae2d745ac843b22a130e68a78ed71872413c8fa8b611bce417c8f38d7114ce41747078a191ad2349c6868eca98732ce48fa8bd51a16453c76b8b33259630e4942800c987347d45ea8d0b1672395c5ae8b5922ea3a9c8a8c52f22a1453e59c8e571bc22d848b0914f18724354755878f105a47d45ed8b3916664b2c5d092331ec614fc3a58a99223a3fe286acc8120ba383c8278b611bce417c6b491e7246e47d26d9cad71b653aae6f08b391cae458461c904f23ea4a745998fe5082637ec6ff861116c238041d88b51169e479c6b8921320ba39446ef8e0f1d563c646658dc314924352755d1f517aa3e146868b391cae378494e8b331fca104c4808eab1dd130e659c8e571bc24a745998e0107622d445a78cd301823cba8a7cb391cae378494e8b331c020ec45a88b4f19aa453a943cabf250d3aae7558a4918724ad26a4c9d51749413e533904f1a923e1455e91f516ba2d6459c8e5716c2379c5998fe5082638043bf92cb156621541958c8121e241747078d0b17aa4a14755800d1b7a45d4753875320664ab4567852f25022034389913d1b06483c9284d4990aa488a827ca671a4e2acc55a904f19ce47d46868be11672395c6f0929d1666380416a8b53169e352473d89011efe353476b8d4f21d246540c6837117822f146c38e9518c63a9c5da852f2159413e533832b23ea34e48878b331fca104c7c2918f1dd147d65338ab31672395c5998fe5082637ec6ff91f51d62378494e904f1996374c66a8d972316334c6418cc120262594373819b2416339c722889517fd413e5998fe5082637ec8fa918b14ce37fc758904f222e34bc59c8e571bc24a745a88b331c020ec45a7904f1aaa3c6c797888b1dae3f942098dfb23ea462c6ef905d14ce375c7c29013156a49f45998fe50826380416a8d4f021a38cc774527da3760cac93e51179b2e3aac50c8c82a4fb320c755c1a9005a4502827cb331fca104c6fd8dff23ea3ac48278d971d562b3c5338e011bae3e1416a8b53169e49f46a6893f1dd22ad473d527d82c247d40bd8b331fca104c6fd918b19ce3b4c809927d02f62ccc9658b391a224ad49428dcf112a4a2c5cc8f40a4fb320c5ce928d002a324c714927d21d1413e5998fe5082637ec8fa918b14ce413c50c8c829d572ccc7f284131bf647d48c58a671bfe3ac47558b331672395c6f0929d16a238041d88b4f222e3c6c797888b1dae357c8f04eab9b2e2864641904f96722ccc7f284131bf647d47698a672596148442a91e7173e4a8a723ce4721d1445e8fa8b331fca104c6fd8b391cae462c8098de1253a38041d892cb16a22d3c060838519063c644b28d111a9a4a1444a90e8a3eb47d453351379dd63ddc60c847d228147d666b8b391cae378494e8cd1166638046528ab323e949a615283872281404e8098a671672395c6f0929d19a2335c5998e01194a2acc8fa501396663f942098dfb23163b4c8098bd11739404e5e68c8295e32bc483e4de194ce2acc6f04af195e241e2720c5111e9137865d58a671bc239048098d1324d1404e720901314ce32945998fe5082637ec89b9117209e3b4c7558dd0a22f44dc72090131bc2320482e911725e93aae5338dbd17ae39d642a91e6a26f2ccc7f28413226e3e146f08e411cea357c7228eab250246a47748aef0ea537467208de124d2299a8d4ca6716663f942098dfb1bfe483c6c191a923163ac46ef8d971ba218f482e8d7119023a3c41691ac9ba3286464151a996c2379c5998e01147645ac85c90f09d572ce459992cb05fa09f47c94e759cea37845338e4124d2404c59c8e5716ba2d6468d8d1d1ace45046b5889d1d56171c6e7831b235139d68098b3916664b2c73a87531c8a3a1c3a88f931e56171c83291409ceb37845338e4124d2404c89b8f8516663f942098e751b7a317c5e191410d02374427985f11c2539d6720901314ce37845998fe5082637ec6c1911725ea417474b8c811e06462c50c8c82a35306fc7c85269994a2ccc7f284131bf64bd482e8c81209e462c50c8c829d0f10cc80f4e419c823a1c9348e45001a45d2743ce411a1e299c6f08b611d0e39046878a671bc22d846f3905f23523afc6f09258a353003450c832b1ad249548f34e879c1e41746b88c811d0e07b46c3925510aa479a743cde116c2383c82e8c811ae22f3c533885523ce14145cf8b8a9fc32e7c8cb525994ce2d846f3905f14320cac6b491e7173e2f6c2828b8aa4d3343c9348bd51b793e2e345901ea0e72f3c839504f9666380466b8ccf23e937863668d271a2a37846738f329fb7339c3c78f329bc3349c8098b331fca104c89b8d1506e240a444a8e1d1bde06345d18f851672380416a92cb223a2bbc8ca8f951dd2353c82c8e331a3a34ec6f09140a5eb2d845998fe5082637ec6ef8e0f25ea462a809c7270c9e4502709d281241e3ba297acaff1666380466b8ccd23e9331e6638b331c021b845aa8b51132620ac6424df5957e20349434ae78b8e0bf475d5269931a29dc8a0520f9666) (ReplayFast.packedGroup 6 0x104c6fd8ddf1b5a39447c28dff0c22399c6178c352592237468a86cd235633fc2098dfb1bbe1b3468a9151228e30d46178c1f22e2462c5fc8bcf230146ae8d58bcd1ca546ae7078b2124562fe46be8f13151644fc8858ee90b42349c8d5522b96422d1c6178c352592237431c8d7d1e2545466178c35184e30948a88d2719fe104c6fd8ddf1b5a39447c2914f1b0637fc3088e672456383c6448ee9127e33a46128c2905c63d242698def123638740b08f3717323bc28a8d1571a2a1b341ef8f4b000e37bc566522b99fe104c8a78bd31bbe36b472881611b063e146178c3525920b546888a490b662fac6e7847914ce48ac774916917f2216c92e4c899b464ade18e913e9b4730bc61a92c923b244fa8a7ccff082637ec6ef8dff0c2230d46178c25229e33b46888a491b46370c92c8e5322ae45048c58be11db6451c2d98beb0ea6339c5da514f99fe104c6fd8ddf1bfe18447338c35185e309c6128e0f229e0de495b514f9d0a355494791571a2a1b347a580071bde2b3276dcccb1db6453c5a1913ea29f4a7458d8c2f186a4b241d888dd227e329c4908cdd23ca3c247898f5118660c546b58d6719b2460c7d18aed156e412a76dcc2f186a4b2489f892119ba47741df8a66a28330bc61a92c9147648c4821525999fe104c6fd8c2f186a4b2451d8bd517b2462c8a38c1f2085368e5e690bd9a22066c85e8da31ea93fee66587c71ed9394e5248d11184e309436689071e96394c5f54d7d89b244fa95bcb1519fe104c6fd8c2f186a4b2451d8163256e341c69a8cff082637ec6ff86111856309c61286cd1afa341c0038ffb1ea935f66d78f4b1abe35546be918b1b8a2f3c7578e8d0746319a95bd15719a644fc18e8ed1256e341c69a8cff082637ec6ff86111856309c6e28bcf1d5e3a341d18c66a56f02f48c59231256d49a66178c3525923c445335299984e30947a58daf014a451c5a392989afb2c546178c35259228ec0b18ccd20f202f47685299985e30d496488dd184e30946ae8daf1e96357c37a916f1aaa2fe494c91469eab30ac61386e71ea9307e61a8c2f114a307a94ecc35185e1924392929c9c832e8c8484e4f984a30a47208e4e9cf7337489f51339ca233046688ccb19a6375c6e99133240d2d3e61a8c2f169d376e67f84131bf637fc3088c2b184e370c6e28ddaa35733a48d58e4e9d73391475c51758e8a45d275cc7511e5546066138c251c5a1bd48c08a90983f082494e5231985e30d48ab91f324612d3e4c58a7325392fc65f8800d169e33e48e88f93183e3ae276bcbcf1a164a145a7c00d22f52d4e6188c37253b35ac6b34de186fe190c7fa4e1f86ba407a568d0b314762f9462d92c11ad53e266168c351add41d660e86df1dd53ec65aa8a3b19ae360c5a38b251dca41f47d1820921863ec2646cc8d25e54b9697292f2a5cf4b9c9794e7f96aa39fc83a849325d139fe61a86d31cfe15347c48e3ca5e32d54978515596aa4552918d23125e5480690092f295cb2b949795257a5e620343899256a20f2d548835225a5e633049125163a2c64bca935d26b25e546be8d792f2a4e749cc9794e73a5e62d5473950e196aa43828aecb5522b9455e8ab92f2a2cf459c97951b3a3664bca713ce2725e5421e5aa8ad1210d45868b092f2a3332d548cc517996aa45e28a5d14b25e545c68b892f2a2df45bc979518596aa46126b7cb551add399673292f29acf359c9794fab96aa3eaa59acb5516692d8e5aa8b629f5f2d547d74be596aa2f9272ece5d25e5431e5aa90c69f5b2d547d6526d96aa3ec2871d0e325e53ab675692f298b72d5462d4cc799ce3f12567cd1b184612a484d4b5d9b86320a839cd0320e53db666f8f6ca3eb3344591907ca24b1a1c89288871e4d2ce65d18fc2a1130a9c757504b91ae0f74067908b20964222962d2c51ee94b1e5818de721b53e8686d8fa121e1439697990e5258e39649554e7594ce41746b88e75190144de30c8bdb245d2d862828eb2a09f2d5483a4b51a5e62b0c6528aa9147615346b38b4d2125395e5e690bca5e72d5439c92f296672fe48828bf5255930e682d8de8a5934b245aacb551872377c5998fe5082637ec6ff86111cae370c5a8800d14ce2a446498dc916aa413c5b08de720be349c50c913723ce35a467392789873417461c8a671432320297ec17b24f1395e72b8a6716aa4bf459c91f516ba2b3c8cf904f1a722ccc7f284131bf62d846f38cc71432436c9368b89193243c46ef8d0d1c3d49b68788d2724da479a72bcb5114ce1d1459c8e571bbe36b47288f8525fa47d45ae8acf233e2f746f0929d16663f942098e0105aa2d4c5a78d8317462bbc7749169002232847bf8ed71cf6353c4378d4d1af92d465aa91f516a234349348ebf24b149a65998b3923ea2d4467b92fd16ba2b3c8cf92cb174647445d284331f252d4697e8b3923ea2d74567919f17ba318a5aad2fd167247d45ae8acf233e2f745b08b551c1e342c5a88b5d159e49a48fa8d0b17ba39146de4b51801a318a5aacbab25fa2ce48fa8b5d159e467c5ee904f16663f942098dfb1bfe184470086e116aa2d4482e8e971ae2479c8a08c3919023b6c82e904f1ae2479c6e491369db7003492a917520e2340c6418d371b8615e476d4c39a3ea413c82e8d7123ce4bf459c8b5d159e467c6868e54a28347d4827905d1ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394e42a8a66a41b3cf49068f851ca2365c42a8a66a41b4834533529d985e30d496483b1253a394c63a520d99fe104c7748f3d1bf637fc3088e671bce30bc61a92c911ba28ec9068d2706562154640905d1bbe383c7468dc324b2360c5e690f10c7a32447588d0b259e0ebc7228dcf001a1d4423c8c631abe368c6178c3525920b545a74da3a28e2c9c9588da3227e203449092bb17f1368e6c18c35185e4b247f38ae319fe104c79e82d50efe31f47358545242e04dc7518da30df24a626d1d15722d2368c5fc8d550a623cd295dc6f522ad32465918c90a4b33a341958cff082637ec6ff86111cce3cf442a8c8120ba383c6938f3d190241746ef8cff082637ec6ff86111b8649646178c35259248347338de7147643c495d8eb11a1633fc2098dfb1bfe48346178c35259228ec95d8eb11a2e33b455e877f1856309492d87531c8a3f140068bb122a2153c7e18c1d228e3b6c8ab8e2d17f220345b752bb998a440a5a7d16f14aa45a45fc51519c8a00346334e8d865633fc2098dfb1bfe18447338f3d10aa320482e8e0f1bbe48346f390f10336341469a8cff082637ec6ff8c2f186a4b2451d8c2b184e309472b83af1c8a3a343a88eaf1bb634dc7588b23095a49ac83d89071abe3caa906cf3d10aa365a556d16f1dd93cf66178c351e7a455c68a8aad228e309c61286cd02f60f7c7a58751000e38746f78ce71e822e640b08f349e7b33fc2098dfb1bfe18446178c3525920ec479e92b7241a339c8a88ce71a2e3cf46aa8aad228e33b46888bd912ca48645f55151a40e320c7288f8522a2216c49f8a59109e2fe47748de9169e3fec95d5151a2a232649068f3d256e2ab48a38a6719fe104c6fd8dff185e30d496483b105aa28ec7c2885b127e29645fc8ee91bd22d3c8b48ffb1b062f4c85c8eb1248d48369068f3d256e481c7288ba3241a3cf46aa8d5d155a451c5338cff082630bc61a92c905aa2fec5fb8e151f0a05ec0b0918f1dd232847648bf922d224046c1928f227e481c59f902723f634346a791949d9305ec5d18ce71d963b2440491c11da948364b28aad228e2f646888f3d1aaa2fac72288951c22373c193832f1aba30d461791cb1d963dca79ecf3d12ca2ab48a38bd9241a391444a8d11226635348745027a04e357467f84131bf637fc6178c35259228ec7589231229d3cf68998d4d1e7a409e6608cd11996334c8134f3d9e7a454482e8d7102f644cc6a68aad228e384444a8ebf18524b7c77091e6985344cc6a6817b1c22343469c9027240e332c7288f851852337489f4f3da26633fc2098dfb1bfe3cf489f915120ba35c40bd8aad228e299c67f84131bf637fc6178c35259228ec0b18cdd25be3c4455a91e71b0642944168cf1169236646b3801519ce35ac64992fd25823f2a79ed2071d62454482e92071ca235749188f85155a451c6978cff082630bc61a92c914762f4c79e8af1164646ec40489d525662fe28a7cb1715e23cf68a88c989c2334348744c29955a451c5ee91331a9a30bc61a92c9076233fc6138c2906e225dc6c38e111dda357c79786ad1bd2290c41e8f3ca26733fc2098dfb1bfe18446178c3525920ec4613913317f22d3c73d914f1ea2332c6698c7f155a451c67f84131bf637fc5ec90bd1ba6486c7584c7fa40e320c7588dc30dce0de463f5027a04e05ec8745027955a451c67f84131bf637fc308889506e239148138d871eaa3ac45ee8c67258637146414f559ba6481c0cd8f54a433391490c5133a27e33fc20991331f0a46ac5569147146a337442d8a6719fe104c6fd8dff185e30d496483b105aa28ec65091d903d2360c73b90a517a6353c5b98e691ace35ac9608b751d62332c6699246a357463c774513399ce33746178c3525920ec48998f511abe47828a7cd5d185e30d496483b119a248c47a852479ba642f49034aad955a491c6178c35229e455c8d5915120ba35c45338d2f25ca4b2476f8d831ce6479c5e88f4d185e30d496488dd18662d0c89f4f4d9ad6359c8c18d4f2375491e42d8bf8955b30bc61a914f22ae4a748a8905d1ae2299c6978cff082637ec6ff92c914762eac74b8ce7155a479c3c7924722a241746b88aad23ce2e7c3c78ce7229e356461a8c2f10120d0492e8f4d1b1a343450d8e3ea48f2fe476f8d8317a22ebc8dd90b9002a353c64991831fb649e46b38d0d1ad63ac4343840f248e374a76fcc2f186a4b2489f83bf23c92ab68a88bab1d2e30bc61a914f22ae4a748d58a6719fe104c6fd8dff0c224b2446e92e506564ac46c18e731db62fe45568d0d1c923b7c5ae4aad9b06454482e8cff082637ec6178c35259228ec0bd8aad1d96462c6888c82992b343492a52b1964e2d1c958514fa29e2ba45fc514f8d9a34548d5915120ba35c46178c3525ca453c6178c3522e21b3468a91ab22a241746b892c911ba2d1c31c8f13164e32548f3514f9b0639cc8f38bd10a0a2e8494a801519263f6a64acfdb192a2eba8d5cc2f186a44fc49091570d9a30bc61a913f1242455c68a8d55184e30947a580071bde2b328a8cc35185e45448a391ab22ae394c67f84131bf637fc3088e67229e49a47078ddf1b5a39445248d11185e30d46c18f85259244fc8ec8ee919d224fc72784d31bde43a2729c921227d49a66178c352356455c8a78d8324d244fa8d5d14f1b0645448a38b4719fe) (ReplayFast.packedGroup 6 0x3a349158d7d1902360c82e91971d092b5e5d5914123022fe479e8cff082637ec6ff86111cce383c903905d1d2e39446408f8515ae04648298ee895af46045fc8f3d20ba32040888a67156645046178c352592096490e8ad69d7345045ed92b71a1e309c6128c63152237f479584f51b5d46068a092b71a1e49ac79e8cff082637ec6ff86111cce379c82f918122824adc37a8d0f1a4e3ae45ed914d001a3afc5cf8b58a30335a48f38bdb09e6460275cce8d22824adc687926b19fe104c6fd8dff0c22399c6138c2523ce35c482e8e0f120e2f5475c9114a56f4adc82e8d7124d6479c4168bab19fe104c6fd8dff0c2230bc61a9157183e3a346448c83228244fc6818dc319ee4adc533905d1ae23cdc7288f8524d6479c5ed8ab3156a349c964825917f62fdc70a8e9717fa15e46a7928d17f2492477482fb23f54a3666a809b02223c9289fcc2f186a455c60f92b714ce41746b8926b23ce2acc66a8e8d22824b2412c913f256e41746b8926b23ce20b46178c3522ae307c5338cff0826322479b8e511f0a45045ed8d2701ea4a340f68d87170a451c924929d1dd144fe5fc809b227e451c2458d911d2e2b5c088929a9b234504935905d1ae2479c5ed8d271b2235dc946513f94ce2ad46178c3522ae4b248f2913e970b29548a64c89a28249ac6d992b7985e30d48ab8a67156a4b245d192b72282307c7468cff082637ec6ff86111cce383c6858bd51a4e496c6e783271c8a00343a98ced17c230742d981611f863be40cf8c66a56f451c8f2913e983f450460f81ed1b0e466c54c8f3d1b2e39447c2926b19fe104c6fd8dff0c22399c6f3905f1ad2479c640905d246e2bbc7078ee9256e3a146448d82983f49ac79e8cff082637ec6ff86111cce379c82f8d6923ce2e848a08bdb1a4e20b47b15141a28233fc2098c1f1b062e147c28ba924d63cf467f84131bf637fc61a8c2f22823ac47698a671b2e479c79b882d1742369c28291571af24a742d9914697533ba49358f3d1bf637fc61a8c2f184a3ac47698a671b2e479c79b882d17422f4431e8da70a0a46b41719157252a35e467b8cc117521d2c54c80151aaa16cc2d08fed1afe38a473d914722e22fe28a0cc1f24d63cf467f84131bf637fc3088e671bce417c8a08d6923ce2f445d08c8120ba349c4168f63002a36548f4920d21e1450660f8e8d1b063c0c67f84131bf637fc3088e67200e377c8a08e0e95ef28ec12c88f520fe2bdc7924c1f99fe104c6fd8dff14ce307c6648a67183e30bc61a925922ae349c9358cff082637ec6ff86111cce4b2451d923119a23bfc50c8e0f190641746d68d711ca2479c7c28ba117a220b428292950e962a6400a81ed1fda35fc714902b1cf635547b991391dd2457c6b38eef19313dce6178c3524b2455c6938f731dbe3b3c8a34eff94ce3cf467f84131bf637fc3088e67185e30d49648c8120ba383c788913e99933ac479b4eef9ad623d47774e7b9a4e30bc61a92c9076233fc2098c751cf63ba404d8cc8983f49ac79e8cff082637ec6ff86111cce379c82f8c1f14ce2ad46178c3524b2455c6938cff082637ec6ff86111cce379c77f8ed324fe2f3431e8dc70ea639146e78fc11afe0cbc23c8327190e496467f84131bf63b4c9188a671c363e146178c3522ae33545598d271bfe18447338de7259228ec12c916320fe451c60e81611dd63dcc89c8ee905f63c9457b90da9dff49ac8f38bd71742299c6178c3524b2455c693882d0a0a3bd400a8d95255216cc76f9146983f35a460f91e69cf730bc61a92c9076239ec7a84c1f9742299c55a8c2f186a49648ab850524fe35e65eb8d79252949fe6178c35259216cc8a391e5227d49669358cff082637ec6ff8a6724b2349c9358f3d19fe104c6fd8dff0c22399c6f3905f185e30d496489bb184e3094533927f174248645338d271e7a33fc2098dfb1bfe18447338de7185e30d49648a3b1e6e39447c28c1f0a0a2e845338d2719fe104c6fd8dff0c22399c6178c35259226ec3f68a3b199e28645e88e0f105a4a5464c81ed11ea37cc8b19147183a0f7c7678fd91df2357c4468e6b1aae41fc5fc85c505da2bec77f4c1f990243c482e8e0f199a2c744168af11abe307c8a383df1d9d49fe8f38d711c3635a482e8f851432383c31e89071a2649fc72287511e563d2c6af8d4d0be213cc37c8ee917f237a427692bf2256436a92cceb11da63cdc8f3882d1b4d3a3650c8a66a433344c7544eff9e16268c77f4f379e7a365c50c9206999344e45fc4b859e7a39445c28d969bb733246ed4b95972a3cda8a0d26b19fe104c6fd8dff0c22399c6f38c2f186a4b2451d8d831d6a436c8f38ba11d52341468991411b8548366178c35259228ec6c1890d162e41e46af9231183e451c1ef8e989ca733cc5f54b859ca2375c6d68f0317093f8641691ac95af49ac67f84131bf637fc308905d15ae35c464191e71b8618647f05053a4d641746b889d520a6479a6edcd0b19fe104c6fd8dff0c22370c6ed8295054e391491d526ba4d63cf47298c8120ba33fc2098dfb1bfe18447338a67241a349c1958e0f19d633b45e6925b1a2e4862935cf3d1ca6365c67f84131bf637fc3088e671bce299c6178c35259228ec9358f3d1ca6320482e8cff082637ec6ff86111cce299c685832b1c1d49ae7588b230656400493584ad21e1)) (q (ReplayFast.packedGroup 6 0x4b4453390c91bbe462c96785211c961d4c6e791e308f2377470a8cdd216a0c6c3bd90d31faa299c63292231c42405c5a391a525a2410455d91b5082637ec69f91fd2192377c7258b2523164b3c3a991e31bba42d42cd8aa716422c9c66a8ef6a1a73cbc8698b791a9a36fc6a28f34a137383c641905d1b5a462c6b88e5123ce3e145d086191a96465c5728ebf1b86343484d8c810ef632ec63d90511bba471c5f84d4b8a0a452a651cc6513b64bec63dcc652446388480b8fd5168e42d453351fd98ca488c71090171faa2d1c8fe89db1c0242d453351fda3fa31ec6578cb92082492c63292231c42405c7ea8b471e263c245458b791c02328c79751fda49631949118e21202e3f545a3861f1e262a2c8fe8e0098f7405453350418a9a4bc46b3904118f6336480a8a6698f741042a692f11ace336c9258c652446388480b8fd5168e187c7dc81fb1e2540567ea8ac3194a31949118e21168e42cc6db90c3202941066128c65244638845928b11208239748da84131bf646948648ddf231614fc6859285001a31ea864cc2518ca488c7108b271622469482e8d7123ce2e84138863d2512141494a50418a9a4bc46b3904119b639749258c65244638848da84131bf637fc3088e671faa320c707905d1ae243245888b27164a352c8f3918b17421414917853f25422a6491a8dc323ae3204665847105f6476a864d0b30a9a4bc46b38cd91faa31949118e21168e299c5618db7194a428463292231c42405c66d8fd5168e2ad486492faa083336c66c924b18ca488c71090171faa2d1c8598db715fe2c84669904118ca488c7108b2115fe33647ea8b47216636dc4a4911f02bd41067688a6715862acc8509041197e3cbc17790c6a49731949118e210a9a1924392924a970731949118e210a9a155c1ec924ba5e2359a88acd9d1a36445474387529b8341746b88b8b23cd452668d8687224a3c2c6a68d4f2291447e88f8dc0a447488c19391a518ca492c0b092531c2946ce7388d0d18c5488e5338d851b9e46d42098dfb1bfe1844733924b244646cc5c18ecd1ae241745e98dcb1432383a8a5cba125293b366c2922302c2479c5d08bdf25292e0e0b091b5082637ec6ff86111cce379c82f8d6923ce2e845ef9294a367488c0b08a671ce236146e791b5082637ec6ff86111cce379c8d28c6525a205ec8d990511706479c6b8905d1bbe2f4c90890db1d9a46d42098dfb1bfe18447338e0f21663f542a68cd72296459c58e82f31c32456c9788b509d9b462c7668eec97072e845ef882d1de9488e91190b302c2492c7ea8a67158632946e791b5082637ec6ff86111cce469463292d11b6e15345e98b830656299a5c1cb832316335c42a8b232406372c707905d1902313c756920123ea46cc5a8909320a24bc464c91b5082637ec6328fd5168e38845e9905d1ae2299c70c918b1fa6306c42a91e69fa7320455d8c651faa2d1c71091a525a22d2c6ee8c831fa648448f18752a36746cc8f0520394ce21548da84131bf637fc3088e671bce12b48788c992422383a911ca670656488c9258ecd17ba30740b08eeb064e36146e78a67236a104c6fd8dff0c22399c5d192cf252a383c82e8d7110aa479a911cc2517ba3b3469c8c1d234a488c901924b02c2350c77583270bca3724738917d17464b7421991d11f25480e5ee8ecd236a104c6fd8dff0c22399c7c28e6b2496058409b9203064e24d4714917d17223bec42785211591488e88792229707320c6e5c63d1b9545f65d18bdd1d9a3f541ae917c9c330bcc7ea8ff11b6e43e48a58e1913ba16a45708b831fc61a1c2608f0b1dc641ea70cd14b19ae3f545618ca5216636dc849907b09822b847d24b8382b2048c7858b8320f53e967ea8ac3194a42cc7f88db721f23f8c7cd90cb1f49358e5d591b5082637ec8c58ed31bbe417474b8d63022238648f34ae5979e30b4733854d15ca3e9c75f8b09226e396c93591a518ca4b448e3905114ce10cc97891b508263f5480b864922822c849788649202e3f545338b471a722f848da8413234a319496891c71882414431c8f1313b63f3c8b48a190656499477451419c1e41746b891e72562276c7e78cbb22d232048c78ee8a4d7490c7564fa788662e8c5d58ae1179e4bc48da8413234a31949688ff11faa36dc87c854d001a2e948cd8cff22f6339c6758ead1abe471c774901720a2240427686391f4e377c6e18a1319963db420d90411fc6209c5794fa7a0ba3a5c6408af3197612f272dc4331746318c95c8e5b0e892b965e78c6515ca38846318fa700192c2672591a518ca39148428e149f4f492c7d34f3d9a4e48bc5ce52b998462e8c21992b8a1372aec6118bcf001a426c2a68abb14263cf284dcccb21362d9c6af8ae5202e2c24797509ba2f633e4219909a9e7b3ab467fcd0f0c52318a61ac63d186a3094722800d0ea636545ea8d0b1a2e33b46318ea70c523e5c5d19204986b349c86b4c2fa5ce3f92613c69516e130966128c27185e30d467f92c9082609646fd8dff0c22399c6f3905f1e7a49ac8a092b71a1e46045fc8eb914ce479c5598d711c3635a482e8f851d1a377c7078bd5120e445472287511e96353437c8de921b604444658ddb1e493ae675c92b7173e486275cd141256e357475c916f228e357c8c08bf91a4e3cf467f84131bf637fc3088b9f15ae) (ReplayFast.packedGroup 6 0x20647c94e019a3609f47944fa5984a344c6768bf51e56171c41892ad1a322ed2909d2131b2e21548f34fd5974220b41a08ef4a36b0ec480b4dbb91ba405a584c9bb202d47f633b9016a5930b5480b4c658fda405a8d2c493202d367651d90169d3b1b8480b4bf382c6405a88ac259202d3ab63bf90178a9a405c756911517e63a746ce91a518ca13cc96491150a9a405c7568e9d1a262c248fe52c9a59236ec2a690171d5a3a746ce8d13234a319472290851c2936ee3a88dbaa22b469463292d120a2299c69391150a9a405c7568e9d1a2646d42098dfb1faa32945618fa510aa38047698b831faa31949118e21168e42cc6db8cd702fa333c9524ed39da6479c31e8fe09f4b349c2a690171d5a3a746ce8d131f4a2c445f587531c8a0034864924316e24b2468d8e869f4b3f5463292231c422d1c7d291c5156a3f545618aa7170631949118e210c723a74699854d202e3ab469f8b471b6e43e4179880d1dee07bc251859b201a3f7c8028fcd1f7249b478a8d6700c2308c71185291a9e358c921919122e93e967d291c51faa2b0c6528aa71d3a34cc69f8c65244638845a390b31b6e2ca43c990a1205e3bda700c54d202e3ab461a8e9ca22b153480b8ead1d3a36746898b1121922fac92187531c8a00345b892c91a363a1a864cc65244638845928e9d236a104c6fd918b1bbe43227d2cfa519ae153480b8ead1d3a3f5463292231c422d1c8da84131bf63e9464c8cd91bbe359c8c58bcd248644528e2cab31faa2b0c6528aa7170631949118e210c72405c74e8d331a7e2d1c8598db721f247147008b3d202a349c5c18c65244638847ea86390a9a405c7568e9d1b3a344c8da84131bf637fc7f88db721f2335c5948cd91ace308c9788f9d0a9a33646b392f12166308c6578cab19ae2ad47ea8ac3154e349c5c18c652446388431c90171d5a3a746ce8d131a6634fc5a391b5082637ec6ff902f206240d481b903b207a2dfc301845296ff40fc77b8be916fe153466c8d6725e2308c6578cab1652335c5c18c65244638847ea8639202e3ab474e8d9d1a2634fc5a38ff11b6e43e48078adf250e1a1c63e8d2915ea2bec69e8f2d16f2153466c8d6725e2308c66b8b8318ca488c7108fd50c72405c7568e9d1b3a344c8da84131bf637fc4ed9049060e45249218db496f33c545bc91c302460c1c7ef90471c4614a46a784ed19363824890924317aa464494f51219d3a34cc8da84131bf637fc7588d97082637ec6ff8dd71d623e149038dd31cd637a431e8927140e44825bfc61f015a3c540308b8116f22dfc69e8c851e163c9c2768f5d193638245658af522924a1c9218db514c93e764138f9d2292449462292431a9a3ac46cb8ba32329405680a90a12126187c05685810c8a1d8c1518fb924da40bc78a8cb11dee01845bc8b7f15c234f47858f271f4a470c2768f5d03c2415c30182ad1ec1415e8638cbea3871a1c5c190171a7e3f5489291c31c7136d67588d9724221d4c5938fd5168e299c5618ca5216636dc2a690b11b6a336488e8d66a38b32945c18c65244638847ea8639168e42cc6db8f130d22276c04890b7238a4bea74ecfd518ca488c7108b47234a4b448598db71d3a2bfc5909057176e299c74e854d1576429c50c8d270a9a405c7568bf3184612a48c887790aca1d1468d909f1bfa324c6168e27236a104c6fd8dff0c22399c6f3905f1b5e365c6b48eb1173a2f6c71650a79ace2da463292231c422c8466c90151faa2d1c82b8ab5214e4bea55dc54d202e3ab474e8abb19b2359c8fe8ebf1a4e28647c18d15066249727c1ce27236a104c6fd8dff0c22399c6f3905f1b2e35a4758913717392aee7ea8c652446388474e905716422d1c80a861f1e263c246a28a8b122a11ec7ea854d202e3ab45f98c652446388474e9057168e42cc8d28e011c2a42348538abb1986349c61184a909e646447c14bb7a0a218e45c18f130d22276c04890b714ce471497d51c381fa326c8e14f459ad22e726d7cd15066236bc79f8ef11e8a27ec3918bb717cd389e63292231c42415c5908aff1faa2d1c8598db719ae389c6668a6715864054849847b0c3e41e47898f09208324545c0908c9d3b153480b8ead18ca488c71091b5082646949688fd51d3a320c5338dad1ca23e148208c6d19ae389c80a8e5d185a359c82a8ee905c617c47dc905112962e4470a80e90b8e06fc536831b205931b68da84131bf6320c6d68e511f0a37fc308854d202e3ab474e8c6d23162b942a690171d5a46946328c271ce238542e381bf14da397a572cae525913ee67ea8c65244638845a386c71f7233847004e5d994a3f545618c65244638845a38db72166335c8498e270a9a405c75691a525a239749648cb1184638bc7ea8ac3194a42cc6db8cd7234e42fc8054e2fa0a22fcc254894b09e638ba820d1b5082637ec6418dff0c22399c707905d1ae2153480b8ead18ca488c7108b25208246d42098dfb190636b47288f851bfe18442a690171d5a31949118e21164a31b4572918aa0834104636918b259207b46c38c26a08331949118e2116222c9c82051fd8a9a405c7568bf3159d41066a591e6a02f31949118e21236a104c6fd8dff0c22399c8d292d1202e410455d91fd16222c9c5928b212136328c63292231c4247f459290411576492c80b8fd5168e46d42098dfb234a))) (q (q (ReplayFast.packedGroup 6 0x49bc78292870332414496992d122ee455410592aea1f32c3c70d91e71d262c8c87c8bcd0c7a473c3668da0a47341dc9378fb11e0a4a1c2d490511f464b4c5809238a3ff2e74903510fa21e375a87ccb0f2422391444a89651a22386c8f38b231d262eac6ce8e5119ce3d043738dd3198a482483b5223961e394491192072422391444a90f912ca344487452239c362e7287cd0f91d26394458792231ba647fc7248dd6a1f32c3c3668e1b23ce2c647498e5121f2486c58750f99bae36848e6c90d239936866ce907720f633448bb9051070616bc8715223961e4844722889512ca339c93c4d19984a467c7754ad395a63baa749ce1b23ce39448878dd7095a32646d68ddea21f2c3c69c910f1c362e72587ca671ca2484a7c6d17720a1432607a86191e69493e68a8d131aca43c2632cc651bf6316420992ab165a2cc49275177984a316c8bb8c2518b62d948649156a2ef399461892d09d134b247448e7719be438a84acad921b538de6129185146a3dda7efcdc717363bea894c6111cce38f66128c9915be379c70790db0c7a479c5d0882d04e244428c6cc9915be2c0c9638e0f23ce2f5c8c64adf986230dc6174e4792ca3444723925aa31b30945818de71932436c70791e70c7a20b41388ba1222139fe61290171696357c9738c3705fa404482d86391cfe33848c64e399b0625fc5338abd1c722b7c9748b4b1fc938e6964901714ce360c6af918922d22efc4bf92ab209e39e46188c45188238e471e8b1f164e35ac89481871fbe2c0c71b92c91612360c5339169101a44946a6871f212a37fc6fd8db102f605841718da91c0e246c41e9176a12b3ac484a92069c6f32646ef8e0f231648446d88e370ea53f7e9648c25161238e458f8b23188231146168c311abe299c6c181870f3a2c0c8728de722d2215487890f51b2e32044068deb1d6241745f28dff1c1e35ac6d8912519d605841718f470b6638749705129a2524b4c9554e399abe299c6c18ae11c723f7c7c6879d21ca2efc5818de7161e4b2480b8a671abe38e46c18ae11fbe3e3464c879d21ca2efc5818bd31bbe462c8b48db1188a2b7c7f28f1119ba47746938e0f1aaa3444712816105c63a4a587d0f112ce299c6c1832b10aa30c46af8ae1161e399c68c8d9d16ca30c46af8d8315c225fc5558aa9177e43943ce91291962488a68ccd191cdd2c3e64c8de71c1e43c4908911d0ea52b7e6c18a67077e3f927c6cdbb234a360c5708c991bbe2d94618897f157a32945558aa91f1a44a487292ab1f362b7c969904d219649b45a392b11e2a2c3c6aa806119ae3f947118b0323160efc26c85291bce316442a90011a4e13b42a290f11b4236c27efcc311abe346271ccead1b3a2c246128c41188a30b46188d5f14ce360c4bf8abd15b2203455a8deb1e0a21545f28afb15fa35ac83d8e391e4e03f47ef90f921ca1e74808909116123ab46af8d83101a25fc5338abd1e0a2bf47938d4d1dc142466cb8eb1212237fc6ef8db119d63f5a87ccc2516123ab46ce8d5f101a360c4bf8a67157a3c1457d907b15b22ad47ef8afd1e4e38e407e8c2d186237ac5f28d6b255643e48229101161230947568d9d1abe20346c1897f14ce2af47828afb20f62b6455a8fdf255630b46188deb17ca35ac87c904515fa3c9c6a68d2710aa31f46218ee11b2e3ac46ff8df918b1440664f91009dc33ab46ce8d5f14ce2af47828afb20f62b6455a8fdf160630b46209091212a3b8287cd0f9202d3f7e6129017186218a40c390e5202243e67ee91e525b5346631481871a31327e6168a67160642446ef8ee123160e1c6d88c711a914246533905d212221546404ee18656383a5dfcd9d0a4647d2894cc25234a2b0c80890ef077e44a268cd0e51f1b36ec6128f8d1b762aac55492d125a635b49588f9b12422cd27c6d2ab20224ac44909128a12b4254688896519da339c5d68d17112a3e347a086e7212d425672292109faf36ec6ce8ead1b06356459392b11a4e32c463e8d55231631646d882e30a8a04dc7eb8f46a12336ec6af8ce721da490c2198ba31b064aac618905d1ae22e948549091212a3afc0c68d191a2a43945df8d8321da490c2198ba319ce2e9484890952152063468c8d1521ca344475f8d5f201a41746b8896f20b63b849648d9d14ce360c8b48c9920ba35c4695880d173a47d46418e3b23153b868f3878f1dc12efe9698baf23ce4ac4680c9211fc938ee8c78db09a33349c6128b09159a353487692431882357c6738d2f19324aac5b28e3d1ad634646188a6720ba2ffc93c8b9717322e4c71d8d0119de2efc7f28ea5193e0efc87c8dbb202e2d2c6af8b2703323c5495891e51aae3554872894f204943e6822896f21f140365848ce7193243b492184331746360c5b28e3d1ad641746b88d0d24f642a48f3818d0e8a2b346a6917b1abe14bc87cd05b101a44928e2cc2517ba467c72d524398c23f9293dcc251b061e3c93d8d0d1caa34ac82e8ce71a5e2f3c5d7882d23761d2c00a8ebf188a37946498f9317fe2e5c91f50c9986e4b426a4cba319d6352259ccc1d167147ee65091fa9fc334743939228a54b2f94859cf891ad5488e5b18f989707405c6c18b4b0c724ba465391dd197233845c14ed3984a2fd423e8c1d1da63dd25c1d0171b76360c31c8fa31e26430c2ab926ca5d346949744ed38f3a) (ReplayFast.packedGroup 6 0x309432787271801390e42d8e429beb3ab46fa4e43984a252c7214f859f0a443a88ccc2521c2207c7104dd39a2225940c6875317fe2e5c86b4d9b97ba307477591b3064d443e8878ba11b363674612910f1ba62e8488c8d371bae39447b3882d1d5234d46938d9d221e374c5d08d83223234dc6eb8e511ece20b469c8bd11ec61d2c0f68fe91be6315457190071b5a377a62ad06f186e2d9c6268c55242a365c8f58d9f240e43f4404861d163a3dec83c91ef20a24a9410492d29d5341dc83f8b25163a481c7548cf31a264a5c6d58e21247a2f9462d806b23e5374e8878dd71ca2374c9038ba11c2d374e8878a671ca2374c6ce8bf3221e375c7288f67223234dc58b90791abe20b46788d551a4e3b3c6ce8bf314ce394450c8d971a4e33c46aa90eb1bae2cd469a91191a6e443c7b38b1723de41e44168bd11c4241148288ba1184a357c7b1874b002a3fa46fe8c691f12314c0148cfa98d3309469c906f15a20cc46344dd39ba63a0c50c8d96a23336745f99017184a443c6eb8a671ca23d9c4168ca519ae2f44875911917762ef45808b8f16c62c5c86690430e3a357c70b920719e22cd450c8d27156235546cb8f631f4600540f68b6b1bfa37cc7ba8e21208a35bc7c4905115a234541988e0096c7405c5c7910f1bae299c7288f6722322c0460b8bbb105a329466b8bd11b062b0c5b18db9240e2c748d18fa3169a27742d48a191b2e3a949048c2517a220b43c78f6303da37cc00a8c930e9631a428b8d4d233a3d5c6a890df195a3adc6028c3ea1bf2c2486f85bf0e124a947909050a41348246cf880921bd3a9680b910f1bae299c7288f6722322d8c6528d83158636e49038b0119ae2c748d1911b182e41146ee8bed25a9385e8f58d971e06401c6d68ddea1bf2c748f792809b732eec8f592151b2d2d8e6128dd714ce443c7288f6722322c045c78c17177620b45e890eb16c62c74903863d04e244425b1cd9d202e360c5618ca515562aa466b8fa31dca41f483b8b6b04262d8c5708f98a237405c66b8b25223548f66ce8c25221e09c431e8dd71ca23d9c904923d20ee41fc5928db916aa437c70b4db9a08a41425c7d10f1bae39447b391191776366e533910f1ca2349c6e9882d17a23d8c00a8d951b363a0c8874d9b9b2e366c50c92069b3734146cd521591ea32646d68ddea233443c728882d223248548288b8f1b72375c7528d9d17e63a746128eb51bae443c5338e51105a446490a9051171e36e48218d5f07d22c5c7b290eb1ffe34b464b8baf240e00544c98ed1166a37f46378d551c42356c2648cfa9fff446490a9051221e2f447ff4ea59b2e3c0c8038dad1bbd33ee62d83311d7536e61a08db8966b36748218209114a2cd25c7d10f14ce394488c8eb5242a41445e88a6d0c7a2e5c5c792071432365c7ea8bf320a233ec3a5801503da324c77883311d4a2fbc6188c371bba31ac8ab4ea5984a2f447528cef1742308468b8bcaa33b33e48ce4cfb984a20b45e88ba11faa1d2c00a81ed1bca324c7c08ea519de30845e58cf319f53d965f98c25105a2f443f38f651a6229b431e8b8f240e2c7450c8ed11b2e3554910874b1bca30646ce8bd1208623fc6af91d298333e046568ea49ecb36746128bf30fce20b45e88db92086357c7b2874b03da37946f986251cfa11f47528c191dd63a046aa8cf1240d3d969108f651b2e09c450c92069b732f446958279174237943a58db91b81485675a910f105a375c5e89215208a47348ef8a6d1cb1477e6ce8bf31d6a375c8218d5f221e394490a9045105a477c6128d5f221e20b46eb8bd1222636748878271105a375c960917704163b3a889d2a516ca00a48bb91130ea60ebc6f286251cfa4af28efd20719e2355469391df08fa39628e6d1cd14da39628e6c2791bca1d2c6938d98a3bf2f443128de50e9608bc8ef8f62a54b30945a992a4a42b3674612921514da396290ad215208608244528b53254948564168bd104f22e846f2874b1a4e3d8a952d2a525a12cd65f98cf109b22cd47d64eb5a21e20b47288bd11ba60de475a8279174237943a58d271ec541169698c3720893ad66ce8dd71ca2374c8878dad1bbe326475a8d971d071e3c5d78ce71d0600525a0d01717e62d0459e9214a23339446eb910f22322c5c7b391cd23dd44667288dd7221e44646678ccd1b2e325c9035119a21e375c5338e511a2e20b45e89119240e2c748f78dad1bbe326470d82131b2e374c5d783791d813d9e6678ccd1b2e325c90351ef9b3a47ba70dcd9d1d6a446450c92069baf30945f9910f17a2299c7288dd7105a386c7b38b9f246e481c6938f63232e07b46e98d87143233c46cb8d0d1caa2ab48cf831d25f53d9e7b38dd6a4671e3c9194f67a21e299c7288f670a0a443a7b3cba1105a2f4491b92071ece2a6400a81ed1926361c8158a191a4e365c6868d9f1caa491488e90e910121b347874e1ba21e299c7289237240e386c50c8d96a08b309471090451ad62f927c9cc25001a45ec8e88cf925723e4a70dd27b1b5a377a887d10f1c3639448ff8d9d1d5a405c7498a671c36479c9118d831646335c55e8e51194a2aa458790eb19da2f34908863d0ea62eac68b91cf1746481491c8ead184a299c58792111ca2386c8f38abd1d26488c5918d830ea62eac68b8ced179a2e8c902863d239e373c1938cd121f2)) (q (ReplayFast.packedGroup 6 0x346318d1f830e0274956508b901a44f2836d0e519a2440c87850d78c7a2f346e390d720da48448458dfb245a104a845cd97198237fc3088eb1220643c47338de6a45b2b7c0d4922c9c1b45dc6ee524da3ce3c0c86d4dd58a4247da91dcd831fca2d2c56f8ac51bce39146e49293202248ec56f8ac51b924a4c8088b41171148ee6b28bcd130206a491d8dd51606439459291e51242046c5458f129713349c5c48a66a5271ee49494b899bce399c3088dff1b063f948ec8db115be2b1470e8dc915522b0c1df8f1121ca3b642f882e325263ce4808894b16422e0c82d4bf3983a058476c8eea9d8f2b3c76c8c398ea213cc75d4ee9a1ca2b440148f88959f2b7c5628acf0b8e30ba7b6c2a51a813b5e85792ab1b3a4ac610488a5254936766ce8fa523cd367682f8d691e06436a7d2c85521e212b48a950afa1ea425442a91e695d72c0c8218c8e9f6b4b6c56f8deb2556360c58d8b431f6a4b6c5338cd916ca490c55b90e5131a2f3431e831b15d53ed66b792a51846103c7848d55124243947da8d1b0ea63914857875117663e9255bcb431b062c6c65291e512422adc78483151f45363e18e8d8f2149405e66e89210e4a3d42946c5211c8a225468890e8a22b44549464af795ee405a648cd9d192136ee6dd92b0984b309476b4ad1984a2b42892cb0922492bce5848af2a3eb36748fa4fb19f62405a578cd9d15e146d68da8f6c9a8f36ec6a34e919d5a3a427c2cf851dd204644518c389dd33ba42098e0714e2416a5bad1b516e930ce6dd8c32a08736748214de99bd23e12808cc252021460e8c19016a58336749604cb19b3a32c2898cb09226142e66ce90b8a347468c80b5159a2b2405a8aacc2522a9457e8af9016a5934b247635169a59245a28eed1dd202d3c467889016a3b3476480b51e5a3ca405a944cc25251131ae5f98c6aa2d736748b55107984a441a897cb89225d48966ce9224a5473094951519f984a467a678cbf319e149ce9649272a19b36748665283984a4a0a887d24d221d4a166129284a20736748814c7d9d5a31f2945cc25251549d66ce9274a1c3309487051bda37a405a8aecc2522b947266dd91c8a10f421c80b5199984a46628bccc2522f1380e6ce8e02a2e745cc80b4f5ba5923d6a8adcd9d22b5454e6ce9152a27b3ab489e5189a312405a8c2cc25230935be6128d6ea217442c80b50a5a14a405a886d10d202d44268849016a34b3ba47c24ee59b3a3b9261fcc25187d3e566128f949ff330947fc52ad984a4ab2873cc2521cd3e3e6128f8e9f8f30947e35023984a408a80dcc25203530066128c009f773eec80b4f9f9f3e405a735ce6b1f092f966128be4a1df46948774c75a36a31d2879cb0921e53ea67d490169f673ecc80b4fa39f46405a62dcc2518b531ce6ce8c729da32fcc76851fda3fa38327bfd2c91efd41fe6ce907ea0fb367483e507b9b3a41ea7a8d1b51ea141e66ce9078a0ef367483b4fc9a34a14a2797d1b51e5d39de9648e769e4f2c247934f25a22a3c92791cb091e453c865848f209e3f2c2478f4f1da5923c7265ed2c919793c6e8da8f1a9e3346d478c4f159b763c52789cdbb1e253c365848f0c9e172c247854f099b763c226eccdbb1bb13c167568f0496ab30945aa8b89112d2f0e5588fe4a22336ec6ce90171b062c5c66b8ca71e12068c18a90791f4632d455b90a495d7171c5758dd49793405c6088ac5184630bc7f28a671792413c1ec9111124243942e38d5519c2442442c8d4f037e29b45588bc306363f247fb83af1b96320c8458db105c6355449090e50b8e347c2f88ff7204a3d1c0e68cf720b1422e6ce8d831bfe462c30890b921163262888cdbb202e308c8278ce11b062c6c6528c1116263c248528315156e47525e4cd9d184630bc6088ac5037e29b45338fe51562360c6ac8b1321da2f246b28e0f21160c6c8888d55124243942e38fc9204a39bc1539119219a45ac64790f521ee1c1c6ba51119b76367418d909514da360c58d8d5914ce44446dd9017236a42545ad8d83163614fc7e48e6522c233748f28f131e122adc389831523ce46f491a8f51013643d2888ce6f223243348b58f13191e43d43898e8323cd35d63738f529f9306fc2e38ed91a1e3f246134bc996b6308c6178c11158a3f945e18bc9236a06fc5368521063606a46e583af1b9e3fdc23c8d5b188e171c79d8d751cca3534737892119ba334478d4bc9984a399c6f3909518222b145368bc9178644447338de7158e37fc6118c2f16b639e46088ac5037e29b46c18bc3177a31948a2828f017e48441d78de50c4a314c0d48ff6a223479c4168271222131466ff81bf14da35143548c59063606a41478dcb075e362c7fb8c511ed52b1e6ce90ed1bbe36b46118c2f18222b140df8a6d1b0635645e18bbd0c22399c8458de7158e451490883af1bca3c045c9925e9e03189429f87071e023ac2845ce671c1e422c7f24ac78c22399c6f38d8321da42546ef91e71b5a325c87a9039246e3ac281ccd9d223245aa8a2d14521e92b165628fe4a1172ac45334ab9957240e48454ab9957229145634b4189b23f927cbcc2518260b047cb514b9bf6316420985c520b53f7e6ca8e291fbd2b760b0929315ba452a7efc5211fbd2ac680b8b431b062c6c65284d9156a42945588cb519722d027b3c72720c9394675892069baf) (q (ReplayFast.packedGroup 6 0x462c64150fd9b061e3c6958d2f20ba2f445d791bb21fa00541ae8d4d19263bc45cc9240a1fb463c2828d830f1e2e7c6958d2f1a2e2e1c82e8bd1105a2ebc8dd8e830e962a640f68d4f0866202487e835d217637947f48df31bb24ab48978cc7255a299c6c18ac3194a43b46778fe11f862c046fc8b4722363ac49038b2123aa3e8c2098cb9196e3c0c8d24cc79f8e29b418d91f7037e490421c86cd0b6a2ee478b8cc6a13b44646f8d05125624112781c0111ced37e68228e2120a2316c8c48d6ea43f3a5c82e8dff0c22299c6528aa921da320490f8c9d1bf2320c8c58ccf11ea3c0c6c18bd1158620b47d886190a0a352c3a58a9903da37946f98df11bf2487c82e8c811d2e320c8c58f0317a2299c6c18d4b03da37cc00a8e290e963fa46f28a9911ea2aa466790ed194a2b0c7d8882d173e353484e8d4b03da37cc00a8e290e96379454c882d21da0de487d923f1eda1a0417190e71f0a4a4c88790452555427684e8619105a43b494991f7208a2e4c95584129727299c50c8a67193a2e5c5c98b991a5a320c8c58ccf11ea3c0c7928d8317a235342828d4b248235ec3a581ed0d020b8c6aa8de5234a48fc8ec82fb1bae383284ecdd921ce1a04920883d1ed937c67928af71a5a15e44658d5f23ee370c1bc90fb247e37a48738c211be240426eccc3720de3e027b6cd4d0a0a186487692411e720c6c6eb8f6d1f8d37e6533905d143232027b6c8a9208a38849558c5b040637a290fd05d190235c4533885523cd49065e886190a0a49046a54e5199a6334472852c9a0b64b246d84e6d9136160c7948f2b103a39b27a9cce717461d14548911d2152324c8278d4f10122b3482d8d4d07b22bca800c52f08764b92684cb1b23923c4c898c3d925492cf634a862925c9370682e8d7123ce2e846e052cd90de30744468f95259a3aec97385830952464a7cacadf08ba2b12663cd17198d380672287511b9e2b7c7008f9515ce2b128a2ca6715be451459e90111b7a44c46848d0f16060cac42a90009a132b7c59e9011183a2f4c8a28ac508fa11748798f75126a2b7c59e9011228a2b1422e847d14da342468d8c2f0b8e0c6c80e4d09926a37f42f28adf167a40448a28ac508ba3f9479585c71d0e4b9a879c79d103230ba6decbd315be43dc6898dbd1c8a373c1938ed3158944c682d8d750a46299c19590cd10aa2b7c59e9011183a451455e8b191aca44c47338c8f0c220de46ff90f10dce43cc684852317a62c645f2915521c241ec69b8127131235ac78282c1025a35147bd921f1ea543ce6f590f31bfe27f462c8ed9026e1b340bd92171ed943ce78290f31a4e21146a68c591bf22b12898cadf1c1e44c27b6c85d1e7535d656f8ad91ae944c68768c991aeb37ac87090b89eff117460e8eeb1eea1874511919325592cf6533905b228a356459e911907b2155c9528f7f1db21c4c55e908b10aa2c0c6f390f119324aac6ba8adf1fca1b34562817b22622ac47b68e0e9eff416c5338b190e262af46528f7f1aaa3f945a18dd9062a3e8c55a8cb921493dfe82d8b3d07b2155c95292ab14ce1c4c42a8d59223235d48a28adf1efe346c56292e5184e171c0df90ab00193dfe5e7905b167a0f642ab92a52556299c38988551ab244646ba8d5f228a2b7c6318a911bfa3cac7bf8bcf18c639c4611843321393dfe97285c7158944c65a392e9077e3f9259ecfe514ce2af482d871321162c648a28b431e262d0459f8855167a355478a91c915be2b1465283151f46349c5598cd9254a4aac5978b2b22623dfc6a6924f19323db46b28e0f21e2399c3088e3b1bfd4b8636391089edb2f345f58dcf08f20c6c79d4cff9d4e33fc7fc514594ce2b7c872914521ca416c7b68d4506e627f49708a67065621546af84b911160aa44c58a73254a4aac5978ad91ada2b1c82c8dff1fbe36c2970cc1d20b62efc5e98a67065634ac6cb92e115c6349c78f8d97183a2b7c09b8665051e3f6449a822f1c52362c7f78ac51e763dac8fb92e30d623bca78fcc591e3e33b46e587531b9e345c1938bbd16713c7e6418dff231618445b88d9b1cce383c73a52e19b2e30745df8bd314ce0cac42a8adf20b237fc62c81370cca0a3c7ec8327126a08bc6e78e291b16372c9708f6b1aa23c7c5958deb193239e4707919f16053db653390e50656416c42a8abd21163db46af84b91116262c5399059254a37fc9558b2f165635b45638fdf1b613db65338abd20b6422c64c90e506562efc7b68b031c1e21546f390f1246a2f647128dcf064e4a4a8a2d0111fca2ad48f24bbd8e3a3be26fbc1371fb237dc77d4fdf9b2e2b7c60e816105c639e45ec8ad31fbe24d273ccc991aca383c8788d9b16052b1e6508cdf1e3948d656f8ac4a1ef2b7c87b4f6d94ce21545df8d75157a422c1958f6d1aca43c45b88d9702c2366a6cbcadf0f722b125b8cadf233e061c04e92e51bd54b5e1df91dc9edb2f7456f8ac5113a0a947b687531c8a373c68f800d064e2dc496b4d75957a422c6958d751a163434878832b1ac935d664c8b031bce436c8788d11173a383a82cca6710aa184473390591aea3ac46cb8d110656481a82cc6111cce379c5338855193243c46ef8dad1d622f7482c8e2525be383a6bacde720be34ac6858d0d190235a482e8b9d1c1d389656f89651c4a43de1528ac4a0b32f7456f87531c8a) (ReplayFast.packedGroup 6 0x3f9c9648adf158a193c5cf8619063620b45e88f63002a38a479d4bdfa2ee4794822848b17be3e5c4168a6d0e9649246968ff4a59337ec2098d4d09e617c49644fe7973e186484b8dfb08262b7c64c8bab14ce41747f28ac51fe6320464e831b21da4aac6f5882d17a229b47b1874b153200540f68fe71fd647dc6c98e291be634b492491770c9e3d64822850515de3cec77d8db11a9a13cc37c8d3b19ca39dc82d8ea31a9e2f2441885e31fee15d45f14f598c9e122c8aa847d1eed49265cf8bd11ec607b46f98c9d1bf6104c88a905b249236c40f491e5208a365c23e8e369fe7186469590ed1bf6104c955905d1a5e3fcc30c90ed1bf6104c9558a67077e2ebc00a81ed192637cc799917723ca4a4c8224ff39b0620b45e88baf23763a0c3a5801503da353c7f991f7192637cc5218f3322ee3d6424592e29eb341145a1918312423d62971c31b1b2e11f49718f77188e423a89ece3925d645a4726d04f1c9a36c283dca67157a351483d913d193141ee8768dfb08264aac6c1854502c231648228b2718fa3262799cce71a2a1b347994f97973e4a527accc3325492ed68a291e69a4b34944e38f46970f337496b5097a0ba425c5c38bb51eb232025dacbcd21da4aac2098ced14ce34444b292110ea6391444a8d171746339c55a8ab3231e42a493c8e47234a353c5da8d4d198639da7acd097235a299c6978f58970f425c82e8b871f2e299c82e8d7120f6425c2908b87129634ac5eb8dc116c2227472c4b6197422f5c5b08cf3251141ee42a91e69f2f320468889651d954a8e5eb852119da481495151ad905a46b27bacf971ee92e1e5c3909720f6443441691aca21b425c5d58e9714ce37fc82e8d7123ce443475892131a22259467392111c8a373c44a8479251a357c61d8327183a46e472c4c3ba08a4584366890718763d02946d2111b9e0c9c5e68ced1a2e2e8c3a9920519ce34449468b27208a16cc61e929315f63d3a946cbcd175625fc74b880d1bea2bf47938d4d1c8d41ee84b8d17174641ec6c1905d1ae2325c8f3914508264a3283dcb1f1ce92bee8f18fc6a21b2034591910d1bea4a9457d838320f546b631e8ba1235a33cc58fc2710c7a2f349448d4a970f425c82d8413170e39d4946d211251a24fc8d286cd22ee337c5338ca11a9a2e8c3a98ce7156a39dc6a790a89d1349cc5b38e88970f18f45cf8bd704e2345c6a5928999da2a649029288a3f73534366893f23f542ee31c9161168e3c4a8fdd1fb2349425e5d59096a43f370c6415097a12e487c85d894b1d9142ee90f817b2176360c82e8d71170e479c58f8a67157a3a5c6ff8611228a104c9038eb1095a440c648832b1d2224348a98cc11ca2320c6d08d5f1fb6370c366889506e21b9c1bc8f5f205239ac71a89fd2209481e82e8d71173a481a85dd21f1d2e41746b88b8723ce2c7c0bd909719ce37fc30890bb1906462c2568c9118fa370c68386e706f23b2c931905d1ae22e1c8f38b1f1d2e37fc6ae90fd1ce64142931d26322ee1b347a08895031a0dc470e8f5f20ca3cec735831b08262b7c6005263a43e05ec67390ed255641442098e731cd61b347af9262a12f487c82e8d711d2e2e1c8f38b1f212e360c85d8c831bfe18448c58c911b86341c0bd8ee5212e360c82e8d71170e479c90f8e9707be193c5749105173a2034641918b164644648848df49dcb3b2c739905121fa45da85dd05d1ae22e7258fcb23163e42ea87ece5120ba35c48f390fd23eb12b48fa8ee500524a92739d05d1ae22e1c8f38e97173a2034641918b1646368457d8df4a2132bec83d50979aaa41746b88b8723ce487c74b8dff21da2c6484b8cc11ca205ec765910917ea30c461b910522ae39cc5ce880d07be320c710918b21c2243483d51099bfe3a5c5c39097198239447ed818d1bfe3a5c5c390971ca2330465a905d1ae2479c90f8ba314ce2af467390a9223a2bbc6a78809255a45145b38413234a05ec8848ca11a9a1b3455a8e88a2133ccc44a83711b92375c8bb8c5b1cca414484591091a8a38845e98c1d225d3f6e74b905d1ae22e1c8f3813d243e339c0bd8ecb17fe43a48a28d2d14861b346f4917720a22e7440684a519063e7c486918a9fd31b9c3668f40a12f41746b891e7220643f67588b9d240d2e1e90f8ce71a5e345c5c3905d1a562e7c3c790fd17a220b45d791bb1d061d2c54c801503da3afc6a790971bca3fa46498fdb1c5643f27edc433101227547ed906f233a3fe45b38bd11fc2362c7f58de5105a1e3c53390ed0a0a4b4c20991a5194237845cc8b97148637a478b8b9919de1a0460192410b6a2ed278bcf171f1a364c2da89751f8a2ee45e386251266315c73e4f8da48234ec7448551130a3e328cecd2f17a234ac82e91bb08662ebc3a58d1719ce2e7c3c7882d1d062a646f28fe9002a324c8378ff91fb607b47f089d50a0a46747148b99172e3b5477d86811e2e439c5da901d1772314c312519da3ee46749148fc69cfb3dac5f14de1a3ee3bc47e389e71bc22f2a837cc37240a41bc67a916d1cf93f6e5d78015192634543668fda9fc3304c38e8ff9037e3f1c5e5ccef18422f2a663ce2118b641148288df922d202348d24dd99bba4b2c5f692d4a5a72b7c95590e5209e365c8c192d29ed32b7c6f54b958a0a1e3c79988951d7e38745ca8f68a1fb487c6ff90fca177))))) (q (q (q (ReplayFast.packedGroup 6 0x304477c8d55170e25d44994deb8322425a74dd097190234bc8768e9b08262b7c6f5905b202245e45ee91b3064e3adc84b8adf21da37ac6408d2f202234348e292429d37425c6408d0d1a5e05ec8c78ecb234a41448228c1d02c23a6c7568d4f08662ccc5338ca1190205ec84b818d1c2249cc0f492809d5b425c6408d0d1a5e05ec7659051208a2e8c67390a90bca4a4c8824e899a9a3a2289bcba10dbe2e2a640d05d190234bc84b8d7121da326489b8a6720ba21546405137a3ce2e7c89b8ead1ec62f846979097208a467c9688bf51cb12f8695584131bf637fc3088be114ce327450c8d2720ba35c48f39097222a15e46d99197243d2f8691990509ec73ab47b186df173e425c5ed8be117162a640f68d871be649548388cf5240a474440b8ded25593d8e5338c99173e425c5ed8c9d1a5e2f8487690452556104c6fd8dff0c223d8c67a8cf71a06342c30c8a191906370c2bc911520a22d6454c81ed240a39548544f63973e425c92a800d0c323afc7b15137a0ba35c48f38b9f212e2f6c64c8d2f21da360c89b841315be4aac8088b710dbe2e2c0f68cfd1b0e416c92a81111a1e3f9c872513794ce41746b891e7173e425c5ed8c99193a34bc5f08dfb1bfe184489b8a9903da3afc67e92a315de361c8d28a191906466c6e185791f26357c883911518ea41446aa904515ba39627c9d05d1ae2479c5cf909717b62f848bd8f9319ea4812919ca5522f2388273ac1111fcd3ab65cf90971a5e441c7568d2f212e441c5cf8bdb19ea343c62d8e211cea2e7c84b8bdb17c22a6490292329ceb122c5c54eada4aa003475f8d271ec534be82e8d7114ce34bc8f38ead212e2f3c73a841302f6374c8458f0b16ae338c6af8b6d1dda2a446498e111e66216c8dd4ce3968a339c5d1918f215246946a78ce31f653c2e8458dd31e1605ec84b8d0d1d953c2e82892a516ce44745994ead90aa3202845cdd319ce326482e8d711a5e479c5938a67157a2aa48768713211620346c18c7d1e0a2ad45a38ba3223a2bf48548d4f1f923ab47858e2316ce0f648264ead9d5a2c2492b504da09a3eb26e9d0971cea104c82e8d711a5e479c64c817b19ce3a546868d59031a1d142778dd31c223a2c799917b248a353452c885b234a357c7878de916ca399482e8d711a5e479c73a84131bf637fc3088a670656337c6418ea71b8539967328713101a12947934ea799961f1c78c4e65a2ee3994297905099fb07b46c38a9917422f6c5f08809215233dc67e9255240a2e92761d0511d8647948bb4ba58a5e10ec9564d2f9a4e32645cf905d1a5e320484b8bdb1cea104c5f08a671ec61d2c54c81ed1d7e361c5d28b9f1ec607b46c3874b1b162a6464c905d1a5e3204416909717b639d42098be11a9e3a9c5cf8f6303da3afc416909717b630fc5cf8f630e96362c4168e7508262fd46258c15182635143548e6b026e3dba625c809220930fe72a8f931a8a353c3a58d8b03da39d42099097188a30fc5b38c4b18921a548dd86a91cd604dc7b54ea79d4e304c60a8c31186e481467a92551abe33fc0888f0b1aa20bb46458e6a99ff20245994ea79a9e3afc0f68c9920ba34bc6408e750826425c72a92331abe311461f8b670d2a46ec57981191a9246925d2cba519ee33f467592551d4e48148d28d5f255a33fc621852f1b12360c0088c4d022213b408c86391e193136828917723ca4a02919cebf212e2f6c7c951bba0a245dc8c192a49cab361c1788c3f08764742697c82d212e2f6c6958d5920ba34bc686878f1caa2e7c5d791bb246600540f68c45189a324c8158e1113ee3ccc7874e75a0ba39d46408b19212e2f3c84b905d1cea32046868d7123ce32648768f53212e417473a8c8114ce349c55a90ed25562b7c6f591791dda2a446498e11066239348bb4f53a0b64514389900d1ea6491273ad0ed255639d484b905d1ae2299c6938ab510aa479c5d08e4d22ee343c92a800d1d7e3d8a73aca6721da4aac56f8deb212e46648bb8ab51c992c665d0882d212e43b43c792331ec614fc54c911d248539368f28fe4a263155c8984ff395be3f945628ff324a53d8e4168bd11ec53fce1df8d5508ba477466e9176a12f43b484b8dfb08264aac56f905d1ae23f94562831b1fe6479c7268d8314da451458c8e7502f6216c83d917725be33745578e9719ce3bc484b8dfb08263fcc82e8d7123ce39346c18e75228a339c64991b09de33bc487492fd148633046888e0723ea320c7378dc30f8e252c8d08ec91abe355479751b190123902557c517088e2abc8d8507b9bf6104c7268d8315d24512726cdfb08262b7c562831b1fca43b49558a6720ba2154640817b1c9a45dc32786cd1e7611e46f78f329c9b393482e8a6710aa32040bd831b21da37ec20992ab15be38a483d8dfd1c5205ec18d90ed2556299c42d8f9722ee193c6038ae718c141ee82d91451932203483d9249227a45da726c93520ba299c1df8855190243b46fd841325562b7c6f58cdd23ca4b5c8228d551c9a11f471b4e4d9bf6104c56f8a6721da416c8a292eb22d238e472652498c9e1b3479a4f97877e33748f292d7208a355451a8f3497bf2d2c67086c71f653f9e56f92eb01364a944c591249fe7326482e90971bf6104c7f28adf158a3fcc6408619063643b49558deb14ce3f9c1df8bdf14ce425c6fd84131fca) (ReplayFast.packedGroup 6 0x439455c8d5f15be2dc48088d0119be36c46a98d6d1bf62f5c7a08adf16e2404458d8ab91abe340466f8db11ada37ec7f28e1519ba2d0c7a88f2f1e263c2404d871f0ac2356c35487131aae0a74703907d18b21c5c6fb85d31606466c5ca800d1aca48b48124f41991e2bac7a08cf11a9a026c38f8e071c0635941718f1d245a2b7c5b89011163634046af8f131c2a351426b8c791c623cc2701d09521ea45148f3878f1c063a2c44a8ebf175d2f5e84b8d5316be2b6c56f8b71202243946808d5f1bce299c84a9083228a479c7078bd71fca33747a88d4d0136391c87a4cb395be2dc48088d831a023f945c38a669e3b2b7c5b8901116863f928decb470c723c4a55ccfe51abe2b7c5b890111a02337c56a8d3f16862ae458d91bd195d2ae66c18b8714cd46f63898f12995f2d0c8f28caf16363c4c7848639062a2adc55c91bc99bf2cac5978cdf12023c746598f5096e3357c5b891af25d643cc8728ac716e238e458191af20b633448a58b1723de02f46af916b15d62efc9758d9715b22b7c7f28ac525260c9c6f78dcf227637dc93c4ac79fca377c82d8d9716562cbc56f8ac517a62b1c66e8e67160618446688dff1b62240465e8b3f1ea12b1e6f38a67212a2b1c6d8918b177e2b748f34ac792022b1a5cac2e3212a43d467591e71c0624fc5ca52799aca43d47d08ceb24f137de18e8ed0a29738e473386111bfe46bc9758b311656360c60e816105c63f947e4ca671586365c5a583bf1f92349c6fb914a9c734bac56c91af20b6299c71c909725d6379c84a8a6716be2b6c8d7905b1abe45148f390831c1e349c87b882d2552365400a8d989c73360c71c8bd31c7a3c447f25083994a334c7f28cdd156a0c746358f511e5e429438f8ab3161a420c7d490c50b854bae56f92eb1ca2365c0b08c1d05c6494c84b8b711abe46bc82d8f6922aa4bac6c18bd31ca242e417181611b2e2c0c8728adf1892311c7c492a719b617941178fbf1b263f945628b491b1e3ecc7078d4f130231dc7fb891f17c5494e9218c45158a494c2f28fbf1b2631dc5f18d271bed42e68728f6919ae334456890b9219a31cc7c48a6719b63fc46db8ca51f3243045598fa89ca34bac6c18f6922aa46bc82d8b711abe39446f38e67160618445688dff185a3e246d8885922ba2d247f24e51a12e357c5b891af20b63da48aa92eb1b0643949558adf188237fc6d88d971ca24394480918515a139465818e5119a639bc707913b1b9e0c9c9498ac49ca3425c4808cdf02c2365c5e98f511fca396418e92531c1e0c9c4c08dcf1a4e371a620cddf1b5a18447588bbf217245ac86690db21e2370c74191e6a30b3e245338fe510b23392975cf6915be455487291af20b64bac82792ab254a46146228c4116e2357c7158e511bce399c581861119a237fc8da923b1b6139467158e511a662f4c7b48adf22aa43948d7905b25d64aac9528b711abe44a471c905ea36b13b448091b516f63c82894cddf21ca36b43088eb11cce33445df8e7520fe13048944e7585e638f2728d0971bbe2f4c56f8f6922aa43948d7905b25d6413c6228b711abe36b47288adf1ed2455487291af20b64bac8278c4518824aac9528f8916e2357c6ff8e751bce35945818cd3163a2b448f78b7d236a48ec6d84e759ed22b7c8aa90e5235e416c97592ab254a2dc473a8e3920bd39463088eb11ca2399c5df915b1bce0bcc0be90db21e2479c4168d9ea4770b8c675923b1e8d39d684b92c119022c0c707505f9b2e2f4c56f8f6922aa43948d7905b2556417c73a90db23ce2b74562505fa0be3fca6d4c2e31b5224fc6c08f389fe7365c6ff8bd315be3da48aa90e5235e416c975904f188a31049558a6722d236c47f9891b1b5235a48f38add15893fce0b08dc91fe532067f28f1114cd46168aa91af1a8a461487283271b92425c5e98a8b0b52373c640905b14ce45a46a48db0990337fc3088d971cce3f9466e90a5063a372c707518595be365c9298ac4a35f46bc8c28f689cef2d1c592811b1e252fae7008bea9eeb2c6c668811b20f2068c7844e6f9bbe33446658e6f1b853ace5d082711d652e2e5e88ba106822e2a8c9cbd30ea6373c6ca9193064e3dd2672cca103d2339473b525b9c8a349c92d4f419ea233747f24ae789e62b9a63ccbcf1a16260463c4b999732339c7a04d71920e16cc62d8e20a0bb292495a8e311e753dfe7ca8adf1e521d442c18dc91efe2b1274dc98b25492f6e73791429bbf377c84bd097179e349c5ed8e9b20ba35c484b8c811a1a479c64c8b9d2436320c93b8ce71a5e43b474a8e1117fe35346968a431e463a6c82e8d7117b6479c64c880d1aa6451409e84131bd237ec2528dff1f3e18444158dc29e47360c4bf8f230d0e0bb42528de915be4aac8069011254a14fc9758e071cd649849794f23a12e320474d905d1ae22f6c8f38ba319ce32644068f271e46357c6a791bea4ef425c6408d0d14ce3a6c5d18ce71a5e43b40c683711b0e318c93b9107223a2bbc85492431a9e104c8d28ca119be240455a8e7697b72f6c5d78c8097b732043c7909717b63a6c6a98d0d1a5e299c3a58a99002a07b46c98c931b0e37cc8158e11192a49dc6338d4d1abe441c6ae8deb1d2e339c5cf927b24f22e9c7318d2f212e411468f8bf51cb1398e85488171cc637746a78c4515e63fe47878d45182a)) (q (ReplayFast.packedGroup 6 0x3dd45a18fe49637377c8728d0116363da49558f15168a30cc8c592a518b21c943b68f08a3e3342c56f905b179a47c46c1922d1b5a37fc8668b031bce31047b492ab17ca372c5d0925b0dd614141d78dcf1b2a0c9c00a91cb1dea404405985ad16363c5462c86a91a11372e68590cd1606379c6208f6917ca4aac6d68dff245a47c46c18bcd20b62b7c533863d1b96451429083af1b9e479c23c83272396404458d91311e2a34246a286a918b204dc79a8efb1a9a34ec1718db1158a3f94672910b18a23ddc2ed81bd1ad6356c96389f51f753c565a18fe49a1344c46848f15239234043b68d6b21ca396462c85c71eed433656f8dad245a47c46c1905b219a41b46f38c8f2276373c19391cb20223ac41d782951bfe342c8a28521235a479c6c1916b162e3a84373921718b21aa43b68f1516863f92836d05b23e2360c6ba90db228a41b2620d1f11b0646b45da51cb96e2472a758cd5f239644626d6cddf20b6342c6d68eb118823da430891f11b06399c6f38d75228a436c5ed8c9723cd31066ef8c4121ca18447338de71a1636b475891f11b06416c5da8c971b7a40e487a4c419bbe18447338de720b647c46c18d0b1b5a3ac425c8c40a3e348b48f88dff15be39fc80f8dcf064e472c8088e450ea23f945548dff1cfe34048728d131c3e4b245334aa9a3b236c45548d130be2387a554d0e5170e299a8f8cddf15be39fc80f8dcf064e472c808905b179a47c45548e2b1a1636b47588ad31fca2c9489491bd194e2f7c55f8523167e446c6588ce121963eb2569d01f1b9e0c9c73f8bcd20b62b7c88c84b921c2307456990e50c3a464a894d1291bbe18447338d0b1b5a3ac482d8bcd203e373c19391f11c5639fc6998adf1a5641d473a901122323f9459292e1237a32c459f92a519c24aaa894c6111cce379c685905b179a407c3a98e7f1a66479c84a8fe51ed24aac5ef8d6f254a10cc61191912251407e5e68adf1a4e371c4c08ac4a4b72f3456f86eb1b8e26045624ce1a1de2b0c53351f19cfe2b7c6a2863923e240425dad09517694b8667092e09a17342c5ea925b167a00346314d219a42407a6b9cd0f23f2171c6b94f778aea247c7fb4e0189e638025f5d22d1a2613cc5f54e1f95be2b1475d8f290b8e346c617516599ca299a795d2c914cd35ce6b98f2a97b735d4870916b21e14b166728f9516e2353c5958859209e308c68d92c49d433a846b48d7517b54bde56f8ac51db239fc60e816125ee30bc68d916502c21d442c18dc91c3a387c7bb8c0b1e61459675d8c0d18123ddc2f289351c3e4592762cd1d1d8939fe7f29097167a2b7c5b89011160e416c73f8adf158a32cc4c68d13210a39145338ddf15be2dc48088d5f168e18e48d38f13164a47645ef8cb315b64b5c7b4904f19864664622918b1b620b8c6758f469cff449c56f8b712022357c8d391bc960f32cc13e82fd185d2cf66599199167a3da28d3cddf212e2b7c5628b71202232cc6aa8b3f234e2c1c5928e7f0c52462c8938d13210a373c23c8a67063614848bc51a794ce377c84b91a71abe2b7c5b890110c722d1c78a8b3f09b235545ef8ac519662b0c56d8e7f255618a4952918b1606018462c8e0f0a8a4b2468990851b9e11e473051a79abe2b7c5b890110c722d1c78a8bdf194e335c8ac8a6715862b6c88d92ab254a103c65890bf234d2aae5558a6695532aa453352259552299a56dcac319662b7c5b89011077e43bc73f863904fa416a5afced9002a38a47f29179a5923cea659cadf16e240448728d0114ce32cc5c38fe49967425c6598dff0c22399c6f39179212a299c5af8adb21ca357c6c1922520b6451484191e7235a383a8bccddf19662b7c5b8901121ca34047b492ab22f22b7c5b8901121ca34047ee92db170e299a8bccd83168a462c8bc905b1f1245ca659d0e5196632bc65992ab1ed22b7c5b8901121ca351c8bc905b22e62d0c7f24d47a1ca32cc7b48adf16e240446808b4516062b7c5b890111f12425c9558d4715be2dc48088b1b1ed22f946808d5f1e263c246198fe51cb2355c3b68315254a35ac6538cdd23ca316466c9183188e47546c7891f156e2bb4707904b245a2f344c090171f2233046a04caf9b062b7c5b890111a023f7496d8b8714cd45ce56f8b7120222c6c6808d5f1a7e3c4c6198fe50e264a948c1917310b2033c65790169f132d0c7f24d419b9e35026a3cadf16e240446808d5f168e30cc7f292a519ba33646a39182968b2b447ba8b451f1132ce56f8b7120224394659905b1b7640047598de7160634047ba8b431fc93ace84b8cb320b643946dd900115be2dc48088a67212a3acc63290e514ce3acc56f8b712022357c66b8ab71fc931965818b5b23ce46b45e18e0e96b7425c4a58b5b16be4a9456f832b18ca383c09b922d0a422f3431e8dc70ea6373c7e08d7f08f24a2c89c8d4d191a36c2836d1ad23cd3ace56f8b71202234045c38fe4a44b377c84b8adf16e2404480090e51abe36b43088eb11cce410c6f38dc314ce42546408e0f244a066c75991e710aa41b45e691ce9d670d047594c8199022f0a6ddcadf16e240446808d5f1b0636ec8008ad9157234cc66f8b252319337e56f8b71202234046af8d83168e3c4c54591e51fc92ae684b8adf16e240446808d5f1b062d1c8938f13151647947f25241a482479a659d0e51966) (ReplayFast.packedGroup 6 0x3a6c5f990e51fca337456f8ac519a60c7458a8df71e3634c46ad831b1fed3a6e7078e9b17a6365c56e8bb49d373da49558e9b19a2332c6704e9b9d36399c3088dff1bf6353459e8bf321ca33746598f511e322cec7d98bf3196643949608a1319c13ece9528fb310b236c449f862d17b6381c58187c720e53ba682d853110b6102c77492ab191a36c46ff86111cce379c70790951d322e72774d09715be2b1460e8bf3196647c49688cc11dd22fcc8728fe519ba0c745ba8f51254a2dac8528ab514cd3ba67078ee9001a37247758f7917ba288c5688b029dd3425c56f92d117e62b1460e8cb323e2383c6b28e670c2237fc6fd8db11c0e448c5818ad11dd2288c75e832714ce36145c58d9ca2472b7c9688cc122462fcc8728fe519ba32cc5ee8c8f17ba2fcc6598d0318c5323e64787c71e3245945b6904f180a33e46314cc1a12e30745f98cb321ca47c46608cd119a6383c5818bdd1a320c9c7388c6299c32c0c839d073191d3a6e5f990e514e63a6a59ecbf321ca337465991f11bce3594669831d18d63d4464784b920e62c0a5f9d09717e62cf458191f11c1e2b7c7f28ce1160e2dc48088ab114cd2c1e6ef909723e22fcc59e8b031c1e33846c18b151fca2b7c562918b160e416c97b85f11b623cac6a78b2b10b24aac82792a5184646442f2929320222d045a19131081e3c2297bd09719c23f945f98b3d160647c47078adf25ee2b7c5628ed9252624d46fe8ebb181a349c76952f7a0222ac45334f2b9a9a33945334ce19bbe3f9456f8bf3167a2c0c8c58b0720b633848088f2b25ed338684b91f11c1e2c845a08639237a44c49558a67156a338259ecb3d1a1e387c3a2917a9c3f387c76c8b3d15be2b147f28d731a36095c97391f9037e42ac0064d739db22b7c5628b3d1ae63a1c6174e6d8e8a343c83991f91cd9387e56f8ed9167a343c70f8ac50ea23874693831b1e752c1e6938ed909e62b7c5628b071a7203a470e9029159d34e618d8f3a959f2b3c75d4bf397e613cc5f98adf1a7240447ca8c1d16e22b147f292cd159e30246e48ebc97e72b7c69c901117e6379c73386111bfe416c6938a6715be2b147f2831b1da635342f88db117a611f49624ed395be2b147ca8f3b01d238745e98df31da52fce56f8d3920223e545b88bf3105a349c7674bf3a0b62fcc8708f69212a299c8f38bb5157a360c4bf8ab525d22d2c7f24bf3a0b62b7c69c90111f2a2dc45f9905b15b235d470292ab1b06490c9528bdf1fc92fce5f9907d0a4605f486d8fa1236d41f656f8d3920223e5483e8b111646436c7bf8ac497e7425c56f8d3920223e545b891f1199a33147078c8f17a60de45f98ac5126a11f418d883120393dfe56e91e6a487360c7b490e115be34e48088b7116ce1304892924320fe353468d8bd319823dfa69ccd391b063564763905b207235d48938adf158a47c45a08d651aaa45148648ba10a0a317436690f0a193416c6ba90db23cd3b1e8938adf158a47c45a08d651aaa34e46c184f3160e299c763831b1c3a432479d817b1dad449e7f291f11a72449c6b28a671db2360c6ac8adf16862b14888831b1abe446482d8ec709e63afc70e8f3b171605ec76b51279786299a69cced9212e2d1c69c91f1224e335c71592b11e263f949168b41256238ac653922514cd3c4e7848f1311f22a2c48a8fe5194e468c8ee9159216232d4075907917024232912d09723e22aac9128b471a72449c66b8d3f1586446c85090cb205e2cfc5618aa715e2333c77b8199095a44247824b3f95c23e6a916cb41245a18446ff8b3f23e235945338ac3212a2b7c5628fe506360efc87781991a4e479c5af8bd11fa92cfe82d863919c22cfc7f252b1a5624aac85b83cf19c22cfc7f250b7a16e32d47f292d714cd42de84b922d0c22356488c905b09e64ac49558db7114a37fc7158b471a7247c48938cd715be299c6528ac32236428485b90cb206a40fc11581931da2299c5538be914ce2b6456a8b2f165a416c4a58dfb1cfe357469f8adf06562864693804b20ee2b147f2908123b24b5c4e9808b1b62378c66191fd0b4236a470390f51712132c61c4ed19da2359484a8ac51fca0c6c8ec83bf1b6243bc1718199248148b684b8e2b1cfe34e48f891271ab248947338de71c1e2bfc5a08ccd1a4e299c50c8ac3223642c4075904122324ac482d92ab212a43d45ce8d1506622f447ea8e1f1bfa0052820cb471e123c4c8209078a3e347c456f922d1e2a360c73f8bd91a1638048728f151b0634047f28e77151647925ecd01117b24a446d28d27245a2b7c6e389811589342e6ef8f151a162f348c58d271c0243946c191f1129648b456f8ac51fca26046e38dcf08f20c9c8e590111a0247948ec8d3b1b62102c79c4e019e2a360c73f91f1129648b456f8d1309e6380470f8ac50ea23874693906b181e3cd278acbcd15be3c549168ac51302349c6e34f159c56342c56f8dcf064e472c8088f15235a373c23c875323e22b7c5a291ad15be373c19391cb20222f348f88d0b17d6342c86e85211ee92fae8f3852117d62d6c7ba8b0296b72d6c5334b459bfe299c3088e671bce42547218b449e2b3da49558f1517ca38048728cb31636340461992a51ad61c944638fb51cb1380691691f11a2638025a2d1e710aa43d27bacadf1b9e0c9c8e59011179a47c45f590e51a02))) (q (q (ReplayFast.packedGroup 6 0x3cf65e78a671e7a2db472c915702c2366c0b08c1d1cb227546758c311a1e0da41ef85f11f0d30c66188f111bba2d546924d9ba34a349c7a28d0d1d9641448b48c31220e0f7c6cd4ca182f6463c8d28ca10022318c88391692465318e6868ce71746318c72d8745152242a46498d4f1d1243a25b6cbcf14ce352c6c38a99220e48cc5778b6c9a4b31c46924f459bfe18448a18a191e893cf67158a6715862f3c6ff861122862c8472c8f3d1a3a2ad450c84d915d236dc5c14ae9a0a233f45748d689a3b39649658d1c9e7b39645908dff0c22450c61880c12176349c50c905119fa35a46868eca9a3b34746ee4cfd973a33f479e4d879a2e2e8c5e78d4b1b0e2a640f68cf524092c5658a8a6d1746360c5338dff0c223be457f8d3315623eac55a8bf51abe441c9198cd3063a31ac66e90a51ea23cbc5598b0d162624046ad8fa9234a32a44ea82e3212e37148108d0321112fd65338b1515622ad45fa8ba3179e361c8688ce71a1a05ec8d98c63064e1d1454892932152324c7108d4f17e643a2868d0d11df1361e5e78d4b153207b46c3925523a233e474392ac9f573be46ec81610f723eac5d94ab19b06299c6ff86111df234cc5588adf21ca030484b919b14ce37fc3088ef91a66360c5588adf21ca030484b8d031a4e2f3c0068a911d7e324c6a590d119ce499a56fcadf162a193c6878bf5179e318c77c800d0e8a2a4475f8dfd1a963ca436690d0962b39645d18ef91b062c545338dff0c222bfc6998c2122ae30740b08bef1842455c0b08ef906d20f7c62f8d9b21a12fbe6188cd317de2cdc18e8ab518d633746fb90a51a622acc5868fa91952425c6e28d03244e357c9198f511e5e24046ad91a51d5e27541719021054d489e9138e9f1826406a5f7c1611df237745f78b5517673a645d94c219cb2360c5338dff0c223be46998ab12596377461086811a3a30c406090971a4e486a68ec6811842343c7b38d1d0e4e1d147369063184e18a47fc4bb39b36434290dd21b17462f3c77c8ebf2042352c5d98e9521a1486e006919a99eb361c67a92549df337ec77c921b17aa3be290dcd831a2e486c5d19237186a33b45e78a671bfe184429092cf0ea639146e7920508f20c9c5d28fc717da06a418d92931e76353466390611cce379a830cdff0c22450c8308b27193a45dc55a8ec30c724584088911515f23c9a8bbd17721ca41449709161022244948714b279ad2479c5938199156a3b0c8b08df5101a2bf47935061a1b643c442a91e69f8f39646188fc720a200b48308b6c998f38848228cc71bf2316c8289169234a33ac1718d231e8d3fbe5d58fef1b160a3c2ba92171eee322c3918ef2986330c462d8e1497ab2f545fa8ba50352148418d92cf1b9e11e479d8e4507360ebc3a9921b0c7a30d49418aef102e12dc7be8f9108ae37525d2d2cf0ea62e946124ef99bfe18447338e0e97ab345c967875319da2f545d192051f8e30847e1854f25052d5696587b911522d526ecd0451bb1305e6768c1718263be41938dcf1ca63ff2976c5b313024bb4949519f8052069c5f25233a4664144968919f20892f968598be497df2fbc5f692d51f57467c97d4b6da2d246927d1caff15863e8a5b4cb6916da3d6a858cb1d199a2bfc88d90b1218603ac7d584d92081317e1ef8e989a272c2c483852121c2344c62f831b25de373c23c8f3b09e637c2689c9070a42344c7e391050ea60cd4279906b17363cea5a9c8a504122d4a5f9cbf323f5331e5f98cc69f6336dc7d850979d0a425a6fdcdfb2316377a868cbf321a1432e6db90caa18736dc86150b19b6e42c28d2cbf3234943666fd90d89bff37ec6ff4e0f9c1e425a735cbf31cd5370e6e18dde955736dc5558f9a9b8b37146ef51579c422c2c96a52d1a20a41445fa92d0986330c461b915696172f9461b8b0b1ad52d1e88384d9168d3ca67948ebb1a36347495685c720452d1e872919925f53e8e5908b471f452b7e8cc92faa1cb316c97d4dfb9bf62fce2098bf321ca2b7c77490111a02299c8f88b871fc947c65d18a6715be3ba48088bf321ca47c46c192ab178632046b28ad90a0a18645e892950e962a6400a81ed1fda35fc7148d8716062f445f98cb324aa41c48e88cf519ee153c84c92e496072c0c08d903915d63a0c87a4ad995be3ba48088a671b064aac56c91f11786359486d8bf31966479c5da91e110aa43d281ccadf1dd240445f990e50236299c6408e670c2237fc680903920b631d489c8db0a557360c5f990e51a024aac56292db168630cc9528cd90e4a2ada562cadf1589320684b8bf321ca47c46408e0e9dd32b7c5628ee91b2e0c6c59e80e91be64a4a59ecd271e753ba67748b371fc93ba684b8d4d1b2e05845f990e523e22b7c5628fe519ba3ba46c18b3d1c1e399c9498611064e37fc7388dfb1c0e425c8f88b3d1c1e399c3088dff1dd2360c7f28d4d22ca425c7748d8317e643948c491f1167a383c73386111bfe2b7c56292930bca3f9465982e3209e354c0b08c1d16562cc47e4504f9f16413a8b2cdb109da4592703d05b0a62102c7038db1191a45947b492ab08e2330495291230d822c0c0d38f189f17348c7c54b3d9dd2360c5f990e51fca3c445334ee9a12e35346cb816117e632cc8f88ee9212e3f9456f8ac51a9a365c5f98cb321ca47c46a9929308fa0c9c1178e71167a) (ReplayFast.packedGroup 5 0x4bf268bcd1717a6357c60e8ba314ce37fc3088e671bce450c36f913703da37cc7bd8c130e3a11f45e58c00a2874bf46fd8d5f1bfe18448a1924d173a436c6b4927505e647849684b8d99ce34541989029171a43a2814c895031a0dc48148dd71e5143a642d90e8963b4bf458e8dfa999b4bf46668dfa95ff2bfc97ed2fd1bfe18445cf8e671c1d2e7e68b8b9f163d38ae8f092d0a5fb37ec97e8d831c56339c5338dff0c22399c7078bcd0c7a48446888965239e39149768dcf194a2c9466386cd120e4ad4722889520ba29246888b98994b2b846fd8cd71ada22545338d83158632948578aab2196446c8d18cc7208a3cec6ee4dcf9bf6345c6e7832719da2e8c6c18ac3194a4b4471086391d62446c58090c325f63d0c1df8bdf16ce43bc93650af9bf605ec6738dff0c2242ba97ece2b1bfe18447338e0f179a18f49088965239e391444a92ed25fa427684e8dfaa5fb37ec6738dff0c22410c97e8dc2a15f42bc6688cc518b63fa46e150af9bf62bc48cf8f3318b538ae68b8dfb14ce2acc6938e2b1746360c5618dff0c22450c6528e671bce383c8578ced179a18f46488dfb0c7a2f345338dff0c22399c6f38d8315863294667885523ce436c47a8fb125da38848228dfb161623d46678dff0c2241446fd8b0b11ea333c6ff861121c241fc57b82130232370c8d28d05250a3522828d0511ae241fc10984c11b862f94682915f250a35248d24c919ad243c48f38c91095a2c8c6e18c7d1cae39ac9768753075e373c2a28137240a11e49458d1319a2428c62d890709e63d9c77d8f8f0b4a3fba851cdfb1a2e33b45d192051c42428c88d8efb16021bb47e14d139bf612b45338d83158632946898fb1223238848228d7120a1344e5918af09ae337ec6af919f1ae2316c7628d12a5db2f345d18c1d25da16cc0b08dc7182e1d4c1d78dcf1f1e0c9c8f192a71ff138ae7158a671bfe18448a18ef91ad2479c3628ab51566349c7338bab1bf6299c86c8de71c1e3e9487890d722061d4c6e78cb519a22bbc19391a51d62421c7ad4ef994ce37fc308924d1cce379a926cdfb10aa493266bccd71bf737ec77c8bcf16293cee3668d151ece1c9c0c6833517323cea5e7cbcf14ce2fb45b68ca117da3cf418d8bcf1aba193c8838e58994332847a28a6697db3cf45f68a67179e2c848cc8d2715662ad46c38d0d231e3b2c8d28ec322d2318a6c3ca671e7a466455a8a1916422fb45e78dff0c22450c7a28d691b0e33f46af8ec3237a03045a35169a2d22d1c85d51999e7a0c6c5e7864f2332396672c817b0d9a46cc23c8f3a9cb3299c6c38f44a33335745908d5f23321bd45a391bd25a1)) (q (ReplayFast.packedGroup 4 0x3d144048ce71c820cc468a8c931599388697e8dfb23c2299c7108d17216237ec6668b1d1bfe184468b8af11cce379c8218e831b8542c66c18ac32161345e6fd91e11c42345c30c85051abe2d4c88c88a50236082496890e3101213cc6e68b771e7e359c2ff824f128e35ac8118dfd1bae2b9a68bcb1d199a37ec97e8a6723c237fc3088e671bce345c86d8dfb1abe446471550db95e2436c5ce51e1999a4bf46fd8b1d1bfe18447338de723c22bc486d8b9d199a2c746fd92fd23c241e469b8a671bfe18445788e6717962f4c60e8de7105a1b7c89b874b153207b46f28df31f022864878912f223a3fe28f0cdfb14ce357c8f08bd30dbe352c5e98c1d0e962a640f68df31ef6304c160847d1ff230042198d20a3c34784585919f18b64bf45338f331e8947866668dfb163a357c5e98d1723c24b441c191ef097216bc87192fd17562eb46fd8aff19ae333468a8c1d1bfe18447338de706562e7455990cf21b63ebc0b083df0d9a084c8638cbf19864022799cd151a4e3ccc36690289a2f3d1497e4bcb9bf62f2c68b919f18b643845858d5f18be357c53391431a4e2e3468a8ce71746299c79991ed031a40a48d290a91a9a353c672928097972c746668dfb1bfe18447338de720862bc46e18e83a5fa299c86d8a19173a3a0c87851439e8a) (q (ReplayFast.packedGroup 2 0x4bf453391e11c4235b45d18af11556360c6668b1d1bf637fc3088ba315e2399c6f390431d06370a6c1cd8321962b0c7d191a31bb12e8e6fd8e2123c22e8c5339119213a3d141a08dfb25fa467c62d8d5f1ada349c50c846d15662ad42798b7722fe35bc5b491a49e8b37ec710919f18b6478484e8a6725fa) (ReplayFast.packedGroup 0 0x199a37ec5708cd7163a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080052000008000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080052000008000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,135,157,160,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b67,b78,b80,b81,b87,b93,b100,b102]) rfl
