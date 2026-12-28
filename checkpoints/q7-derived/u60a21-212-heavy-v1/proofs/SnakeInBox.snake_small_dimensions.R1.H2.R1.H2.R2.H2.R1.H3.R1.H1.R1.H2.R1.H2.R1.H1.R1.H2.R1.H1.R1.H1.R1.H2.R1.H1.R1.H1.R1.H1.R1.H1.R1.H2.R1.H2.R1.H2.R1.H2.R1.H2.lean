import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56335047)) (leaf 51132727140365)) (.fork (.fork (leaf 49796268086) (leaf 4538775)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 154) (leaf 478275953455)) (leaf 57088803)) (.fork (.fork (leaf 70926889607261) (leaf 52631811)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 51337317)) (leaf 68726792233005)) (.fork (.fork (leaf 51407077454) (leaf 66524279119897)) (leaf 4506063))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140204444672215)) (leaf 123709622509769)) (.fork (leaf 70927023825015) (leaf 4309263))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 59930430972003)) (leaf 80823433846787)) (.fork (.fork (leaf 31339772813353) (leaf 23641312026627)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4538837) (leaf 58384753)) (leaf 955748349207967563039883952259)) (.fork (leaf 96214716899371) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4424137)) (leaf 426730054437)) (.fork (.fork (leaf 4276505) (leaf 66528305913909)) (leaf 4538835))) (.fork (.fork (.fork (leaf 4407775) (leaf 4325753)) (leaf 56892171)) (.fork (leaf 473577759523) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(incC false 28 57 11 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4538829)) (leaf 69827243729007)) (.fork (.fork (leaf 136905372803241) (leaf 133606435217507)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 762606125262424593148619816980)) (leaf 127008023060679)) (.fork (leaf 131403384741935) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53689057392)) (leaf 4407703)) (.fork (.fork (leaf 4210971) (leaf 4374849)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4325695) (leaf 438945358537)) (leaf 50993211)) (.fork (leaf 105015642808479) (leaf 390084141765))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 50467438656)) (leaf 51138609226)) (.fork (.fork (leaf 56548065) (leaf 68726792429613)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 112705378295821)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4522497) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 135805324288227)) (leaf 4227413)) (.fork (.fork (leaf 47421063) (leaf 7129)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 450892194535) (leaf 141304224686305)) (leaf 49930502200)) (.fork (leaf 4555177) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 141304358985967)) (leaf 101716973658265)) (.fork (.fork (leaf 112706183635021) (leaf 577)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 452503003883) (leaf 43891023967)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53332689936415) (leaf 95115071037483)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 136905775440055)) (leaf 4301323)) (.fork (.fork (leaf 53205321) (leaf 99509896421429)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4407727) (leaf 66528037642341)) (leaf 114912858317001)) (.fork (leaf 4227405) (leaf 926053502972490749277473914934))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 58384719)) (leaf 54532587)) (.fork (.fork (leaf 67626206978075) (leaf 48158433)) (leaf 4407803))) (.fork (.fork (.fork (leaf 53598585) (leaf 4588003)) (leaf 4260161)) (.fork (leaf 128106594902153) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4309289)) (leaf 54876693)) (.fork (.fork (leaf 55528894341157) (leaf 1129071441495734758279226654792)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4571523) (leaf 42334217674757)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4227429) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 38521659407)) (leaf 68727329169461)) (.fork (.fork (leaf 96210421899303) (leaf 72018481422339)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 47830836387863)) (leaf 114912455172233)) (.fork (leaf 4325729) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 119310501748873)) (leaf 4506061)) (.fork (.fork (leaf 4489679) (leaf 141304224768237)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 425119245087)) (leaf 53942691)) (.fork (leaf 70927023611969) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4407687)) (leaf 139103053652125)) (.fork (.fork (leaf 136905775554777) (leaf 140204310323383)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 58384681) (leaf 88520954912905)) (leaf 110512261111943)) (.fork (leaf 129207986053219) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 51697809)) (leaf 53332690001951)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 33538661785629)) (leaf 4210983))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 127005338443943)) (leaf 112713566560333)) (.fork (leaf 4325725) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC false 26 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1242968575345848894931856703606)) (leaf 85214231748619)) (.fork (.fork (leaf 134702591025205) (leaf 30239724216359)) (leaf 4391287))) (.fork (.fork (.fork (leaf 4391291) (leaf 70927023743041)) (leaf 4260193)) (.fork (.fork (leaf 134706081079523) (leaf 4276581)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4292961)) (leaf 54303183)) (.fork (.fork (leaf 4571573) (leaf 138005287166179)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4522453)) (leaf 138004616012003)) (.fork (leaf 110511187435657) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4243755)) (leaf 86322065793051)) (.fork (.fork (leaf 397735486167) (leaf 121510330736797)) (leaf 54680061))) (.fork (.fork (.fork (leaf 455724622579) (leaf 119311441764563)) (leaf 45631544647683)) (.fork (leaf 66527500738601) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 46977351692)) (leaf 464718308107)) (.fork (.fork (leaf 70925010313297) (leaf 141303419248833)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4292989)) (leaf 55056939)) (.fork (leaf 4522457) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 123708011454621)) (leaf 635)) (.fork (.fork (leaf 35738356211743) (leaf 408742683381)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 51132727140421)) (leaf 43432789811215)) (.fork (leaf 4407767) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1084492905179650891422031331382)) (leaf 645)) (.fork (.fork (leaf 42686259806) (leaf 132506252353737)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 67626072694811)) (leaf 101717107974313)) (.fork (leaf 100617059360903) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 134702322327605)) (leaf 4522421)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 46173003905)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4563499) (leaf 1163730740281207899548793618518)) (leaf 454248047345)) (.fork (leaf 4456905) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 53332555735117)) (leaf 124808194449539)) (.fork (.fork (leaf 127008828317795) (leaf 136904835899561)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 58384741) (leaf 461630923525)) (leaf 4260105)) (.fork (leaf 50059209) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC false 16 33 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 55810695)) (leaf 141302345244833)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4407755)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1030033819615609698665949691936)) (leaf 4440573)) (.fork (.fork (leaf 53330676293663) (leaf 4473257)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4465183)) (leaf 50796579)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 464584073995)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4325659) (leaf 55630449)) (leaf 66526426882133)) (.fork (leaf 76425118900227) (leaf 4227421))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 95115071168557)) (leaf 138004481663099)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62125695688749)) (leaf 55433817))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4374837)) (leaf 58384685)) (.fork (leaf 88521223381137) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4555259)) (leaf 48934106603603)) (.fork (.fork (leaf 57662313) (leaf 4260113)) (leaf 53002939))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53328528744465)) (leaf 95115071070253)) (.fork (leaf 4497955) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 17044242358287)) (leaf 106114751783085)) (.fork (.fork (leaf 135805190037703) (leaf 97318389293101)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 451026428647)) (leaf 123705863954577)) (.fork (leaf 136905775308983) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 132504104607917)) (leaf 4407731)) (.fork (.fork (leaf 141304358985951) (leaf 118207768879239)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 14844950634499)) (leaf 99513654485013)) (.fork (leaf 655) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 467671458581)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4292909) (leaf 4555261)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4325757) (leaf 443375084243)) (leaf 822024830477183337389646970892)) (.fork (leaf 58384693) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4522393)) (leaf 52822711)) (.fork (.fork (leaf 4276565) (leaf 4243805)) (leaf 4522493))) (.fork (.fork (.fork (leaf 50075595) (leaf 140204578889967)) (leaf 70926889394241)) (.fork (leaf 6425) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 17 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 54319569)) (leaf 4432411)) (.fork (.fork (leaf 4506083) (leaf 649)) (leaf 671))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 131403384971407)) (leaf 70926620958785)) (.fork (.fork (leaf 117111747322053) (leaf 56924943)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 62129722662957)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 4440525)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4489645)) (leaf 4342043)) (.fork (leaf 631) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 133606166782051)) (leaf 69826572574767)) (.fork (.fork (leaf 53565813) (leaf 5021876)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 841863304062557166928214507588)) (leaf 136904835801289)) (.fork (leaf 693292364427837485998026178580) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4456895)) (leaf 47235773)) (.fork (.fork (leaf 132506789404841) (leaf 57432909)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 53926305) (leaf 4440571)) (leaf 1109271653573455062324326301760)) (.fork (leaf 583) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 827006209981051255601953849358)) (leaf 100615985488007)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4358443)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 708149458509379421723259224078)) (leaf 53554823278)) (.fork (leaf 141304358969569) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 455858856691)) (leaf 4456887)) (.fork (.fork (leaf 106115691372719) (leaf 54843921)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4587983) (leaf 4489713)) (leaf 136905372803301)) (.fork (leaf 931005867408065628105368862776) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 116008879808643)) (leaf 55401045)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 106115557138605)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 66526963769429)) (leaf 121510330736837)) (.fork (leaf 136904298930329) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 53385567)) (leaf 4440531)) (.fork (.fork (leaf 464852542219) (leaf 1262776220732490710621275799678)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4424185) (leaf 4292993)) (leaf 4571537)) (.fork (leaf 140204713140347) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54628696190)) (leaf 665)) (.fork (.fork (leaf 57056031) (leaf 52271319)) (leaf 4440493))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 441898509007)) (leaf 58006419)) (.fork (.fork (leaf 139103322218653) (leaf 841863304062557166928214392852)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 475188568873)) (leaf 4276567)) (.fork (.fork (leaf 4358513) (leaf 4506057)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 127008828350631)) (leaf 58383297)) (.fork (leaf 4227417) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4243797)) (leaf 141303956300021)) (.fork (.fork (leaf 4325683) (leaf 1064700371882249584611597336622)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4506097) (leaf 4276489)) (leaf 114912724066449)) (.fork (leaf 48731943) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 137997233135739)) (leaf 132505178546321)) (.fork (.fork (leaf 136905641205941) (leaf 87421711769627)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4440523) (leaf 767577834835439091427274276902)) (leaf 841863303177095435342177665044)) (.fork (leaf 55073325) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC false 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1168690358751333830316596068440)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 69827243728991) (leaf 4342101)) (leaf 4358451))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 48722395174)) (leaf 1138976170883411369896697167948)) (.fork (leaf 443643552467) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4555249)) (leaf 123705863938193)) (.fork (.fork (leaf 58203051) (leaf 70927023824991)) (leaf 4309291))) (.fork (.fork (.fork (leaf 50976825) (leaf 4211019)) (leaf 134705544077493)) (.fork (leaf 132506789388457) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 911196409186092210184164016176)) (leaf 4309361)) (.fork (.fork (leaf 130303739125805) (leaf 4268551)) (leaf 51533949))) (.fork (.fork (.fork (leaf 4374829) (leaf 45099130993)) (leaf 67627683438675)) (.fork (leaf 137997098901619) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4391277)) (leaf 139103322218701)) (.fork (.fork (leaf 58384725) (leaf 473711993635)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 105015105904783)) (leaf 112707257376845)) (.fork (leaf 4276533) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 476665144109)) (leaf 4358505)) (.fork (.fork (leaf 40132468775) (leaf 123708011454617)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 50198970428) (leaf 55974555)) (leaf 69823350956063)) (.fork (.fork (leaf 14844279480323) (leaf 4407779)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 96216999387271)) (leaf 99517413531813)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 57629541)) (leaf 4391255))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 50616333)) (leaf 140200686117039)) (.fork (leaf 121509793800269) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4211027)) (leaf 4309265)) (.fork (.fork (leaf 57465681) (leaf 35736342732825)) (leaf 4301323))) (.fork (.fork (.fork (leaf 42817151055) (leaf 124807791796355)) (leaf 133605897429091)) (.fork (leaf 4473319) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 127008962797667)) (leaf 4391267)) (.fork (.fork (leaf 4276537) (leaf 119311441666201)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 4555237)) (leaf 4391251)) (.fork (leaf 88521223397517) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 22541666230281)) (leaf 123710025162959)) (.fork (.fork (leaf 4424109) (leaf 1049843277800703140339202981928)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 4227425) (leaf 88521223397525)) (leaf 639)) (.fork (leaf 68727060930605) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 66524816023605)) (leaf 53778831)) (.fork (.fork (leaf 113811198697607) (leaf 836910939368709853920291733522)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 119311307448473)) (leaf 653)) (.fork (leaf 11545476112387) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4972590)) (leaf 615)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 443777786579)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4260137) (leaf 16408554645524209763)) (leaf 629)) (.fork (leaf 29138736029701) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 141303956250849)) (leaf 98416693764227)) (.fork (.fork (leaf 137997233119323) (leaf 871577492225609516479219892256)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4571561) (leaf 445120127705)) (leaf 123709890928845)) (.fork (leaf 4473315) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1183547452611514839356069363806)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 70926889525313) (leaf 56875785)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 467537224469) (leaf 861672761804897222335639683100)) (leaf 69827243532351)) (.fork (leaf 112707257344069) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 945862961526514563876414799934)) (leaf 54494462076)) (.fork (.fork (leaf 141304224751841) (leaf 4309347)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 56367819) (leaf 66524279136309)) (leaf 96214716899343)) (.fork (leaf 138004481728715) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70926889607277)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 130307497500845) (leaf 950815326183454880137059500096)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 35736342749209)) (leaf 65427317907539)) (.fork (leaf 22541129293829) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4391293)) (leaf 58384717)) (.fork (.fork (leaf 4530727) (leaf 931005867666333557036501762104)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 67627817787491)) (leaf 4325755)) (.fork (leaf 58384761) (leaf 65427317923927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 140203907735759)) (leaf 4243763)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 411695833851)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4473337)) (leaf 99509896388659)) (.fork (leaf 4235779) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 123709622395033)) (leaf 569)) (.fork (.fork (leaf 4391295) (leaf 110512261243017)) (leaf 172))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4227369)) (leaf 52231030431771)) (.fork (leaf 53959077) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 26941189365801)) (leaf 35737416605737)) (.fork (.fork (leaf 4243837) (leaf 4555239)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4588005) (leaf 1143928535577249675704961974350)) (leaf 4456879)) (.fork (leaf 4588027) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4456951)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 95115071037453) (leaf 138003542139035)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4571585) (leaf 70927023808609)) (leaf 132506789159081)) (.fork (leaf 70926084153425) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(incC false 18 36 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 5014111)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 55531042021381) (leaf 4571575)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 7147429601283)) (leaf 105015105675311)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 112705378295877)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 411830067963) (leaf 85218258280459)) (leaf 139100905971885)) (.fork (.fork (leaf 4473317) (leaf 53762445)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 42145980485) (leaf 57990033)) (leaf 4358529)) (.fork (leaf 52212482138) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 47782756376)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 140202833862871) (leaf 4440501)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 26)) (leaf 425253479199)) (.fork (leaf 4211071) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 56695539)) (leaf 4587977)) (.fork (.fork (leaf 4391239) (leaf 1228113899115955198962762645616)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 406997639919)) (leaf 30238650343447)) (.fork (leaf 99517816021045) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 18 36 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC false 15 30 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 66528440148023)) (leaf 52883652708)) (.fork (.fork (leaf 136901614280873) (leaf 55040553)) (leaf 5218380))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 52451565)) (leaf 62129454227497)) (.fork (leaf 66526426865689) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1005271996146404661023355322390)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 461496689413) (leaf 125909316690019)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 54352341) (leaf 1138976170440675999679115264076)) (leaf 85214231765019)) (.fork (leaf 132505178595533) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 128108474425541)) (leaf 4424165)) (.fork (.fork (leaf 4374801) (leaf 16516641038191779955)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 57072417)) (leaf 4358525)) (.fork (leaf 99509359501333) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 42280214599)) (leaf 140204578857083)) (.fork (.fork (leaf 140203907735727) (leaf 53332287348761)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4374827) (leaf 62126769446957)) (leaf 4555235)) (.fork (leaf 841863304062539150880236142612) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1124119076801887445271303995462)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4407791) (leaf 4563499)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 601) (leaf 95118293082253)) (leaf 136905775440087)) (.fork (.fork (leaf 65424633258023) (leaf 140204577906811)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4571553)) (leaf 105015105904807)) (.fork (.fork (leaf 53330676293661) (leaf 4465183)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 53286355050)) (leaf 931005867666333555936184696888)) (.fork (leaf 1228113899115946189564484649072) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 226)) (leaf 114912858284177)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 112707257475149)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 85222151577731)) (leaf 4276521)) (.fork (leaf 439213826761) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 132506252353741)) (leaf 4210987)) (.fork (.fork (leaf 4587981) (leaf 132507057823917)) (leaf 5021748))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 625)) (leaf 250)) (.fork (leaf 48856629288) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 99513654517813)) (leaf 4342093)) (.fork (.fork (leaf 4440533) (leaf 97318390292525)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 881482221023039860632889884708)) (leaf 439079592649)) (.fork (leaf 45636067449) (leaf 65426781003799)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 1138976170883411369896697168012)) (leaf 138005018599603)) (.fork (.fork (leaf 100617059377319) (leaf 1158785629363652716749034913876)) (leaf 55024167))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 16516702610843853027)) (leaf 926053502972486242928262037558)) (.fork (leaf 70926621089897) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53328528793617)) (leaf 114912724033613)) (.fork (.fork (leaf 58384665) (leaf 58039191)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4489723) (leaf 56154801)) (leaf 53330676293649)) (.fork (leaf 123709085556881) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 4374811)) (leaf 40669405231)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 53975463)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 58219437)) (leaf 911196409186092209084383756336)) (.fork (leaf 593) (leaf 851768033450251791294456725528))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 125906229502117)) (leaf 4506055)) (.fork (.fork (leaf 4342109) (leaf 139104664461493)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 132506789388489)) (leaf 45501833335)) (.fork (.fork (leaf 99516339658901) (leaf 55531042086981)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 679)) (leaf 4407759)) (.fork (.fork (leaf 623) (leaf 123705863938201)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 69827243663455)) (leaf 461765157637)) (.fork (leaf 437334549187) (leaf 4538847))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 132506252353681)) (leaf 56531679)) (.fork (.fork (leaf 4424177) (leaf 4505991)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4358523)) (leaf 4407743)) (.fork (leaf 53823291506) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4292929)) (leaf 46732801122309)) (.fork (.fork (leaf 647) (leaf 99517815234611)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 114912724066501)) (leaf 95111044505643)) (.fork (leaf 4210975) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 472235418401)) (leaf 35737953558581)) (.fork (.fork (leaf 49108821) (leaf 1247920940039705221737177874552)) (leaf 4456945))) (.fork (.fork (.fork (leaf 460020114175) (leaf 140203773255855)) (leaf 1084509830362490931464203714614)) (.fork (leaf 51353703) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 42951385169)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 70927023349823) (leaf 137997098901595)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4374835)) (leaf 53332287299617)) (.fork (leaf 58399683) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69825498701903)) (leaf 69825364418591)) (.fork (.fork (leaf 54663675) (leaf 69823216607263)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 54696447) (leaf 70926621089889)) (leaf 135802505322675)) (.fork (leaf 464449839883) (leaf 405521064685)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 70926620958809)) (leaf 50333204542)) (.fork (.fork (leaf 4292907) (leaf 106115288703129)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 122) (leaf 673482905652448238364382052364)) (leaf 599)) (.fork (leaf 55530505150469) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 43354087511)) (leaf 473846227747)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 112706183602251)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 57809787)) (leaf 4587989)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 58384767)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 96210421899279)) (leaf 127008023044231)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 29139004465157)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4456857) (leaf 1084509830141125496230477217846)) (leaf 140204578889919)) (.fork (leaf 18143888236565) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4473299)) (leaf 4227373)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4473303)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 109411541508227)) (leaf 130304007577645)) (.fork (leaf 57613155) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1158785629216065251710269030484)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 575) (leaf 54499815)) (leaf 4227441))) (.fork (.fork (.fork (leaf 48453926946) (leaf 130306155323469)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4424105) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1134023806189564056888371396682)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 55614063) (leaf 68727732084829)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4522401) (leaf 51133264076869)) (leaf 53332555767885)) (.fork (leaf 58022805) (leaf 50452473)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 68725987057749)) (leaf 68725718556749)) (.fork (.fork (leaf 96214716899367) (leaf 633)) (leaf 58384727))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 46574649350)) (leaf 4596271)) (.fork (leaf 112711552868493) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 141304358969585)) (leaf 141304358772929)) (.fork (.fork (leaf 134704738771141) (leaf 118211393151111)) (leaf 56351433))) (.fork (.fork (.fork (leaf 51809779796) (leaf 727958917284696616160911966214)) (leaf 469282267927)) (.fork (leaf 130303739076653) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 123709085573325)) (leaf 35736342749201)) (.fork (.fork (leaf 140204578660475) (leaf 585)) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 96211495673871)) (leaf 85218258313243)) (.fork (leaf 4342047) (leaf 51517563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC false 19 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 403910255337)) (leaf 70926889525345)) (.fork (.fork (leaf 4538769) (leaf 85221748859011)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 4407763) (leaf 48934106603545)) (leaf 56171187)) (.fork (.fork (leaf 50601672770) (leaf 4489665)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 460154348287)) (leaf 96217938911367)) (.fork (.fork (leaf 42334217707533) (leaf 69827109511223)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1257824460501553204927940493436)) (leaf 66527500640329)) (.fork (leaf 4276535) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 54893079)) (leaf 132507057627309)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 34638307581975)) (leaf 4522465))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 139105067032699)) (leaf 906244044492244896076461097006)) (.fork (leaf 127007083520135) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4211043)) (leaf 132507192058031)) (.fork (.fork (leaf 4522423) (leaf 4276569)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 400822870753) (leaf 4358445)) (leaf 48588161060)) (.fork (leaf 101716972740661) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 139104933028021)) (leaf 455456154355)) (.fork (.fork (leaf 44964896879) (leaf 137996964618331)) (leaf 53582199))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4506059)) (leaf 4407783)) (.fork (leaf 35737416622125) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 43433863553039)) (leaf 70925010313305)) (.fork (.fork (leaf 124802288099427) (leaf 737863646672391243276268879882)) (leaf 4538755))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 97318390276241)) (leaf 55958169)) (.fork (leaf 405386830573) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 452637237995)) (leaf 24740152582149)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4366867)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4227393) (leaf 4522495)) (leaf 51944013910)) (.fork (leaf 4432411) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 67627683438643)) (leaf 70926889607285)) (.fork (.fork (leaf 64328477483107) (leaf 70926889590881)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4292891)) (leaf 452368769771)) (.fork (leaf 4243835) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 132506789404873)) (leaf 35738356211759)) (.fork (.fork (leaf 66526426882073) (leaf 34636696870927)) (leaf 4473301))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1238016210762704572061983604852)) (leaf 4555181)) (.fork (.fork (leaf 53008689) (leaf 4555257)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4571565)) (leaf 141304358985975)) (.fork (.fork (leaf 469013799703) (leaf 140203907735783)) (leaf 55827081))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 118209782145159)) (leaf 105015105904687)) (.fork (leaf 141303956250817) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140204578791547)) (leaf 72019286728707)) (.fork (.fork (leaf 107211712913411) (leaf 141304358904033)) (leaf 4506085))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 40266702889)) (leaf 407131874031)) (.fork (leaf 4588017) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 58384687)) (leaf 137997233119347)) (.fork (.fork (leaf 106113677861009) (leaf 56515293)) (leaf 4473223))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 92919001325703)) (leaf 139105067163771)) (.fork (leaf 935920755438411884356153589818) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC false 15 30 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4505987)) (leaf 57449295)) (.fork (.fork (leaf 53017886822) (leaf 138005018534011)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 133605898084451)) (leaf 4530727)) (.fork (leaf 1143928535577249675705230868558) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 13745036271621)) (leaf 57645927)) (.fork (.fork (leaf 4334095) (leaf 135805726941411)) (leaf 4276563))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 87421577420827)) (leaf 653673446877058986333161201670)) (.fork (leaf 136901614297269) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 112706183602245)) (leaf 122606352326811)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4211031)) (leaf 4243739))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 35738356146207)) (leaf 396124676821)) (.fork (leaf 4309329) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 138004750229731)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 44) (leaf 103916265447477)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4292987) (leaf 53332287348821)) (leaf 96218475782191)) (.fork (leaf 138003407855771) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 96218744414351)) (leaf 136905372803273)) (.fork (.fork (leaf 138003407790235) (leaf 861672762837914890463374573596)) (leaf 4456865))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 101717107974297)) (leaf 443509318355)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4456849)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1143923699357457876775989264462)) (leaf 58186665)) (.fork (.fork (leaf 92918464454791) (leaf 22541666164741)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 57285435) (leaf 127007486189767)) (leaf 445254361817)) (.fork (leaf 68727597867061) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1247918824308831417896466317432)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 132503030849709) (leaf 4260209)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 50064736314)) (leaf 46843117578)) (.fork (leaf 641) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 54712833)) (leaf 129208120270947)) (.fork (.fork (leaf 53795217) (leaf 51129505521691)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 454113813233)) (leaf 4456953)) (.fork (leaf 56908557) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4440499)) (leaf 437603017411)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 58384737)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 673) (leaf 466060649233)) (leaf 35737953542169)) (.fork (leaf 56187573) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 140202699579599)) (leaf 29140078370853)) (.fork (.fork (leaf 444985893593) (leaf 58384705)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 107212249784323)) (leaf 111610833232003)) (.fork (leaf 96218744217647) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 123709890863261)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4276601) (leaf 53331750412305)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 136904835670185)) (leaf 4210999)) (.fork (leaf 4325697) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 136904298930391)) (leaf 134702322458677)) (.fork (.fork (leaf 408608449269) (leaf 657)) (leaf 681))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53331750395921)) (leaf 91819355463811)) (.fork (leaf 101716973494325) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 29140078338053)) (leaf 4424149)) (.fork (.fork (leaf 51173457) (leaf 64328745918563)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 39058595863)) (leaf 50632719)) (.fork (leaf 57105189) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 118210990497927)) (leaf 136905372803303)) (.fork (.fork (leaf 62125695672361) (leaf 47380054034)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140202833862863)) (leaf 70927023743073)) (.fork (leaf 4538777) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 124808731320451)) (leaf 4210967)) (.fork (.fork (leaf 120407060602907) (leaf 86322064891931)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 911196409186092210183895384112)) (leaf 4522491)) (.fork (leaf 132503030833297) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 50436087)) (leaf 98)) (.fork (.fork (leaf 34636696870935) (leaf 127005338427527)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 469148033815)) (leaf 4596271)) (.fork (leaf 130) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC false 20 10 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC false 19 9 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 141300197744801)) (leaf 123709622493385)) (.fork (.fork (leaf 42682916941) (leaf 117110136348821)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1049828770395719859609753681960)) (leaf 136904298930377)) (.fork (leaf 4489725) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4407683)) (leaf 4497955)) (.fork (.fork (leaf 50812965) (leaf 437468783299)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 43756789853) (leaf 123709085556937)) (leaf 131407143362735)) (.fork (leaf 4211023) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 70926084087873)) (leaf 4538839)) (.fork (.fork (leaf 4276503) (leaf 643)) (leaf 54335955))) (.fork (.fork (.fork (leaf 55450203) (leaf 62127843434573)) (leaf 141304224555201)) (.fork (leaf 1158785629363652716749034520660) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 127004935774343)) (leaf 47978187)) (.fork (.fork (leaf 4522451) (leaf 109410601984131)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4391269) (leaf 136904835915945)) (leaf 56138415)) (.fork (leaf 47797941) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC false 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31fc63c862f096e348c66f8ae119c6321463f82b5035634543b8838319d613241a583cf0c22140416c81591a41348e19d804708360b641a58159174a34062118d01046d34862bd82369a33258c63f8d189a3f0b2c40d8c6518d225a268ec297046d346e4b18d1993be08da68accdf15c22f445e682b503561dc46744d17969a345c5a58c29185a34543584d1798562a7a68acd110f1e0a445418627157d344e334862f096e2e94023841b05b20d2c0ac8c7d0af608da688cb1d163e26ec2a7809109f1343e66f8ae1056a06ac3b88cee9a1b342468685b11506189c48a8cf1157e0a440488c2d0a9d343668489151692342e61486b09a131c2c1228d0796422c7c68383170fd623941c58291153e0244600854e9a0f13e458e89bb17f62ff42a78a9f0db20e2c3f54d0596de2a9a681c33b083612da680c57b10f133fe4b1866913be21e467d4cfd831e140436f857b19f7108c639823699f30a4c03a4cf7948a33ca67ac6d319e7200c2424cf199e22d1c6158a9e99e330a43584cef996e32f4676c49d17922052675cbcb179e33a624e8cb51029339e6738c811325339e1a58bcb132632e424e4ce5846e31ec4c94ce394e633864f98cdf95c20eaa66ec0e919b7285449183f9160133662cd85d299af06b42e94cd593f2174a669c2b90ba5334640885d2999f125c2e94ccd8096174a665cab10ba5332639a85d2998f09dc2e94cc58ba611640f54cc38ba628dc0f54cc18ba60bec0f54cbf8ba6215c0f54cbd8ba6138c0f54cbb8ba6251c0f54cb98ba6175c0f54cb78ba607c40f54cb58ba60f940f54cb38ba612cc4294cb18ba6036c4294caf8ba62a244294cad8ba61c444294cab8c761af2654c25d0d79329e22386bc994b01b435e4ca395a61af2650c8530eb2174a64fc853073a174a64ec85311ee174a64dc8530b12174a64cc99510a5325e11c8852992b01444294c93956e214a648c73d10a5323e4708852991b1b244294c8b8612214a644c86310a5321e3d58852990b214c49b84de9907214c0ee84de9903214c51084de98ff214c17484de98fb214c42284de98f7214c26784de98f3214c55184de98ef214c39584de98eb214c1b884de98e7214c46684de98e3174c107810098df174c1fb810098db174c00f810098d7174c57e810098d3214c42f83de98cf214c27483de98cb214c08583de98c7214c4a683de98c3299435e4c5f86be1af262ec8b90d79316e0ad86bc98b3269c35e4c578c621af262ac24f0d79314e3e186bc98a310e435e4c4f80c21af2626c41d0d79312e35e804905ed312635e837b05ed311e35e855b05ed311635e827505ed310e35e87db05ed310635e8a3305ed30fe23b8100987b1b740804c3b804a040261cc7a3020130de1e68100986b24b40804c33820226dc4a14c31820218f44a14c2f8202097c4a14c2d820211244a14c2b820201bc4a14c2982022b544a14c27820221941ef4c25820213b41ef4c238202043c1ef4c218202254c1ef4c1f8f1a1af260ec3bb0d79306e48986bc98330f7c2d78100982f0f7c0e18100982b0f7c503810098270f7c34d81009823045c1ef4c0f92b60f7a606c5ef07bd302e01083de98132bfc1ef4c078f3e0f7a602c3df135e0002601c3df04ae0002600c3df088200025ffc3df00ce00025fec3df0ea600025fdc3df073200025fcc51d03d52fde0a181ea97eb262c0f54bf38c3207aa5f8c23503d52fbe21081ea97db01340f54beb956a07aa5f4c73903d52f9e1c081ea97cb02040f54be3947607aa5f0c6c303d52f7e18081ea97bb21740f54bdb89ce07aa5ecc1eb1626174a5ebc1eb0f62174a5eac3d703d52f4e0f58a270ba52f460f582ed0ba52f3e0f584d70ba52f360f58aab0ba52f2e0f583750ba52f260f588d50ba52f1e0f588e709bd2f160f5857509bd2f0e0f5818d09bd2f060f589dd09bd2efe24082f6977b029417b4bbb94c20bda5dcc6e905ed2ede19682f6976b221417b4bb3943e137a5d8c6af09bd2ebe17384de975b210426f4bab89be15344294ba989be190c4294ba784ce137a5d2c4df054e214a5d1c1eb02ba250a5d0c1eb1352250a5cfc1eb0c66250a5cec1eb04a2250a5cdcaf105ed2e660cb82f6972f278c17b4b958ce20bda5c9c29f05ed2e463fb82f6971f11f417b4b8d94b20bda5c5c6e505ed2e2619382f6970f21f417b4b8585ee01fc35e4b8385ee28e435e4b818d7e0bda5bfc2f705fa1af25bec2f710b21af25bdc2f7020a1af25bcc2f70bb21af25bbc2f703e61af25bac2f700121af25b9c2f716221af25b8c2f70b961af25b7c2f701f21af25b6c4af05ed2dae2de894296d3074c4a14b67942e250a5b2c6a912852d8e16f894296c320e44a14b5f81d6250a5aecacf12852d6e3ab894296b30e6c4a14b5792861ff40804b559286028c0804b539286297c0804b518dce250a5a7c943110604025a6c943024a04025a5c9430bf604025a4c943081204025a3c943005e04025a2c9430b4604025a1c9430a9200025a0c94302ca000259fc9431372000259ec9430c82000259dc18105ed2ce64e882f6966f196c17b4b35850e0bda599c46705ed2cc60008a4112852cbe00086cf12852cb6000830d12852cae014800096531dcc0004b27875a0002592c90300012c8e000861307bd2c86000845707bd2c7e000807d07bd2c760008a3107bd) (ReplayFast.packedGroup 6 0x331424e88151d62264a6f9c8c3143a2e9467d8bcf1be6170454c838319763304662849d102a264c48087c1101a2a344c1891a99f708543f78297023a33ea6f9cceb0a2a1e5425b8595174a33fc6f9862f19c933ae2ca848f0d1224046754ec18a2a33a62478689120233a275fcac5052e08da75ecdcb0f9d3aee1ec8a5a9d5f37cc1a58cb71cce18bc757849c9d7320ac4504eb78236228275ac3350f1d39de6618e77069538f62c585069c8f34247238d071c7a210a759c2dd15293ac66f6862f1d5f1a2425b85150f293ab63e087ee9d5712dc3174e399c72288a754cda1130d38f67168e3d07a538b66bb8e2c9d4f10141944ea582d601e44f64cf59b7e33d2751cdd502793a8654c8ad699ef2fc45fc8cf588de1fa467a815f19ed3a7e6ea822e9d3b2c1474dc31f1a1f063c673cce705b2338e0238ce31a1e0cea742c0cd121a3a144b94e999bbe1a4a74bc67b0292141c74ac77f10313a4e25683bd066a39f673e867e9d231dfc2258e8f8cf6141a746c05d1d17396438f4e899a3624bc0274ce1883633840634e87942622d2742c9e902f60c146c34e838b761d6a6c3cab31b0e1cda740c847119d39fe54185b10a1e27b473ec079129e05ac43385c909a139ee268816b00f139e620281909cef32ec662849d1a07264c66f8d030c5d38ee71d82ae984f309c6348c6f196207d273acdd70fe539ce08e8a1c9ce3201407b864915b539be43c85c099cf09340ac8ce7096d39b664e84029cd7378c27e4e698d663996552826b0eca12246844ce59cce339c25b824d19ca0d2c2bd88791cc9399e64089929ccb2e942118c751325398e6f5850f100a2b6c32480f7144604443f2823b0c3a196443385c909a205ac03c867f066a1e3c541862716422a7c55f82911c4a0c1a730c9731219397e5dc86229cbb16ec0f64e5b91320da272cc3d91349395e29b81549c4f30747134e559aee079a729c2a51ca3253c10088671271393e58e89bb09f23434287880515b6192407b8a230222253a726cbd708b9392e4af8b790635301e2e88c0705e539266ff8a9e9c8f2a0c2d8850f1c8b20144a78adb0222192451180f69c872c7c58e894f0222288c07b864915b620142878d0d19e213e433189bb1c831b6471fcbfb0a9d38f61578e3b95b6192407b8a231c7304444a74e37911a0a3c3438c1d1af20ed43978e2303cd38267048b189c6b374c18289ad1ae605da711c3e11c46077a719ce1f134938c6068840507b538be6f189e10d5a2b0a716cd99127d38ae6af831910fe113a714c687127d389e39781de9c4b2ffc6018d109c47284c1034e219b9e04dc56186ad0501387e1ec8b189c3b22645424e1b8f5a3866202848a9c2f188c6794e158b761792709c72f116538464368cf29c1f0da4706c8990465382e38f8e0987b2005a703cb191c0b0f645834e03980a2c8454f4e019506189a6ffcabf052134260ed8979038a34226fecc7918fe37ee211823713be0472673c993190232e465f8ce71bda20545e48bcf1bf1339e3ca8515056a1a2419d841b19cd37e624e834b19be37de19d841a9beb37b440a4d0198f231fc6804df3856a0cec20d84b7086e18bc546899315ea32e46f8c5150d1212726f7c23b019a24344b9880115ae2a642e086691a3214041e784c9089619ec283877f103205241834ded95c21dc266fccdf0355338667080bc9bd724546844d079342341a679c2a919e537a60588a689bcf1bbc1994de59116142a6f1c12f12e9378630282269bbf105401e4ddd95de1e1a6edc3b9122137662d681be9baf281434c4dd58596206a6e9c4a901a9374653f87069b9f0d3c4554dcd8a5a05326e5c42900ad372655d87409b8f0e144714dc58ada060a6e1c9d30cb9370614587e69b7f11b40454dbd8226255a6ddc5eb041936e61f9801a9b6f2bec3cd4db5878a247a6d9ca110d4536c616d88309b5f12f40714dad8b6a33da6d5c1c919ed36a65058cf69b4f1a7467b4da585aa33da6d1c82719ed368667b84830d79367e67b80ad0d7931866308cf69b3b180467b4d9b844633da6ccc41119ed365e01c8cf69b2b2bac67b4d938f0633da6c8c3b719ed363e4878cf69b1b16a467b4d8b837633da6c4c30f19ed361e67b886919e9361667b84ef19e9360e67b820919e9360667b83ef19e935fe67b8af719e935f667b879719e935ee67b83c319e935e667b880b0d7935de67b848d0d7935d651f8cf69ae71b2c67b4d71861633da6b7c7630a820f7a6b6c7bd19e935ae2188cf49ad3016467a4d67958233d26b2c74919e9358e1c78cf49ac333d401f82f697372e6c67a4d5f99ea1e2417b4d5d950233d26adc70919e935664568cf49aaf14bc67a4d55829e33d26a9c99d19e935463128cf49a9f090467a4d4d885633d26a5ccf70f3a33d26a4ccf7078e33d26a3c92119e9351667a85b919ed350e67a81cf19ed350667a86a519ed34fe67a883319ed34f667a80e519ed34ee67a8a9119ed34e667a836319ed34de67a853d19ed34d667a8acb19ed34ce67a82d105ed34c667a881f05ed2db65b68cf49a5f132c67a4d2d953633d2695c72319e934a61b68cf49a4f29fc38380fc9a4b1c142d385ff054626b40bd4d21914a0c1a671cce319be2b84023861106760d2c15a81ab0ee233aa678cd090b6224545418627157e33c2691cc8313261c842e08d19190a)) (q (ReplayFast.packedGroup 6 0x314c5c18e7f1e660334486897310022b5c6f98bd91cce33041c18def18a6076c6288cff10c2273c721835d0e4d39fe1e989ed1cfe38ec2878d07139e33c443087271f0e2ccc798807502ce15441b7833d14ea0adc26987df089a11d45c08d0511360d044f588751b5e22dc38a8dcf1bbe264442180c706ca0d1c3068f57028e230420285269e63355c545884299ff315479980cd121a25cc4008ad71be633bc5ec8e6719820e0c54c85c11da620ac4508cfb0a463b5428a8ce9163e35a46b08bb51a662ea46288b831aaa33fa7bcc1db163e35a46b08bb51a662ea46288c4f17063ddc7bc8d0d10c2143c10e89ed07a635542918cff964a2ca449983d10f522c2419e8a750922134c2a882791702341409f82689be72f4c6f94cfb9e660334486897310022b5c6608bd91cce33ec1c18a9919fe1702720ca750fbe2e02678cd0d19e23ddc3318e4096b726f42a9833d09220a84465826900ea2d7c5ad8b509cbf19342a94cfb9e660334486897310022b5c4618a1d197e264c65e834b1efa145457a8a8d0f8233ea682c86d1a0a33cc72f8b809e67076c6278c531bfe0f4c7998bff060e18743f28e4306ba1c9a799cf331e6208ec32c8e9302a237fc1e98d111ef60d743934f899b7e197a7c3c4fb1bd53e164618ad69f0720044b94f8196da09b2670cce10695398606688011cc1345e68b894f066a19fc03c816b09a21724433865902920c1a7bfcdcd18ca319c19b4f7d979a2f446744e13994e384a77fcbcb06962f5c5e48815198e37b432882b506ce0cec116841b189a20ac77f4f7b83122c842178a9e9a3319a428083cf01e209840ce832f006e1a5c4cc88a510320c1c3bf8d190a0e170433d872108953de66f789cf1c9e076a7bbc4f9163a26ea7bacba51ee73abc7b8cd031be933ae6758cee9edf1fb42264f6d8c3a0a1268ac515173a2e845e68bd11a2a33a437a82f5018e359c0f74e7b9cf619fa604cdc915a2302431c4d0b95061e3c6854deb9bd6342a770cd790d8a021a680cd011dc234627b5cbb7080e046a6fbcbd31a2a37dc1a54f69847619627b3cbff1c9e076a676ccc11976337e15a8cdf1bda33b27b2ce69129d33e65cd8dc3171235642828cf89ec7136c6c18a2a9ebb370c6af8f5c9ec3378c65382e3013e2b0a7afcde3194e0b8c52b8ac29ebb25746ab86449eb7273c4304f599e6a05ea7abc069068e08da7aac2b50de93d4e0dc88ff14593d462808ef918f608da7a7cc6318ca09627a6c367161a321a7a5cdb511453d260d18a6c9e8f370c63084190b893a461ec893c9a430e0c74e8261033a0cbc01b86971332348440c8d231d21340e65a8cbd197e1274681834a9e8b11347a1c7ed06dd396672c893c9a033214680834a9e83395c0064f3f8a1e37ac3584f3d935a35cc1ed87b500060f841b38a9305ba284c083823311f203b46c380a904b237440d88c269a2700cc3628ad099cf2e946734ee39a263b8a79dce6717923aba79cc64d05f13c0e0dc8f029cef33144c98cc30c5e39dc25b4df3979637ca752c4d11d4a0f4a79bc40501a139de6608e7717922f2c40a834b1bda3ac620d82b5067539de7588e769dab258c4ef87ef046e31ec63e899306963b543e04f359ad62c5268ecd1d04293cb62ca8f2c9e632fec6018f309e672ff46028f319dde393a72dce5b15093cbe28a848f1e5b1a244808cec9bfb320c4c98c8518fe08543ca84b70c5e37f2795cdcb04b537f66fe834b15ea08dc5468f298f820a5a793c80102553c9619e800b17a93c8e4b185c09c23188c7084f2198c631943e54eff994e228277ac07b1de9399e67784b7086e18bc5468e6713263bfc1a54f1f9ba60f8a78ecba519ce0f3c39084c90b820e0c7588cfe9e37374c58a4ed392c6346c3f78c7b1da53c6657a80de9e2f2e9c5ea87250c9a07da78ac5bb03f93c4e2b488609deb313c6bb86ad0bfa3bd402e4f119a32170274bce97060d3c3e6f288089e1b19ec44382809d573aac4c94e8d8b7e31547464f0b929e219c2e44f09818e127466f86f49d1b263c40b8e8d00d13c1e70c870c9e0b0334486897313d23a140bd8617060a12fc06c8cfc9e070d1c0344f018c2e0f6406c4eff95ea32fc77ec515102a3bee480848e99df165415a833b0f2a106c28a834b091e1a244808cee9dc714046878669084631d463b8ee29daf3abc3348501079e1c8426485c10706258c76b87ee99fb14d462581529d97374c7654e698bce39a2732c1e11cc93a6e74d802699c7338c34f4d09855e3422673cce719f93a7674e82e49a1f343c36f4ef999ce15ea77bc34b1142106c4154ef59c660bca674c59519d13b3676689829bfb2e946fe4d0199ce2e946804ef3951a2bd41a54dff8476196471d8e7f0fca189c30e83071c4a37fc7014ed99db22b42778c0030a6e1eca777c3071ddb18743f24eeb995a32c41bf4ee99b4232ac6d589871c6a0cfc773c3d90c2d3b9629b800297d737743c28beb04493b8e1a589931dc3106c7554edf952608cc7424edd9d8a3a1276dc44502353b662618e5d14593b5e65d8cc3198a12741a589930d121f0428a8ed595ea2a3274bc44b1d2d3b4e3e089929da32a4c1198e349d9f162c4434ecd902a24044064ecb97822f140024ec981da3b1e0b483e09d8b37446134e3b9c763422761c4f30cfa08fa672c3d90e3d3ac65e78cbb1982) (ReplayFast.packedGroup 6 0xc1a675c79519d61452601cc031dda3cb2601cc03060d2fee0ed8bfb1a1b3ddc2878d0c9e5b076c5fd8e4e9e3b2f2c5e98f1c9bfb379c1784ee39c4a0a446028abf16422a7a7bccf7910523de47b387e500aa1c142d385ff01561d746178ee307060dac50e8dfd0a2a3cb43db8941155e1f64641899319be0cec68085c115322b5c4008973121a033411d89cf0cb204ac1518c7f1a3a1f046428cc70ca20d9c125841f0e1a30a47128291180a21847ac8f670476273c43086591bfa1454641899318fe34743e08c291c4a0a44602894f03b63a4c73181510d623dec7018abf0a66390c6f68de91c4137b64378dfd0a2a37b4344849d18d2318c71d8bbf1cfe12ec0bd843f1b0d390e6428ded0d1212745e5834b083620ac6af8c6918c6228410e8bb7172e390c6788cf3097605ec21f8d8699e722846338c630c4633f46798dcf11f621b475b87cd05013d6640a8bcf0696253c20d882b03b63a4c73181510d623dec7018abf0a663d647b389cf10c237a44848e2111413d667ac8d571516210a7acc50d1abe36e43ea4cff97fe3ddc686850f03b53bde6b383230b2538864378e3b1bc636e454584b510861c9c5ca8b351eba2d9c62a89eb194e3882721cdd9022a39346b5817a9ef330e47bc4f2d9e5a123a70bc319172a113c4bb8b6b10da346c70b4f799ece1f9402a87050b4e17fc055875d185e3b8c1c1836b1906264c66f833b1a0224bc0278a1d1bfa145463f8d1d0f8232147bc8e431ef23d9c3f280550e0a169c2ff80ab0eba30bc771838306d6320c4c98cdf06763404497804f0b822a6456b880112e62434066823b139e19641518a1d1bfa1bd428a8c85198e19441b3841f0e1a38941488c051c763bdc7b3823b139e19646fe8515091e38941488ded12021a2417a849d0e2e17e45738861018e33fc6e9871303b63a4c7018abf0a66210c08f8d2b00263d6277bc815179227f41d8849d018e21843448cff0b2a14ec5178db901ba1c4c0ed8e9302a23dec7018727157e27bc2998beb023e210a721ce43179e167c77b4e43902a37b4344849d1796101c77b4f799ece1f9402a87050b4e17fc055875d185e3b8c1c1836b1906264c66f833b1a0224bc02785c115322b5c4008973121a03341518a1d1bfa14546428cc70ca20d9c20f870d1ef238ec7218edb047619646fe8515185238946028bc9093a253c3448595145e076c7498e6302a21ac47bd86d11a361c9c60d8e129db720546f68e7f0d122efc24e4f799ece1f9402a87050b4e17fc055875d185e3b8c1c1836b1906264c66f833b1a0224bc02785c115322b5c4008973121a03341518a1d1bfa145463f8d1d0f823214663865106ce107c3868c6718c63de47b387e500aa1c142d385ff01561d746178ee307060dac641899319be0cec680892f009e170454c8ad7054628746fe86f50a2a123c63f8c791a3a1f046428cc70ca20d9c20f870d1b3e319c6318e430c4633f46798c1f1b9e21b41238b85188a311c6248edb0d1212745e48bcb11763bfc40a834b19fe2e34480841b018e250425b8cef0c5e37ea7bcccf1102a2f247bc849d0c4633f43448cf3183e373c4368247170a3b6a709cc6718c6384a678cc851bda39fc344849d17962edc77b4edb8b2a37b44a08815179e0d2c20d882b1db533fe6348c6302f635d46d385609db722845c68eda9cff123c6348c631bda240434487b7093a35847268d4b1ad605ec6ba85609ef337f428a8c83132631fc68e87c1185232146028bc9179e12741a5894f0d12106c2ca882b145e228434181db1cc61ac43688db90075346e43989ef0075390e7b387e500aa1c142d385ff01561d746178ee307060dac641899319be0cec680892f009e170454c8ad7100225cc48680cd054628746fe8515190a331c3288367083e30a46348c63180a1c5c474853b093a05ec3448d870b2a37b46eb8a2f102a253c0ed8e630d621b446dc8aec9c77319c6318c1f19f7329c1234ee398522f3424e8f670fca015438285a70bfe02ac3ae8bd1129e20547718ded143a1a2428a8dfc9dc730bc61588c306d62b5c1c188011696076c4b986b1121a03347314f519b9a181a673c50119ce3d44771899299d31b341ea4f7397a62f445e68f729da736fc4ea4def9bd21fe2723cd5f02622e241344dff97fe0c1c30e87e51b6e076c6ff8e4713ae0f4a68bc1db0a1e16c45418d070e26210a76acb891abe2424222887504d23d0e7a184749ccb04447324c279ba225246134deb983a329c62f872f03be0e4c7bece87040d33be5db877b132217ca6f9cabf0cc53b864df8ee10fc62264362836918113cce6278c5317b2253c79980cd121a25cc4008ad7118628746f98e6703b633bc5a58b4d169e3df46f585150a1e37f476a83070b821c84225867b0a0e1dfc40c81491a2e19645fd8bfd10ce153c54f85c90db213440b580790cfe27b419a83d31a16189c55f866306ba1c9a677cf33019a24344b9880115ae37cc0ed8bd91cce33bc6288c4f18aa314c6608383153237bc2e08ed31daa20ac28a88a119d233ec10e8861139e38ec72183d306ba1c9a67dcf33019a24344b9880115ae37cc5ec8e6719f633041c18a990b82346c62a8cef1da620ac4508ed50a2a33a44a78def0cb2219c2e484d102d601e47bc8adf03b62c7c6b08bb50b2a0ad40ec86f512c6277c6998c51189e))) (q (q (ReplayFast.packedGroup 6 0x1e92737ce6f084539ce73984229a030e0c2b38d01153201c274dc383009e3a6c2644ce7870614047ac4ea19d420e0a68ecd1d06d60e0a767c17b0502339c7674f6582f60a047b289e90255348669082a302f538f60bd8ce71c7933b667686eb05013c9e1408f271ec939a618388611eda39a274ac3071d2a0522879c0410d6143c624e80c70d122252766cecd09393bee06388151df622527aacf55018d3a7674e863f0acd43be3e88566a1db03cc3d084ff07fd3ca64c98f29046d338e4c988a119c618ba756cead132543ae4c9805f013143a64ef82369df33be411b50e7809e14043d250e5809e258c4974f1391920b842624eed9dda3c4a5d3c7ed153a2e9a5c0c7ed0ca62e02871c7ed06ed43863f68780a1bf1fb423a50dd8fda016a86dc7ed11a143663268725174d351e32683f51a8d435e326826ea1ab193401850d38c9a2b1a868c64d0d6d433e32680c8a19b19341c350cb8c9a02da864c64d0581431e326827ea18b19344aa4cc782d2236466350c382d229f40a34c8782d2178c6434c4d82d2145c62650c182d21c6285fc169162d42f629b8701028d42ee29b8205190d2c8e29b8a4b164535be29b88371add42e629b8926a16f14dc20550b58a6e12c2859c3d9069a051a858c3d907da321a857c3d90dae2c8a856c3d901ce35ba855c3d910b542a607a89591a8d429e07a817517012d4607a88f316a1429607a8aa0a14703d439650a181ea098a5eaca6712962f5284fca67138e2e02726ca670ac6393284eca670b05426e533840ca133299c14a509794ce1ca26c4c5df0512362284ac5df112e3132849c5df03a235ba848c5df1125423e2ef8a02a11b10143288cc6a11710142938146a11310144388b22a10f10141095085880a0702841c405020d42062028a18a0ff10142a5507d880a12827c5c6fd06863e2a83dc6fd118e2e9a7c6c6fd07963e3283cc6fd05422d4283bc6fd008541d637e8a76a0e71bf41df50718dfa26d2837c6fd08bd41b637e884ca0d71bf42b750698dfa1bc2833c65507ce2f52832c655003a351a831c6550cee2d42830c65504fa393282fc65515f1417632a8854a0b7210c1678352a0b3210c25685329a0f210c5418d069eef2a7c393842f031137ce54f87271be63dda82bc899138a331a82ac899002a321a829c89914863622828c8990c2a3132827c8990e3a35ba826c89909c9412e44c81d4a0930af47c5504796363e2a822c8dd1c99410e4e48e4ca08305e4726503f8fc2393281ec7b71c9940ee0848bd4a07307dc5ea50378bba2f5281ac4cd174d40ce1bc8d46a06309e45c0502f88b62e02816c559170140ae1fd8f8ca053279c5a8502783322d42812c58516a13bfe4b38efea04705cc663502186fa331a80fc55f198d40760658146a0372544643501988d2362280bc985189940563538d6ea027246c5465011958a1fba807c2151439403648680cca01712b40a85009836a1262803c98d11bd342656d8d08a00b372434a8de706d2173c0348c9714553bd66de8ef49a37377468d4d139b92344a77bcde71ded3d8662a8f609ed7378c7b54f359ba63cd2801cdd3000940066eb88349fff378c5614ffd9bc61efa7fdcde30e953fe66f184349fef37a41294ff59bba01da7f9cdcd066d3fc66e685109fdf37344474fed9b9a25f27f5cd4901ad3fa66e7864e9fcf375c3364fe59bd229727f1cdd705353f866eb81929fbf36fc4cd4fdd9b7e08f27edcdbf0c3d3f666f385929faf374c2b04fd59bce213a7e9cdd311b53f466e981769f9f374c1bf4fcd9b6e02a27e5cdd512d13f266ea81209f8f375410d4fc59b92110a7e1cdc915a13f066e482589f7f37240344fbd9b9218e2591cb2309ed3eee6f38adc9f7336fc1464fb79b7e06127dacde70d713ece6f380fe9f6336e448c4faf9bba2bb27d6cdb706893eae6ee82249f5337743014fa79bba104a7d2cdd303dd3e8e6f383a49f43379c3b44f9f9a96245a7cecde302353e6e6f185f29f3337a421d4f979bba1e127cacddd00753e4e6f188749f232ea44994f8f9b6627aa7c6cb5512493e2e5ec889c9eaf37344124d059af2021a798cdc90f953e1e6f1805c9bf736bc2db4cef9b66077a77fcbd915c938866af8e209db731b46ed881c9c8f370c7234d159ba634527c0cdbd1f013c866e48f209e9f37247a74cf79b7e33da716cdbd1c593bae6e98eea9b0f374c6c34f639bce3d8a726cd611c993ade6e989451a8a1752725cde31c953b5e78e8ed699e733cc75b88531366174a75bceb703d6298c2e94eb789be04a44294cf399e63adc26f896d10a53ade0f580a70ba533ce42981630ba533c66f183929cff05ec4f489729c7714dc3404e219b8601d415586449a173b8c3138d0b066a076a6f6cdbf1151390e6df852a9c5335dc6de828f1c51380e65389a29c0b381449e4f7b92ee2e247ae4e63853a0c947bc4e938ace25cc3e8880099bf35bc20288be9c7f373409a4f778db20c5c58f8e3f1eed3d2642388cf08a23d22676c19d19cf098474ece9d01e20f3c673833b19da140466f86689cd339a44a74f59879e132268ec75d1a0302ac690c5ff1ecb169c3828f2d9e5a11947b24d1982fe3bb67768d191ee6348266fcf7307053bb673b8d189e5b01543f284271e59393e72787e50c3a30141834d0d83b62ff46864e4f83b62ff47274f2d9ece) (ReplayFast.packedGroup 6 0x44ae89588f91ae241c48358d9f1c222c7c6178c0317ae2f245e58be517c6399c8998e411a8e19a41188d3522ce339c80c91c31bae034c7e68a8b1b6a2ae48738f8d19ea1f7468051c39c2239041188d7120be417483691c31b6a07ec5a18f1f1f9a3cb46568d9f1c822dbc61b90511936322c82a8cdd1a4a126c8774cdd995a3844720823106822dbc8258d711b3e422461b8503055a0c84789905119ba43b464d8c8b220219d4195821ea20343ec6e590552202168415f5101a1fa440428f873aa20343fc83d910108c2020c0fc5101a202455c8e38ddf04f640741388f9ea38f13ac3638a290aad470e836906b1f1a33d4310912f1e3e15745a1512ba25a44ac06986211f1a470c5e08d6d20f5470e6a38f1f178e459c0fd8b42a3a333cc8e88bc91cce19a48e18f2d19ce375c79a8d251d422b3487791cb238d470e7e68a8b1b6a303c55c8f8d2386339c75090ef09e2439a8e1cfc1060a468469051d18d0e313c6de8dff1dca23e46cc905d1dde30bc7578f250cd247445ec8687189e36f46ff8ee511f21ed46cc8d7120d638446178b6f0462470c8e48fcd1b6a1cfc7c68cf71cc9474672091d123922ecc83d51d19ae23f345458db515723e34368846b21ce34028e7ce3906ba34228dfd1bf1c5947367798eaca34335ac8d051cb89e23e9a679cf2d20ba357c5e08ba5178e33cc76590651d5635343348e650e7e3f346928ea11e4639bc63990e8a3933cb46eb8f1b1a4a3a848e291c7917a439a8e2c6d11f4d470e6cc8d711b3e313c6bb8c2f1a96414c6598c3720a2326c6559056a383372c67e4f8b9c220d04836912d2256188478f8f8d178a2d0c3998f8b1e4946fe84483daa37b380471c8e7121ed46ee7089159012e39028dccbb9205946de5df8f24a36b313c8d9cd9b180d46c66298d9b1c5134766178d1ca35f26448a551ad955e2efc38b8573207a34fc89151ab9ada452a8d4c40720793cbe2ca8f2ea34f2e948748e72a34b37c45e78df4a3473be487351a1a0063cd426c8b42a33f38e4738519da01a39f28cdcaaf0b2a42946f88f550056358c8224dd199623742808d19917a62f445e690111d5a43d465c8cbf1d9946668b88bd317a22f348098ef3196e32f4766519799d2366c6ce8e81232b2d2c8c85193973a2e7c7d587b91f5146466838c291d69463e5d18b9d177215e28c6cb4b18523cfa73ec23b1dde196473e9172a3173b8c82a51899d723ac48c1d1831bf145e68bd8b4b21e6341c82c8eb51dc639ec74a9178a30f2f445e691859eaa3c248c1ccb51be94606282887f19c23ae28bfceed1e1639ec5a58e011be730a475a517d8e2630a46838ce9169a2d2c615917d1cf63c2c77680dd1e9245dc6f9517d96963ad2600cdf318021c9c3a2818898032ff46008d10a2f733a47a451798cb23c2a8bbd0f320b145d66c99112a2e72d2c685517197a22f342ca8ec09ba72d2c5a68df31d6a380279ecdc91ba63cf276ccdc91aee3b6270bcdc31bba385a746cde31b923a32770cca917523b828b7cde31de938de6d98dbd1c6d45b66af8dc3082e1912781c5711b923c0a717cca518aa38ba7c8cd330fda003c7c8516b96de1fb435a8aa6a2d334cc3268b091f21459e69a864d0f8e1d3a754cbd702d229e475451659a6a03d44d5874ea2c72dbc07a81e3154d458669a8a670c6a1d3a8afcb6f14ce2894553515d9966101425c80e0a2b734d437e80650e9d45665b786fd09a62a9a8abcd330caa1ea47c851559a6a195421e874ea2a72dbc32a8849154d45465eb88990a323aa27cfccad11321e4c7cf514f9966226441780e0a29b34cc0ff8f90a29734cc0f48f90a29334d412a874ea28f2dbc1758aa6a28b2f5c19f8ea8a2872f5c05f8ea8a2832f5c37c8ea8a27f32b40228f9ea27b32cc35080e09def357477b4f5f91a631547af4e2398b236f46cd8c1d1aee36cc3a1855512de388c1794f539aee36f42b88f529dd32f5c36a8ee89e97308c7a5513b984636d43815139995e37943424f0f995e3c3a6e3cdc718ca204a89bcde10a8d38ae5cb8dc31c552cbe5978db1094544d66e3861a9d7b2e8c75e513397463caa898cbc31bca1e42897cb9d1bb22472896cb9d1bb20732895cb9d1bb2283a894cbc31bca16ca893cdc101652cfe6da8b3f060544966af8dc30fa9448e6af8dc300e944866af8dc3089d447e6af8dc304d144766af8dc30c89446e6dd897a98df36ec0994dd19ba231bc2ed51199b8631842e251179b820992736cde11cd944566ed8c6d0955444e6bb8dbd127d39566de8e54a22335dc6de8a2c980f36f46bb8c06a21f36f46bb82f298e336f46bb85d09c4f317c6d98e269b97319c6e58c7110752d0e6e88b431559349e5a18d26a21b2e1447a87fe9a0b2ea40b489cd1a09442e5d485370cae3412884cba907b20a0c6825107975222643f18d04a20b2ea42318d04a2072ea40be8d04a20304342f0876b100d43fe008822b038d43f649a8355049143ee2e3857714a13376292875519ba150a68cc94f0402346436687ae9ccb253c732820099d3253c68c8ce89d030f4c74084510b1d34261e98d0901ee192275ac1db1d6a1ac279fcf3f03b53d267a481daa1f3076c19a83bca1ef076c28785b09e330d2c78c88a09d633ac41a550f586960f041ad4d0f8846013c43c892e9eb3108c1c18d0f1eb13db6211804f1a1e)) (q (ReplayFast.packedGroup 6 0x3e2c08f90591d7743e47858e7a9f933b8c6028c831c4a3aac7858ceb1cf61f6455790f91a16402c82c8b471ef63ddc7088b95166a3d745b38f8ea0d730dc61a8c39185e44346428c0518fe320c7128c7910521c4c06e906b1ee63aac67587d91f923aec67a8ea11f06403411d86591e1639ec87c8d0b20162d1c7bb8f2b1c222cd47b28f731d42320c7558ceb0fb2375c6348c63120e31227b2cd011eca365c6178f731f923aec67a8ea11f06403411d86591e1639ec68590f92016320c7558ceb0fb238946028b471eee3cac6288e11166a375c5ff8da31ef21b8c88d90fd00192ffe6148bff1f3e3de43378cab1d5245148a08a0108fe1e2c7488be319b6164419c91152276347a7b2cf651ee63a846418eab19d61f646eb8c6918c60c8c6244f6599c2399e5d291c79df2343a624d0091b0e262487ecbe30b2205bc87e4ebb99063aac67587d90f2a3dcc6178d231bae32146028c6918c6389408f8ae3013a44046708ebb1b0e369c4c48c4921de3e0c806823b17c619647858e7b21f2342c8058b471eee3cac708859102de2cd487e4ebb99063aac642809d19c2365c7588ae3023e33ac3ec8c2f1a46112c6eb8c051c4a39fc690900d21de08ec32c8f0b1cf643e4685900b168e3ddc7958e1118a23aec6288d9719063aac6758c851a96368c7bc8df90dc61c5c5df911b235200348e38ce29d773e7c7bc8df50cde32ac36891452282454475d8e9117c61e9c7338cdb0b2205bc88c84a71bca3d946718dc100d6411a87ed0fd1e4d3e7e6288d9713021b8c6fe8e052235471e0b78be2a20330bc63f8c6918c631e45d28bcb179e3be48c28e6f2012340487fd0ff1b0d3f267b98c2f1dc631fc63c905921f239ec7858659047640347c18ea119ea3374771905921f239ec7858659047640346748f49185243cc579905b185e348c2258dd718d2318c7e48e7f1b0e470c4c44cdd974a322e77c8e6e99eb31fc8d151c39c4a30145a38f77200e2f8a7e4cc8519063aac7588ee320b243e473d8f0b0cb208ec8068f831c4a33a47a48af320b6301461490f3168e3ddc6758a2f185e348c2258dd7020627dc4b290ef19c2401c5f180a10f66399c6d18f791bf226043718fc91ec6376c2078f95080e338a733cd9719063aac6758a2f19b626047bc8df50cde1b447d98f95081e167c6715007a01a2ccc8034be39d6632366d78f4ea00f320c7558ceb0fb216440b78f0d21fb43f4671506b985e348c2258e8f18523b8c7888f8b234e41ac642910d17ca3bcc6178d2308963a3c6148dd71ece31a46318d87200e39f48bc900d15c602747c1918721fe43ba803cdd718c631a46c38989185e3b8c7508f83201a08ec32c8f0b1cf643e4685900b20b22b8c04e8d0121fe38945a38c051eee3acc85a8c85221a2f947798c6718c633847aa85950fb23cac7088b35200e276c6d78f4ea00f22cc2c8816f1e4e43f475c506ba012047c8bc90591d4243e47c18e7b1ed340347b48f0aa013348c2258f671a4239fc8ced19d1d4143fe6d38c48a1fb14a45cc8f8e9e572ccc6c4cb8b02963e3a8d3d10d18fe31e48d34c49883e3a9c0a090bf1dce146c6cf8c051b2e336c19c89811ef219bc8a28c491b11336e6cb8fc91bfa334c3378f789f17443463f90e921c944367b38f851a3a3e0c8ce515d98d2318c6d58fd69a73355c6dd82b31ca208a42e18fb71a723eb26c4cd891a6a45725f2d00f18fe320c79451c1856631c2885cca9010a442a7e4cc6918ca3f226becc731cdd3c7678e8d030cd143ee7b98668a1db2e4c5cb8d0d1d493c4e38b85f9207944ae6cd8c70a3a32a2c82c511b8b1a44626f7cc2d185635ba7f4c9f118e13a6663e8ef8a1b335246ca8d8f1a1a34645c48b73882e447a686ceed1e152fee67f8bfb1a1a413a871cfb31cb233c284ecc550d5a3e1a84dc6ad1ffd41a6484821d1ee12d0e14789d720b230027f1cf1b20063f8c26c839520da2d0a896cb33172a13ec3ec8e1102962ca47c78aaf12ee44846aa8d4d1ab234fc6af8bdf225a1e6410583f1003241a484d909d21c62dcc86c914b07fa3a62871d0e31c22235c6988b1d205a008c7f48def02c2446c10c4fe39e36400c26c8fe2a39f17b44df83051f82361c44f8ec49e5b30a479f4d259a4a3cb28decc031dde39a48de8b211c9e392468891cf1c7239c28e7ceef239e43dc8c68e11166634c46af8eef185e35dc6de8c4f0d0e2d4c6148f3f09f625dc0a59121155e059c1b78551212e1654675906d1ede41743768f8f1b5e22dc5948b271b9e341c6b88d991bfe1ed41ed8e5d1dca130c47c91d111f213ec708814b12ee44841b78f6f1b5e3e3c2a8905f20ba059c83688cb155e357c777912b1e6e412c6b884fb1c22052c4bb912106de3dbc6d78f8f0aa2417c82e816720e242946cf8d5f185e300c69f8d4d1cca1cfc7e68dd7186e3c4c87690fb1afa1cfc6ec8e1d2096373c82f8c03238238445c28be520a244b465085970eda37b47ed910d1966325c5d49054a38339045b790511936051409391c09afb42241d78503055a0c848288ded1fb62e1464d8d7d196639046e58f8b0dfe336c2604f8b9f162e8c5988f2a9f170d041188f8b21fa14944d888f0a1fb43f45eb90ff0ff6220401650ffa1fe415c804906b14e2401c82a8c8d08c228f41f44c8d991a13ac36382ef138541ae08683a70171) (ReplayFast.packedGroup 6 0x3e0c806823b0cb23c2c70b85050bf20ec48f591850fb22abc6ce8f8f16ce14a46d7911d1e4e35346aa8e511db23a928fbcc85221a2f947798b95185e38448f48e7b1ede1f6455791ef13f62ccc7c751f59eb634348bf823b1cf640346858f831d423c4467a8eab19d61f648fa8dd711d6129c6418eab19d60bd467f8c8518ca31a46318b291b5e2c9c1ae8ea5200e36646278fc109860da472e8e0d221e3a144b78ecb19c147d672d8daf23ea36bc6418eab19d628bc6328c6918c62da40a58f951c2214ec742900723ed47d67c78b3523e93d966178d2308963a3c614917b20d630dc61c8c2f1eca32347888ea11f06403411d86592392301475d900a9ecb41ac6178d23089630e46148dd71ece31a46318fb10276183c7068d871eca3c4467a9203023e3a1411d8fc8a40733a47a48af3185e348c2258c291bae3b8c82c905b21f243cc73d8f0b0cb2470c11d51f99d663ef27aece1319c547f68068dd7190a31a46318ce51dce361c73f896523fa33828c0cc2f1ee63c2c32c823b201a3e0c7508cf523b63dbc5578ce91e9230a477191231aae416487991dd23bd48266eb8f671dc633fc641917321f2342c82c920922e6375c08f809d240244345f28f6719fe32146348c63230233fc7388f6719063aac3ca8ceb155e3d746418eab19d62abc691844b19fe31a4631900d1f0639fc7508d8713123acc8fc8743151e3a946868f7b23bd47e62aa8f4e9ebb08ec32c8f5b1aae3dec7ae8e212246477c1148de910fe17e48048c531ca2338c8c28555194e36448fc51819e22469c75090091de63e0c6c3900d131208ec75986591eb63c2c6ab91ff151e3a944b785fd1eaa46042ca8aaf224548267c58cf51d423e0c806823b0cb23d6c7858d570aaa3dd4671920501b233948ff85fd151e3a927bacc831f163aac6758aaf221a31fc63c8b971c42448c10e8f751df2343a900cd2308963d9c6428c8318d2319c63192011e223aac9038ce1241247fc1b48e1d1c1a361c73f900d04763d6c5cb8ce30aaa480a900d1731ece33fc6328c6918c63a848048f831b0e40344c4823b1d6619647ad8f0b171e3a942aa9200a41333fc641896f081e43b4671520798fe31e466e520598ce318c901cca7116548063a18fc0a3ff31946318fc50a623ef28fecc6518c61d0c4b78fc4a3f705c472f91eb1196448a8fccda7081e438a8fbce0f1f81396e6d78c831732338c6538c6518ce318c8038fc11cb622ca8fad00719fa396c7e04e1796922cd45ca8d5f1c2e2d2459a8b951abe2d9c5b4912102ce0dbc84b8d3122b22e0437691f09c2f3e3c3af87d315b2428484b80af2246385c69e8a53237547c65298f94a3e730bc73d8f6f145e47cc7858659047640347c18ea1173e2e747ca51f39cf621fc28285f9076246146ce91f31b5e33a4617910d17ca3214631900d1f063a846fb8eb906ba3a044b7816f23e23f0a8f9c23b0cb23c2a8f8cc5b23db3b248874ed98b220acc4b78ed8a3df39ec674910d17ca32146338c63223a44846a48d591a9a355443f85f907623a048c28c4f23de3e0c7508df71a3247b475c51efa01a08ec32c8f0aa3db329c110824723823b1c4104f6fa21a2f948cc91d2a3d332148868be51de62e5468591e912ee47ac890836f1ede2ccc6c451eb8b2a17e41d88ec0a3cb32146418eab1d6233ac55787d9172a33fc7c78b670a5236bc88e91211e4e35246aa906923c933ee6428c831d563ac46758941145e2abc7b98b9519d239ec7858659047640347c18ea123b6448c89091ad1a9235646aa8df91a063a046fa8bf917ee3e546558a5323c63e7467150d9990a320c7558eb119d625045578f73172a33a47718e0118ce318c70891e91d6a39ec7858659047640347c18ea123b6448c89090d91a9a355409881af1a323a046fa82b3189e340c6d791131ed61ed46718e1d19f547a63ec8b331b11479e6418eab19d62abc3ec8b9519fe3e3c5b385291b5e44747158f271a9235548f2cce31d4a329c8b751e39bf233843fa8da3044247868a885cf1f6547668ed8f1118fe31e42868b6b1f2a1c5c8ec51dfa3b63c445178aaf1c2231fc63c91210a1a2dac7ca87171eea3be473751db9e2231fc63c91daa3bb474c5578b89185e31fc63c89771e16448432c823b201a3e0c7508f1119ea476e2fc83b123b33dd477c8e6ea3af2bcc6748f48a3ab30a47bd90f319d23d228e9cc2f190633ac7558f0b1e221964730cea11cc208ea8bdcb4b22f645e4879900b116e301267bcc291dc6380475a8f0b1cf547267718f0b1cf643e445b9058991b30a46eb8ee319063aac6748ceb1e921f645578af3189208ec8068c8d189208ec87e8e7b19b63432646d05920b643e48798c051cf634345ff8647227726fc89d80d919ca323289dcb95185e348c2258c6718c622cc67e8cab166a3de47c78b670a5244847868de9133e3fd2712cc6718c6329c46988b299b7355c8068f8319d2320c7558c2f1a46112c6eb8c6518d2319c63189bf17fe26247428323120e43bc66d8b97171e338c7408ca70bfa22cc72d8fbc980b30147128d1f96423dda66dc64719d62abc3ca8e21224637a47fa82431ef237d46558f551f3f368c8a050fd980a389487c8d0b20162d1c45b8f7697ff26fc5f14c499ece3f2632c8fc91eb53d966178f671dc63a848048f83201a08ec32c8f5b1f92)))) (q (q (q (ReplayFast.packedGroup 6 0x33fc64281bd013a1a0c8ec8ce119c6366c65391e321b240f287fccf51eea483c671920501b2339477391ff1b0e103c87f8d209e0b475c77a84b506b203747ad8d0d047639ec80690f91f0641647508cf5023e02747828e7f19c21a0c6c38ce323be262287fc32319c131b66418eab19d62abc7b98d230896373c6eb920b1dc631a4633900d1f063a8467a81bd18da320c6e78c6518ce1a0c3058ce321fe3c32636ce111e0a47d408f9176a1ff481435680b50e1a38647f852019b86375c77190f920b2355c08f809d2402448a8ebd00b21f239ec6eb8c85190630bc6148c39186a475c6748d0d1e9220a438990f320b62d2c7858659047640347c18ea11e22481c67a8eab023e2b8c04e90ff19c13bd68e8906b1dea30127b4d1a7240e483c7c18f6898d744345f28c8518ca319c6358c6d23a6484c75c870d0d5a38647f94ef59bae44347b38ee318fe320c63c8c39186a3bd47b98eab242e1e545d292071df2483c7c1900d047619647ad8f0b10521c4c73d8d0f21f2416408f8ae3013a440290bcc39185e373c6eb8f671dc63194631921719063aac7b98c2f1872373c8068f831d423f248068f83185e348c2258c391b9e375c7718c8518d2318c4f7813719ea3c34545882917c634344c486471cf6361c87c8e7f20b20c8c4838ce11cc643ba7e4d21301b233946eb8c6518c63f2290bc23b0cb23d6c78588290e2639ec87c9059242e486406c8ce51f913bd661c8dcf1bae3d9c6328c631dea3c446748f49185e348c2258c391852373c6eb8ee318d2319c8068f831d422d2c8bf90f310521c4c82c8f8b13de487a77ac23b1eb620a47c589ef2432486e90d80d8a43f047c782522199ca3ef287fcc2f1a46112c6348c631f0639fc87f90eea42f320c7558f731b9e375c6428c6518d2318c0d389ef19c633d49078be313121ecc6c38d210646241c6708d011b2e0e5c2078fbd1ec63ecc1b489811b46415a8e8d06b221a31fc6418c7923a22e948d392071df23aac9078ceb1f062abc806823b0cb23c2c73d90f92016301468592151516485c68751d1a416474480590f9185239ec8798b4b244230bc905900b185243cc5a590f91cf63c2c32c823b201a3e0c7508f111a46112c6748c3718722bcc6e1906b1b9e320c90f8b97171e338c7408ca7240a0b4c8488ef5187230dc80590f91516336c82d4ef599ea3ec43058d991dea3c3290fcc85190630bc905900b185243cc5a590f91cf63c2c32c823b201a3e0c7508f111d563ac47b78aaf20d6487c67a81bd01a6448489185f50a1a34fc81e8f70a443384490f91dc9deb2af477a521f985e482c8058c2921e62d2c87c8e7b1e16196411d900d1f063a847888c3718722bcc5458cdb20b5487610e8f64a43733947e4cdaf1f814746602906b1b9e375c7718c6518c630e48e88c2f1a46112c7478c39185230148358dcf1bae40347c18daf1e9e0da407688c11c3a3a1c70c9213034e27bc09b8f0d1c5e3e2c7888a8b1d4222dc8bc51d1847619648e88b951b9e33fc6418f0b1cf6342c90a9069034e338c6d7835d1d4a366462d8fc8a3a33c2c73d90f91b5e3f041b48e1d243227bc7c588b723a148666338c6319f9398e731842d1fe941a66418eab19d62abc6428eb119fe319c6318e1123ea25dc67e8de920d244744108ce31ab235547438c55194e3384752822119e1485e4f781bd23ea384290ad0f91dc622dc82c4e2f98ca320c633920f19c633d43568e2f1fe6267c7bc521398ce318c67e5211a0d2448a907cf731cee3a82906cc8519063aac7588daf172a44345f28ef31cf632ec5578d57105a38848918e811bea41a46818ce30056316c2fe8ce11b3647a2905cce91e913f262fe91e8a4071ab47f84c8d8b3e101c4b591849db325ac7cd51e998ca318c8f68fc4997744345f28c8319d646647558f0b1e22196411d900d1f063a8465d8cc11e5d33ee5dc8e6aa1b33ac45e48df51a96358c670887b1b36088487151f3897635ac81e51f7a21a2f945cb8eb9183a48128ecd123171e3c2c75251df9d66103c8ff51d3998232ec8fcceb123fb47f46fc4f5d9e123d548fecbc91be947d65c48977224148262fc83b11ecb37d46f8506ba21a2f946428c2f185230e461b906b1eca12d41ac92091cf634347b78a2f23ea39ec6748c2f1a46112c6418f731d563c2c32c823b201a3e0c7508cf5240e46045c78e8123fa2e5c06c8f5ca3eb3c448d38f8b1de647d4691844b1d1e375c8868be5190a31946348c63201a3e0c7508b9f173a37dc8bc8f95023e027443f9009230e3ae46c384d5081e47e44c451f5847619647854f65a0d630bc691844b186e30e46eb8f671dc631946418c6718c63d9454591f519d23d246148c2f190a31fc6418c7921f239ec68690f31696477478591d31c2219645578a2f047640347c18ea11e2233d475591db23be2de45cb8b8f19c63a046538d9923b2449469f8d591e2633748f151f5a01630148fa8c2f1bae44345f28cff1ce232146318b9523ee30a46178f7323e63dcc617910d18fe31e45d28ef91cde343c7508f83201a08ec32c8f0b1cf6342c59991e6a3e747cc6428c831d563ac46758aaf0fb22e546eb90d9166a3e3c67d8d0b16ce44842fc83b11ee147ce67a8ea11f06403411d86591e1639ec6858b3323c947de78891a71f163bcc8fb8b3523e645cc68591e91d42) (ReplayFast.packedGroup 6 0x32148ff8daf151e3a0462b8d9323d2377c2fe896f19c633846ae896b1f5e34ac7ec4f359c22314479a8daf151e3a046c98d45221e1ed470e8cfd048e16440b78cab1e1a338c6fc87cd1c493cae61c90fd19ea2ffc7888c831d5633ac3ec920724163b8c6028f2b180a30dc61c90fd19ea2ffc788906b24163b8c72d8e7b1a1a1c4c76f8f11240e39ec7858659047640347c18e771a46320c7558ceb145e32147588e2f1e2239dc691844b180a401c6418eab19d628bc9038c8518d2319c63191c32436262490288b31d0a338c655853b1bf2101c7cb4edfa1e622dc82c4e5b9dc643e4685921119063aac6758c37187239dc691844b145e41ac7b387131eb608ec8068f831cb62b344d690ef1cfe13c429d8faa9cb7320c7558ceb0fb22cd473b8d23089628bc6328c6918c6396c7c78daf16d2401c7e08fab06d214ec76f4f2b9c223cac7088b8b187239dc691844b19063aac67589410fb23d9c67f8c850e263d6c686823b1cf6342c6c48b7f1b5e0d748038ea52426366462782d301b23974672910f1db23d3a795cf2b1cf634346368f111cee348c22592071cf63c2c32c823b18a230147088b8b19063aac67589410fb233a46428d8916fe36bc1ae90071d02484c6c982d32436397476c910e98db43cc45b9058a3db17f48f68f209cc33c2c686865904763d8662a900d24263c3465388210d5a3a1c7ff8f61032a3de28fbcc551ece33fc7ad8d0d047640349098f0d194e20843568e871f0e17f41ae8ea4a2ef0acc68c513ba21e48367648f309c4b2e347b54d4599063c447558ceb07ba09cc9038c851bbe17f44b78ce319c235744b58fad1a8a3f6279acc511e22481c6418eab19d628bc6428c6718c62d942e18fab1f5e34646f48bdf1b160a946fc91191956003485a82469a572d945f1cd451f5947fe7c18c831e223aac6758a2f190a481c7588e771a4638ba795cf2b1a153b666ef85450bfa338476c8ce29c5f38bc36884f11bea43bc68187510e2e33845738f969c5f320c7888eab19d628bc73b8d23089632149038eb11f563ebc38b853b1a0639fc6fa863713fa3382908c8b720b140262a2839719e143f65ff8ee3151620a46868e7b21f243f482c4eff844247025ffcc2917fe33d48ed8c831e223aac6758a2f155e39dc691844b240e3214758906b241630e461b8eff1b9e40246e791db19063c447558ceb155e481c6748c851d622e544f7876d2422448c8908e1119c633846a48d4d1aaa47d40988c551a1637d473d8e8110f60b8c68c82211c5d4026602900b21f243cc73d91f51e16384432c86830c1623a411d8ce3238a3e9c80692051bea376c786870d05c64022717cffb1c66470277fccf523b6320c7888eab19d628bc64292071d623dcc9058f971f5e3bfc602900b21f243cc73d91dd0da238448eacdf50e2e340a77fcddb23b6320c7888eab19d62504557920719d23214758920b1dc62e549089123224233846a68d551aae37045fc8b6b1bea43cc6858d0320b239ec74091ad1a3238441598139035e313c7b58ce31b5e21ec1718e2d1dca3bfa5ffcf1119063aac6758aaf20d6482c5798c39186e2a2c77a8e7b1e16196411d900d17fe47546e7900d151630e47888c831d5633ac5578c85240e3ac48358b9524223384717921323fe373c90d51d5980a416c8ea8e1123fe08445818dcf1e2239dc691844b19063aac67582f5240e32146348c6718c62f8c90d898911663a146558d2b1e6a37e25ffce7b1e16196411d900d23fe3c449038c831d5633ac5578c851d62482c5798bff20b6355c4df921b1c492ffe78892071cf63c2c32c823b201a320c7558ceb155e1f64674920b1dc630145ff8647241a44ec8bb50099c323dfa717cdcf201a3e0c6ee8e771a46112c6328c8318c6069c09b8ce31e1a103c29f8fbd01da23047438e191c5d47fe7c18c831e223aac6758aaf04e639dc691844b190a481c758920b15e614fc2c0843f19c243bc73f8d5924222e54602900b20b643cc4988d2b1f5948466ac8e21224637d40158d02a3ab482c579900b23aa416a712ce2519c62e5c9084ef5a1f2485477a51d19d42475e78592019f06480432c4c6b8e42112c6e7900d1f063a849078f8b13de29bc3b68c6b1e194806806823a9deb402c6024f0598ca318c6d78fc0a4373194631921aa0d741ac8868f6718fe320c63c8c2f187230dc7828bd3174a469c9038ef91d423aac7c18ceb201a2abc11d86591e1639ec87c900b1dea12d41ac80dd1a1e3d6c0de92009e0b30bc7b38ee31e0a3c448eb8f051e2232148868be51de630dc61c8c29185e41ac6e791d1096a0d647c581bd23fe348c2258e8f1bae44345f28c8518d2318c6fb919922f22abc6ab811f224647dc80451ff9d423e0c806823b0cb247fc7858e7aa3af475c77a80dd1eb645fc7304f019aae41628ffc1bd201a08ec32c91ff19d62abc7858e7b240147fe6e78dd7221a2f947718c6918c643e49009059155e047c04e859520123d546c38989216a3acc90c91ff0d06103c75c51f7a3ee3c046c34f05985e348c2258c3920d6373c6eb8f671dc632146418c6918ce318c7b98eab1e0a320c7558ceb155e30dc61c8c29185e41ac6e78dd71dc632146348c6323a212d41ac8c6d047619647858e7b21f2342c82c8d571ef6384462990ff042217d46ab8c831d5633ac5578dcf1bae)) (q (ReplayFast.packedGroup 6 0x3dc67888c8323aa32ec25a8cf50d06338c474860b01ba373c7f98e771a46112c7558ceb145e2abc8358f671dc639ec87c8d0b20b23dc465d8c371b5e386a7b8cf0d201a08ec7ad91db1aae3dc25b5c8e919063aac6758a2f1f4e2abc6428eb1238a2dac6fa91250bea340c69f8f12a3033b8c87c8d0b20b22dac6ab91249ee33e9c5b591249c37317c6328c67016a1ab46778e1b1fe147568ea8e111fe63c4465d84b501ba3dc473d8d0d171246027b8ccbb096a33d406e91d51c223fcc7888e771a46112c6418eab19d625045178aaf190a481c758906b1ece3b8c87c8d0b20b23dec7ad823b201a3dc465d84b519ea30dc61c8d9f18a63c4473b8d230896320c755920720d632146328c671c261cbc65382d30e1a208470c8d851bb60c448f38f0c9b0b3a1c6758a2f1f563ebc5ef8de91bf23aa47ff8d850eea42527b8cce31ee232ec25a8cf51872320c7888eab19d628bc64292071d6241ac6328c6718c602d43b38cfd0e1a38647f78ff11bb624ac7d7859f1be93dc65c68f711e1945765c48d572245380e60e8c6718c61cbc7014f7186221f347d78f6b0b3e3dc28f3c0b51fdd475665d80dd1fe6320c7888eab19d628bc73b8d230896481c65d906b190a30e461a8c37096a33d48ea8f0b1a1a19648c091db04762e5c7cb900d19c61c5c29d8e131bf239fc8f380d8a3ab32ec25a8cf5186a30e47f98c831e223aac6758a2f1cee348c2258c85240e3ac48358f671dc633fc73d90f91a1641648ea8de923b63d6c11d900d22ba3eac5f583111bea3c346818daf151e101c5738ea519c6338462c8d9b044220f4325910f1c663fea8aecde91e2239dc691844b190a481c6418eab1d621c5c29d8d031bf239fc6fa8dab22ba167c0a08ce3194a3aa27f9c359197547567d78f970da2475265dccbb1fe6370c87e905b180a1c842258c3910521c4c9088dcf1dea39ec7b492011f1629bc3b68c6b221a2f946428df71cc23ae2635cc6b0476196478552119fe61c4c61790fd20b63014835921122f639ec7b78a2f16923a847bf4ef59dc643e445b90589eff3e0c806823b0cb23c2a8bdcee321f222dc82c4ff3985243f482d8c0524163b8c7f98c3922f6373c87e91f71976416c6028721089641ac8868be5190a2a2c7bf8f691ede48045178f8b14de1db478586590476403463592131e1a2e7c5ce8df710423e9c75c8e871de93dfe6e78e11221a2f946428e7b1a163d8490c870d01b2208470c908519ca3a1c7bf8dcf243220847438e111716443463f8c8318f23aac8348ceb174a2abc77c8d0f23ea29bc3b68de91e4e47b46714f7fa34e3e2c7798a6f0eda3c9c7bf8aaf1e0a47d438d83b10a0a17e48c24f7f99d63ae462a8ca70d5a3dfc7ff8cd323ae3c127f9cff31cf63cac87988b720b13fce77190f9116e416277acde923d9426e653909aa3af2b3476d51ed8d5a31546538ffea2f730a487e91f70e42112c7478c2f22f630e46178cbb21fa41ac54591ed1ede48045178f8b23263a848eb517ba2f63a847c1900d0476196467b8f2b1cf63bd28f6ce1120b644345f28c8518ca320c6338c631cf6342c7b091ed19d63aac8d38f8b1de647ac8fa90970dda3ebc6ed86d106223bf4793892b0b223fcc7838cfca3db384460287d91666362265dcc291975485629d8f1a997743f482d8c051976069c4f78dcf242a48047c5920b1dc62a2c79590f3116e416290ace7b19fe320c90a8a8b1b5e0d747c58ea523da338a795cc2f1e5547b66cc8c5b23d932ee65d900d0476196478590fd20b630148e48ee31cf643e438988b720b1479e773915c997743f482d8c0523924844835910d17ca32147c1920f1ec2469c73d8ef3197628bc5a48c2f1d412d265cf8b9d1f554846908920f10523e2a908cf83201a08ec32c8ee31e1639ec87c87132421472687e905b180a2cd48358f6723ee47245a4910d17ca321490791a71de63d8473d8cbb145e464c6178ea096933e0c806823b1cfa19645a48f83201a08ec32c8f0b1cf6479c6854b49a34e2d247858e7aa39343f482d8c05166a43f48e48e7b24023e2c8f290fd0e42112c7478a8b22f630bc75051e59f06403411d86591e15472687e905b180a45cc6858c2f1d423e0c806823b0cb23c2c8e48f83201a08ec602910d18fe31e48f28c49174a2a2c8e351c99f162a2c8e44b49990a44345f28ef3166a342c5a491eb1c2e36247a291f496932d245ca8d5f166a1f645178f8f1b122da470b8fab1a620ec42fc8a532076458c8164f61a2e630bc75051f79ece3b8c7ad917f047640347c18c2f1d41480690792011e15416e905900b21f230bc6148e7b21e63cae5a591d097ff446470391c0a1fb30a487e8cf517fe3c4473b8d230896320c7958dcf20b627bc537876d19c630e477191f70e263d8411d86591e1639ec87c88b720b1416e6e78c3917fe33a4835920b15e6301480590f921e639ec686871320b63c847888c05201643e46e78ce918ca320c631868319c631746d78a8f1d02364c2fe913a9e43484c62882d301b239746728daf151e3c847408d4522ea170c8bb4f2b986e30e487e8cf517fe41ac9058af31e56402c87c90f31cf63434389905b1e22481c73d8f0b0cb208ec8068e771a46112c6418eab19d625046748c8518ce318c79a8f11240e39ec7858659047640346418eab19d60f74517827319d2) (ReplayFast.packedGroup 6 0x3e4282dc555113e33bc8578016a1fb31f4794900e9a0336146808eef1a060d647334fef9be200ac7aa51e7935a0c146044f8d99521b146824d859dde467e8cf8d069a0330a46808c290e263612692ce57058d34065a28eef23b92c8e0a282ad164537b639f8dec9b0b1c547778e691c222e2c7278c03237a36146d7835d16522c9c8ed8d0109f64772680cd9f1ae235dc6cc8c4f0d0e3c047728f131bd231fc72e83571fe223e460f87b523aa0f6c5998d031a3a403c6178ea1163e38445c58e391ce23cfc0a589771a02384471c8e711e7e25dc6b88b3317161f6455782f51b122f8c88e8e651a7e1cfc7e690891bae34947938f1b1e3e29bc5e2912c9a0316546808d9f1ae235dc6cc8c4f0d0e3c047728f131cba130c60f87b523aa0f6c6178e4f1b9e3e346548cab231640840ec834703723c0c845860d135a29c489f914f20313e366e78c031aee313c3438f010f6a0f6c71c8e711e7e307c6cf8c391c2225dc70c91d51c3a412c8288629075e1dd46e5814521123fb46da873f1bb63e34732816717c534066c4875f0fa62b648389073212e41748998be3223a43ac7328d3f1ab21cfc7e690891bae3494566871b1e4e3c7c6808f5501122f147098f189b0b34446818e48a29f34d48a74f13995a32cc80c4ff1994e3fc2844c145055a4222681ce01233f467c87b4e1b989e484e4eb8d238d0e38b2780c9d71c5947767228f3ea3b738e468451d59942326c8285207994e0e8c6784cf583663bf25f1cd4d22d937b61d48dec9d7f43d475f4b79868e42228c0cbc1178e40ca69cc1b31be933fe6538cf0a313447463cc7b9223d39265908e489ccf2c846004c7f9c8a46327f9cdb91fe544368868c7f18f2399a8b9cbbd2295480e5de91aa9e0f1c5c6b18ae720c13de66b0902ca33b167c2038f249fe305bc2fe8cf09ec3167c2228f9c98c72ee47ce4c67a1321f4a8e8cd3d1a7640b2709c8a70f9a3d5a77fcc551ce235246ac8d4d1aaa3d547288eff1d4931965df9044a41f355c88e4f6794ae2784797521994ae27847b24f719c12444a788c3110f9a033c7ab4ec18b2a08744848ec09c0716545cb91231c42087476051839d620ec42fc9182a3df2e3c6aa8e2099ef3ac40ca809f23f93cae75886e30cde47f27b7c86b1be9342e31b8fbc9f1732948d3cda322a1320e38b903c9eeb1c5c5df8ae71ac640f2642cd63190947de75889e114ae47f2642c77b20793b8e758847b0afe47f2905ceb31f8141ae2cf84071ec932ee04f8195072e3d727f9cff3197641ac905910d17ca3b8c6428c2f185230e461b84b506b203748fb8f751c222e246298c83234e3e2c7798d0b1cf63dbc7958aaf145e43cc67b91ef20b219640988d570476448c8068de910fe14142fc8f83230a3a846fb91931d72373c7018ca710423a1c2078cf09a1732148868be51fe632ec1ac80dd23ee3dd47088c83234e3bcc25a8f8b18a630dc61c8c2f20d63b8c87c8d0b20b23cac6ab8f7b155e232c84b8ceb23d643247888cbb1c061cbc06c8ce51ee13c4675c8f111b9e1bcc90c8f6705a602d46d7920e9e231bb47d78b65164e3eb2907ce1519dd320e7718c831d56483c6758f83155e403411d86591e1633dc73d8f7b21f241627bacff3197630dc61c8c2f221a2f946428f751e221a0c3058dcf18ca39ec7b38e131d7237dc8e84c659e22373c7ba860b1fe632ec61b8c3918ca319c6318f611e4e36bc62980b51fe233ba7b3c72108963d9c7938f0d23393fc63d68b0f1c3238747f888b3125632ac7bc4e139c263c1c9014f119eea3fcc617906b1e2239ec7b78a2f16923a847c1900d047619647854f11990a44345f28f11234e3bcc7ba8ff3197603748fb835920d6342c7b08f83201a08ec32c917323d60ec443f85f919fe46228b9cee321f241646ab8d0b22e634e48c09123224a3ebc5bc850d16c604b437688891e4a432438b8be31c9934e60b390970dda3ebc7cb86d10e2e3c92788cf751fe632ec06e91f706b23b8c6418eab241e1e546758f83155e403411d86591e1639ec87c8d0b20b2355c67f8ce3172e21fc8914cff99760d6406e91f718a630dc61c906b0e5e329c70982d3104242d472e8e8719fe37a41d885050bf23ffc8c282e31f3e3de27bacff3197603748fb8359096a30dc61c906b221a3b8c63f8c8318f23e2c755920f19d63e0c806823b0cb23c2c73d90f91a1641646ab8f7518a6338c3978ca71c260b4c41090b51cba3a1c67f8e67190a3ac46f48fff05c63de46fa8f11228133fe67f8f0b1dc639ec87c9059155e355c39882731ce247648928d39045239446c685fd18e13c460d98da319c13fce7f98c831e223aac6758aaf1ee632ec9058ee3185212d406e8cf5240e38448ea8d0d23b62e248ee912321e63c028eaccbb240e314c70884b519ea037461b8c3923aa373c7f98f111cee348c2258c831d5633ac5578f671dc639ec87c8d0b20b23dec7ad823b201a484c1698e151c36373c90980d919ca3dc270dcce30de63c3405a8daf19dd480e6328c67016a480a5b5cb9719c53dc667f8c6518c636bc79885fd151e3a92903ccbb096a33d406e8c37185247546e78ff31e2239dc691844b19063aac6758a2f155e481c674906b24163b8c341860b11d2338c7b88f0b1a1a19648ed823b1f4e4034786918116d643cc82c8d5722462e3c74087431c35))) (q (q (ReplayFast.packedGroup 6 0xd745948b2723b635dc6cc86870e26313c7808e690f6a3b947b491d511f23c4c5b78db922623c9c5ca8d5f1c7239c479f90750ebe1f4c56c909f177a294c679907aa22b130c7df8f03187f00cc80d4fc793de3e3a85dcee51ea6301c01990baa263313c3438f011cba130c1ed87b50b22422401a8d12a1df313c8894ea796ce47726ffc16706de45645c04f698f6a3da45fe4ded971625dc6bdc4fb223941de7778d02a33f3bbc8cf8e77116e399a5fec7b51c3e3b948ea8f1320453f5e7e88fd70ce63b1273bceef1a053dce6148f731cee3a847c1900d1dde38e473890f71c022ff483b8f731cee3a847c1900d1af63bbc6f691db1c7239c487b8f3f1d5e2abc3ec8d011806393c7008e49167234445fe8dff1d8634026ffcc4f0d0e1c4c6ff8e6907b613ec5ca8e7920ea3c9c156892b14aa37043b0911d1a9a399283bc3591ccd41d609b85291f1d37b67b98e771d423e0c8068eef1c7239c487b8bfd1c020d741ac8e6696d73a1c7c34d7b98523dcc73b8ea11f0640347778e391ce243dc7008d7b18a6313c733835d23b535ee7b98e771d423e0c8068eef1c7239c487b8c1f17fa35c46cf8f3f1a02300c7278e011c922ce46988d111d5e1f646bd835d06b2399a6bdd1db1aee36644eb86870e2637fc73487b51c3e3b946af91d51e26415c655901706b22dbc7338db9172a40b45dc85f519c63e3c294916f1e4d46965e591a4a0df00ac7b24f3b89f63622757ceaf17963cea5fecf731cee3a847c1900d17fa32fc65e8eef1c7239c487b8d071d5633ac61482731f0640346018e4f21ee38047248d291a223bbc79f8c1f151e476c62786870ae222dc733888d0aaa33bc7b88b0f002e35246c98d8d19ca39a47328d1312ba170c6eb8fac97fb2ff47b98e771d423e0c8068eef1c7239c487b8d0720de30a47b98e771d423e0c8068c031c9e3bbc71c8e7121ee38047248d111e7e367c60f8d7b155e2a3c8ed8d77189e1a1c2b888b71cce22342aa8f7119de364c6c68b0f002e39a473291d51c3e25741148e55241e17f45b5506f9ee639dc7508f83201a3bbc71c8e7120de328464e8c9b185237b2613cb0f1c1a1eb48418fd7184e3f426bdcf2f17ae3aba6f6cf83201a300c72790f71c0239246888eef1b3e307c54791db1aee313c343857120a21ed42be88c523ca444c3f88d8d222d41be3ca8eaa97fb3b0c6804f1797163cbc4a0876d20d63e6c7258bb7176a111478b4d4f9a9e2ff27e5c62b19e1384e6e7816f0b223ae47098f0ca4332f445e6921897fb28247c0516da14a02ba8e4cca7098e3e1a794d00f174a3ca475691c89a0330bc6804f6999564142680cd01201a3e0c390844b1d1e3a5432c91c71ed241a47508f0b1cf64654624916d164e2ca46d7844b1d1e3a5432c8f0b1cf646548c68e71173a2e8458e900d1f063e147088b8b06ba3a946cc8c4f0d0e444c38983db1eb62ff46eb88bd135a39fc75b82f5146a417478290970a1243948c9857314de2f8c7868fcb1ca12ff63438c4f08963a3c74a86591e1639ec8ca8d9922263b9447c83db1e6e1ed4706904d1cba2ff48c68e7117a22e745a58ba1173e3e0c7c28e11151636e48378e11155e0bd45f18ded1ca234fc39f90031af63f32837cf0521ca351473f8dd11ce6138451a906f20ea41dc84b8be31bda3a9c59f8d5921de27dc8988ea2a2db0d647334c79882e31e48b64fcb8e7e4222753d0851d4e2ae444f8fcb21123f1c61f8cd7222935166b983051f9a2ae47628c391b0d39ce8018d4b1ada39cc65486c50066440a6bdcd731cfd37b6708916d223a39446e0873f1bda35ec7e6513b91f23f32790cec51f9d3d1634391129c2f3a5432c4f699a0240347c190691f0a3844390844b1d1e3a5432c88b7151e471c7338f69185e3a827b4cc530cb22f345e8918d1e1639c47528c490d0e22347b88d491b263da47ad505b8cc230744cb905a9d7f3b3475f51c7985e3a845a58f0b1cf637ca7b4c55518a6223460e866119de005c70f8b891ed238a420b8d8d1ca131266168c2b1c9234428f2c68718d547266398e729a2715c46898f03231537ce6f98e00a3af02ec7094cd39bae3834826900d1f06112c8778ec5120e39fc2f68e849e0b466480891ed990243f2834cc7f185e3a82680cb531a013dc660e85550e863dc46774c6b9b2631aa7bfc13f1c812de656f8b78a2f7382c7e04eaf99d6165421b8eab1d5e404c65c8cbf179e3b3279dc5951e7530165e08bc71a8d34067778d0098d731ac8ba4e61a22631ae1a88c70a403329c8284d0198523404681920118d6300c7278d031c9234444468c2f18fe3a8454791db0d0e0a3c6bb8e111712314c6948b1f1642307c6cf8c7f1a3a2ca42aa8e2319de1eb458780171c1a475470f91131caa36046c68ddf037200cc7328f4d196e43f48098e611a5231fc68e886f149234846028f3f1c7239c2730cdb9096a2f8c0b3907917122f8c46590c921fa404c65b8d570b8630147d68d211bae3baa635c0dd1cd1480645b8e66a39f10fc8e74f698d0e35dc60e8c530aaa19846778b0f002e081c70f8e231c5239546bf91d5037217f40198c87196e32f487e8df5202637c48788ecd0f2a2abc75c8123223d3bd67598f30a4231eec12385911b9530166ab895d1ef6170c557836f1196165467590c91d563eb4334811f0646343c8788bbb1ada) (ReplayFast.packedGroup 6 0x39dc7248d1106ba476c3898e691b322c9c5948daf167232f465f8d830fb22abc7618687189e38b485d83db058e3c9c73c81371b722e547c78db11d4e44746a68e650ec21cfc7ed8cd514a9360e7c1900d1dde36646018e4f1cee392468887131cd22e546b88b391a622c7c65e8cbf1b063b0c62790bb11f2421c6758d5f1b321d7c3e98ad92142456484f8bbf14a631fc5ec8cc119e640ea843cf2720ea3cfc71c8e709e4f3e0c8068c031c9e39246888cbd197e44c47934d8389f63cfc71c8e70998727bc0d38eb923d13ce662786870b1a47946c983db1c3e39e45838a5519a244628f6cdd723da3ce48c95143832a3ae2766cda9220d43964698cf0a3d347a475690e4a33f35948a64d2198523482722ce4521ed3bae3438eeaa3ff2ef48164be397122f8a690cd2123fe1c842258e8f1d2a19648e3919f06b2399a8cfcd01233e1c842258e8f1d2a47fc8348eef1a4219648e38ecd185e366462489d71aee40348348f85167234c417a872108963a845d08b9d1b3e35c460f87131eb61a1c6278d5f172a444c3da8e5d1dca3da48268e0d23aa130c47c8f1316de37dc8168bb9063a2c9c8f68d131a8a05bc73f8eb91d5a39ca766cecd0cb24634785835d1d493b366178ea09a4334846808f73233e1c842258e8f1d2a47fc8348ecd183a19648e38c491f0a450c62c828f19860a3c62c8db9183a09cc5e68bd122f203746fa8d9f187212d46948f5b1aae223434385551c463b7c7b88cef1b0636343d68b0f002e081c73c907f210e387c86091171caa38bc52a85fd037200cc6228e6d1f323a248c58ea9211243f46da90131f5a02748784cc39d42330c662888d0d0e3ca28f8cdb516f13ca62aa8f28a2871c842258e8f228619648c691791e162a3c7525143985e3a82766c659238e1c842258e671d9a30bc7504ecd9d1e22dc8bc506f9eba35648918e2120dd43d65c38d5512ee44728f6cb9d1742375c4d68eb71cfd3afe7288e709a433b0c6804fcf8c6e369c7e751ff9f0640348ff8d8506b23e0c80691ff1b0a39dc7338eef183e35c46cf8c031c9e39dc7248d11185e340459c8d31233e2abc3ec8db90e2630e47348d5f172a0d748ed8d7713ae366462786871e021ed41ed8ee51ed22ff48ea8f13188a2dbc81685f51f1e36c4753911d224235346f48e6522a21cfc6d48b791e993bae0c38c4f21120f6c78051ff9f06403473b919f1ee622dc73391ff01ba3e0c8068e691aae155473b8eef18a6300c7278e491a22198460d888d19de005c70f8b0f1c1a1eb4843907f1cf234a46cf8c7f1a3a09cc6dc8c39186a12d454791db0d0e3b7c7828e55222e17f40dc803314aa3a2482a8e6d211236d47d68dd7023e3bac69051ff9f06403473b8eef233e22dc7338aaf01ba47fc73450779b7a35548ec519fa33e0d6483b900d1f061c842258e8f1d2a19648e38c49233e3afc8068f831f0a196406e91791e1630e425a855523d93afe6178ea0a3db2f445e6919923da2f4c75f900f21d643d47668cab111a314c8c68c1d0cc233bc00b82071c2a387c8608a8f1d4a1a1c7118e291caa360c2fe8f9922853cd67248d109e5333bc61fc0171c2a387c72a81b9187d3afe8cc91ed17a62f445e6900f18f632e475f5077a33e0d6483b4c059942327404d4efb9942327423c5077a0ee3612717c88d18a630746bb828f0d0e0a642be8e7920a21eb44ed8ceea0ef467c6018e4f20ee39246888eef1c5e22346298d9f183a3bec76f8a8f23b53bee8cf8eef01ba39a46ab8d5f096a30e46dc90771c5e34a463f8d1d1806393c7248d111a622c7c6758d011df62eac6028f29228e3cd45cb8b8f23e23ae279acd5f167234c48188bb91d722a3c8f84efb9df634748078f73233e34046ab8a8f23b643ac147888d18a6307479a8b97236e1a1c1478c53183a347467590fd1d721cbc71285fd1ca946de71b8f191e5e32ac2aa8cef1c4a2c3c1038e29236243046c18f9922a13bee79f8e391ce13b7e64e8ca11aee1a1c8ea857d08f147c68ed8e378d0e0a3c4468c53183a1cbc71b8e271c4a1eb472a82c51e993cd668e900f21d60a3c6af888d167234c458f8f3523e23b7c77d912302ce46dc6ff4f359abe314c59c8d31163e33ac33490e51e6a3ab477e8e211bfe2ee45de8eb91c6e343a8f8cd5f167234c458f8e210da20ec484b8dff0dda17d48f84efba1ea3bf46d98de910fe141478c8efb044237aa76fcd5f167234c458f8cb721fa404c7668edf177e401e6ff91229e6b439479a91cc9c5f3b0c6804edf876217e47664e5b97721a0c7ce4e259c3e005c695c88d19dd3cd663e8e88a3d331ec7444b579e264152782c1a91b1a39828ffcf7b1c8a3cfa7a8c1451ea1467e8cf900d1f0641a47c28d010e42112c7478e950cb2471c73391ff233245c478291ed189222dc60f86591e1646345a58e7b1d6a341c6b88d9f17a62e745d08b9f16ae2ce46988f831f0a403c0c3835d1d4a1c4c6bb8d990d0e313c7ad8a8b1c5a357c5ca90e50f6a39747728f6913de15cc8268e0d23aa0d5c47c8b6f21d62ca459391e9146a417484f85091e6947a67398e7f135a35128ffd19f201a3e0c6178ea09e6b2ee47ca8f191bd23fc279ccf39111145de1d885f91e4941ee27889f71f55467e6178c031c9e41dc7248eef18fe3a84733919f1a022ce46988d1119d6367c6b88c1f1b5e)) (q (ReplayFast.packedGroup 6 0x35545c78e5f119636e4710522d990231f4755522b902e15c447f8c5b1fe248a67198e54a44f2f347ba8ceb1c2548965ce8ba30af1488e6178cdb979a2f447b2521f898e2b7c8594e639bae259460483051c7934ae3308d2aa39b412c70e8c9f11653f5e4c482ff1fad478e8f18c7b18fa3f248e68ba519c2461c7094d0b860a342a7e4d0ff18fa31ec6398e6f1eb237dc634510198a231ec63e84c720ae32940ca8ff89a6b0d7473351a195be0d1c85e4b5b9712370c5ad513193ae44c276acdc31bc63b52906c8ff18ae4832765cecb179a46826f5cdb31bc637aa84dcc550746426a8d6cb950bf246b263ccb8918f145965e39164a27b34d489e51679682459a8aacbc722a945865e39160a2932f1c8a4515b9682456a90bcc25229d327e64f8c191b95349e5e28ba11a4d338e8f18ce321d13aae8f18eab21d1474e671866898d33aac3344eff9e163bfa705cc531c153cf66db8f3c9eff1fd47bf4e2f9c5e384276fcc4f1dbd402662e90089d1b01ec7464ea99b4a3aa28e4cc5523913dc662c8f70a0eb2cd483a4f118de63c427b0cb8d1ec1477e62791e49fe3316c7f84fe9989e3fa28d4cbb7235138a662c8e2896e72e245b94d6b897635aa67bccf70f2931ae62b8c6a9f171fd47c5517d9b8645f28bacc5722e933567f9871b10f632f465f8cd5188e328c1718ffb0c56269482a8e9123bd33567f98d9d0e3621ec65e8cbf191633547a68c5518d1477e3068f6299ab21ec12581e51ffa33547b14c8b90f62a5c3068ffd1cb23d8a736d1a51cda3d6263bd0ff18ee31f464550d9a1fe31d463d8c8a9d3346943348e991df237e463d8eaaa3c73c8c87fcff31a4131b62fe91f89c8f35640d98e469d030c640c590f3a0b230a487951c1989e36348e04f499ab2447a8fccabd198947fe69991fe9f07069c7cd4ce7994e05bc6784b2d96622cb481651fd9d6221ec3fa91fca3872ef48e14f7f9b4632948714b5b9cbe232c0b68d5f16b63dfc88f4c2f985e2e946738e991df231ec8fc8f829ef330bc6738f831e3a3de46754e13985e3e0a756ce131d593da66178f6897fb30bc5fe4e9b985e2d2c18c8e9aa1f730bc3908e9b21f6439a7accc2f1eb13ae675c8eaca333466475650f39e9243ca674cce91d01331e6178cc6a03f30bc80f5023985e408a810cc2f20414236617908ca0af30bc82b51a5985e339a779cef31d59450e7568ceb22863cba67bccf7032a027c8d24f4f97962f3c8c24ed992ba37ca901cb0b2405441e3629106a21736b488550e5994e43925bfc7b5221d481646990e6990b2edc642521b854a44628e1cd6506920fac8a54d4f970e353a78ccf191f6531a66d28ca321c5343e44886951ec538961f58d2f0a7635b478d51b79c1233ba705c661111a3efc7058cee998b366488752159a5e004c6b38965242943c66cd8f52a0271a3c2228f92991f37f46478fb2a1fb0acc7214ea98b4a36747d9515d83164572744cc53051e1a1c72a51af976a35948d74e7d970e0d246a74ee79b4a1f2488587b31f65446e628911aa15742ac7738d879d8a361a68ece011a0239c487b4f8399ce3aac3344c01968e43dc70080dd18012f968738c7d1df13e166018e4f1a2239247778d02a21b2e9488690691a413ab621b8ead18f63e145f28d2121d23c8a756cf8517ca34847568f229e9333a47a44f859f0a3e0c8068d1d18ff39f463f4f99995231d460f8c2d209638743dd82470d56372a6a2cc4518a2479470f8b071b2635dc60f8c2f18c23da4661911a9ce731846288d77183e475470e904b185a30e490851ed99ae3b6a661cc611b2631448f28ee51aee3c4c60f87b523aa39743438c2f188a32a47b4905503b2333c66151e9916e399a8b8d0790ebd3c6688385ce969f442406c520d868e15c463581b92419384e3af90730fb233ac2c88e1306223c32661c1b9068e40727b9ce8f151e3a5432c8ebb20b20d7473351cd974a4732680ce391d2a3d6a70bce171a0143ae607900f9f8a272c7df4d019d6a3c2c73d50699eda439c736cc731df147ce5df91f29e4f40b41188f8099eb16547f78f55196a33d28e3cf551ace37c47f784bb18c935ae6b58c649edf182c5178de919763dd47d78f6f1be148765cb8e21243a448a750cdd7023e3a125b9cd4d16e53f8e7658fe29b0721ec7974cc19ab23884891802b1e4934866148d211982360c750872108963a3c74a8659238e3c9c8bc8e6d0e42112c7478d211982360c7508e9520d219648e38f0b18923bbc7939179231a0d7475287131eb62e546af8d99164e2ca46d7900d1a022ce46988cbf1f0a403c8758cbd1bee2f4c5ce8ba11ee62a2c6618ec31a01330e8ed8687189e330c78090bb1cba23e417f8989169e3c6475c91711d5a47a417a91ed1ce6351473f4e6d86b2399a679ccbd197e0b8c7c3890b102e415263ccd4d18f12d3e5a78bb9231e0e442199159213d3c9e6d78d830e42112c7478d2119823a8474a8659238e3c2c624918d197a32fc45b8a8f1cce3a9460d8c59111a3c9a6c1cc291b05476e653816f0bfa316c6038e5d06ae3fc46688f86a10f38e46844e459c8a341a6c1cf83201a3bbc73b8d831cce306c6018e4f1c9234448438c53111a36bc6908cbd197e2a3c79391daa10f0d646c251dd84524772793c6871e51360e6908f83201a340445b8d851f0640347778c031c9e) (ReplayFast.packedGroup 6 0x23bc68390f71d4a3fa48e08f0ea1b736e487f8ff302e233ac91e8595247648b48aa8e5f1196391c7aa9199245e384c2258e8f1d2a19647858b53238e3dec8a48e7b21b63b0475c8b5d18d226f48bb90e71bd22f647978da321f201cc5bd90ff02e233ac91d922d22aa2f6479790db1d823ae4652922f18d226f48cc917721ce37a42ca8e5f1196391c7aa8da30b9e0c548a84b7b9f660d9482c8b7b096a399a5bdcca5196e341c5bd90f7062a362475291a71b9e316c7e550db971245540988e5f119636e4890515582e233ac91d91991cbe232c4de8f2522aa436c5ef8b53238e36e48fa50dba2aa2e240b88ceb247646644de8f25245a397c46590db16a6471c4bb8cc1208236e487f8ff302e2428c5ae8ceb247648b477e8e5f119646644de915516a6471c91e9233245e384c2258e8f1d2a196478591491cf643e463491f522ee439c7af8ff321fe05c49178ceb18d226f491d9199238e397c465915523ea45dc8738b8912ee4474851922d1dfa48f49198e1308963a3c74a86591e1632f45bd83651d563fcc5ae887b19d646649178e1308963a3c74a8659247648b42ca860d152e3d8c3d98ee51cae2d646238ffb10963bfc87b8e011d513d7e7af8ff321fe05c49178ceb18d226f491d91991cbe232c8aa91f522ee439c5c48977223a428c5ae922d1dfa21ec709844b1d1e3a5432c80730b2a0d9479982e31d5618347b187b31dca395c77f8ffb21ee373c4258e011b12399a7afd0591a0e43dc6248ea518b6301c72e83571ebd410675c8ec1176e410291bce011ccd3aa65998e6696f73fcc73d90f920b2341c87b8b3318923a9471b8e6696bb48bc675849f1d553afe75f90f696b331547fc4cc19a7e2f6c88f50a3a2aa2e240b88ceb247646644de8f25245a397c4658595214605b46af8cf51eaa2dcc6ac8d631982456c88f8b5f238e2d645ae906516f641128e3c17123322c7c4de8b2120f1455687f923302e233ac91d9199137a3c949169231245e384c2258c69163e397c2ca90a31abe38448a38bbf22aa40348e390ff02e233ac91d9199137a48bc6348ea9246e45dc29f90e6a46f05c4675923b233226f47928e1122aa4034754922f1c26112c8518d6b0c6e39fa8e3ccf51eaa471c6ac8d631cfe48dc63290e71bb221dc04b8d431fc2161c8a690349fc343fc0b88ceb233248bc709844b201a39fc63490e71a8610fc86d89c100c63f844df83051baa1bdc8558fbb134a377c7738e6f195236b468286c102823b72773cddf02e233ac91d922d1cbe34cc4c890311d722e0c6538f6719e1350e21f817119d648bc91d922d21b627048518e5f1fb23aac81a8ddf132234cc75c903102de0c146538f67170633c44d28ce5215614847de4ea99fe605c467591991c2248bc709844b1d1e3a5432c8f0b167205c4675923b233226f47928e11177e397c58f914702da357c7548b831a623902754cff302e233ac91e9233229248ec9168efd197a48bc7548d431d72329c43d822105c63fe41ab862b134a39747488fe91f66369482a4d43a1fe4554806817119d648ec8cc89bd1e4a38445df8e5f163e451c9168efd245e31a4709844b214605b46af8b971d8239046b58d431a6639fc91b8e6f21ce2ba41928ee69d5305c4675923b233226f47928e11177e397c58f9147246648f40b68d5f1d4a43dc6838ea91d722e5c6988e409d5343fc708817119d648ec8cc89bd1e4a48b477e922f18d2329c43d82e31d5239bc6b48eab246e481491a4ea98b4a3aa472c8ff8a29336746cd8b3d9a0e2d0675290f6a2ab3fcc0b88ceb247646644de8f251c222efc72f8b1f228e48cc6af8eef1a0639146988b3920622e541ac8e66a46743fc0b88ceb247646644de8f25245e31a491991551ad247ec737515596a605c458f91991cbe232c86d91551ef62d028aad0ff02e233ac72f88cb1aae48ec9168e031d7246644de8f251dfa48bc6348b1f02da357c708923721ce455488e912516ea33d459e90791a5205b459e88d302e233ac653922f21b641948a485c31a5a436c3488dd71a523eb2696d2351d5548ce0b88b1f2332436c4ae8a4d16832c848134b3d967a2d0483251559abe05b46ab915502e22c7c8cc90db137a2d048a4822920f145566988d2920c948de5df817119d648ec91690a323d61c5c8225235893e322a647c29d1b4636741b28c8ea3f748bc6758c731d5548be675923b245a32e465f8f2ea47b05c4675923b247a43fc917817119d61654918922d1dfa32fc63491fb21ce48d475c923722aa3fbc755849f246545560b88ceb245a48bc91885951be246645908b1f1aaa2e3c5b68e5f1196436c0b68d5f223e2dcc4bb9155204e34b48328be116b548f658f8b8f16da05c472f9199137a357c7089147167240c45df8f251aaa2e3c72f88cb1b72388291dd0ff174a48e686c8d7d98d235f475552339552335291ac171245e48c42ca8ceb245a37c48518ec1246a40d28fdcb21163e35545c781712332436c8fd83190526409a91bc17123322c8458f90db246e3fcc0b8922f24621654675922d1be23bf465f92331d5648d47f7849f2332384c2258e8f1d2a19647858e7b21f2397c465835d1ef641646248e67068e14fc5548c1b1c1548de5a99026a46b2eec5908b1f1aaa2db40b8919916b548ce8519034a45b48b47795231996a32dc77e8ef2a45f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ac7658db51bbe42bc9214cf39d262b347468eaaa0c73fcc2b98d0506ba2ccc5a9917119d648ec91691eb1c222e246148b211f96112c7478e950cb23c2c58f91991e7e418c75285510d0e3f8478091211c3e27ec9218f8ea3e3399c62985551a5641b400b8ce50f5a38647e5844b0aaa3414330888d19d648ec91691eb1c222e248068b21163e48bc8cc8d291aae062c8ae816706de232c84b907120e641e486f90c921ae44cc4bb91f11fe6081c7438b0f0aaa314c7088ceb247648b465390ab19e6377c6968efca3e33ae47888f0d028a47c48068fcb0896384458f9071226641cc7888f0d19d648ec91691991bbe34b477e8f2512562edc7f68f931bb622bc2ce8cdf205547c67df8dd71f5a47c47554cdf92623a4a920c76d1b113b2e46590d71ab23f646b28e96a0db380468383591ccd41762a8905d02ce41b445d8ecaa2e333ac91d922d23d62c847088b1f23321f4c8b8909722b547ee8fd90ff1fe633ac614923b1c7239c479f8d031f96112c60f900d1a0a38449178c69245a2c7c8cc85951d5639bc63e834715be4904681835d1cce0d645478e44a483421c6278fe10ae2395472e8e1f247e399c5c58b332482391454590e719be490c6c4875f0fa641c484c91331d5a4454851871b1d723d545da919d1dba3e6a921cceb1b9e1db48518eb8a483340c45b8e66a47f3fcc6828571189e48bc4468f28a37f313c4eb91be9c1338247444b5b8ae2395276ac1311da93afe7f98fcb08963a3c74a86591aae353475f8d069d9b32ac3628ecc9eff05bc65382e31f0d2cde7088b891abe04fc0d78f931a622c8458f91990db6293c83c8b371c81360e675923b1b0648b28a2d1451fb133567f98b5d19d648ec7e5844b1d1e3a5432c8f0b245a341c8a4871b19aa3dfc7974ee18a7e3b825f0c16f19d648bc72b91c91d5534b6675923b245a165474b8e591eaa2d7475c8445176a167c7c94e59813a27f46b28fd8a40b33ac91d922d0dc619bc7975107995236948835103a45e33ac4ff8eaa9e833144171911b1e823fe2612cc21184a414a85ace5d203942e685c90b5048e1eec3558c9e9bab05bc8e44d059fe63f2c2258e8f1d2a19647858d051e1e37543da8c2d1856413a6d6cca91b5a440a76ec9911d2d3416547835d1fe63f2c2258e8f1d2a19647858e7b21f2402c6168c2b1a222fb41ac8d1ea29b429c8a64ee78a463a5a855c2071d0e1554675922f23923aaa76acbb51da937567f08c4f1baa27c46d78e549bab33ac9178eaaa0833fcc8205035a1ee38046244fe1a45e33ac6a1c1b91d553aa61628eaa9ebf43fc9178ceb18d248ec9168de923d633d476090e71d72315465388d316ba33c2919cd1f1a21456e18c91f4a0cb456c83250b1a2ae1f5a884cceb247648b42ca8ddf16ba3d547ec91459aca3a5a8e3cf9b176a3a5a851c9a5245e33ac8e48eaaa08330b461590929fbb2dcc7284d838fea360a8a1cde319d648ec916809f2285337e4398f2c9f9748bc7e54c31869231da619cff3186630c466f8f37196632bc1d083a9084a3f725efcc7d1902338a736cd7d1cd948e691c90fe9afb43fc86c8df71af93a5e87f90d919d647ec6348e6e97a73fcc5e98ba51e1639b474b4fcb99d64664709520fa1ee380468388b71ccd3c3e75290f71c0231225f6d05918912d1e5a391549d2f3a5c32c4ef38f2a48ec77951a3a34643fa8bbcdf716f63d6266eccdd21fd2cee7f98e949bef1e545e68bd11bee32dc65e8f6496f71e5477c91a51bee32dc65e9222a47b3ae48e98df723492cc65e78bd9213f33ac797922c9a7b44845fb8e111abe34f4557836f19d62c7c86f8eb917723e744b08d311bfd34f65fb850d1abe388469e909f16a62f447088b3116723842598cb31177240b4596915f16424092598d0ff17a2384475c8bc923a6338c6398e6f23fe2cc48af8b212049427e69e8bd11c2233ac58f8eb917722d4c5908b51204e4094333916b1f3a258484f4e0396422c7c5e883190526409286dceb91792474a8aacdf31891451e708887716063e525e4cbcf179232e46408df8a063451c8184e5f9abe05c40b68e5f19d6232c91d922d163e455486d8e11228e36e47018ff321fe36e40b88ceb247648b48aa8bd91e5e32ac8cc922f1c26112c7478e950cb23c2c91e8c691cbe232c4de8b7b167637a48bb8cf517da439c6d184f51e1e234c8a8920f0c563f2a59dc17119d648ec9168595167643fc5bd8db921b638448aa8171245e33ac6348e5f11962f7c87390411a92428c7f9817119d648ec9168bd91e5e1fd46d18cab196e48bc5c191c708e619947c591450c56173c8848ff91f6a324c85851c7970605c4675923b245a2f6479787f51b46397c4448cf11efe18ac6eb91511bb247145a991c6a14744842868b53238d41068aa8db91cbe232c892850d16a6471a59dcf551b72455472f88cb1ab244942868b53238d380e75c8b971d822ee470191211a7a14347208b3b238d2fee78583570c5639745fd8e711d4a33068e08e5097bf3fcc0b88ceb247648b48aa8bd91e5e1fd45bd8db9195646649178e1308963a3c74a86591e1648f472f88cb09ea3c3c4698f8b1aae18ac8918fcb970633c25bdcdb902e233ac91d922d22aa397c465859516ba33d47aa8d59224a14345a991c69e1f45246d18cab053a13d48d387b511fa173c7da8fb306ca) (ReplayFast.packedGroup 6 0x479472e84c318c235dc60f87b523aa3b946c98eaf04e63eb46eb8d21175239cc61a8d449ce739cc4e58f03186a2d5a690cc5123ca387c58387b51c1a41346c98d77183e30ac6308e111a42374461a8d449ba3414473985970d8a0c147a38dd118723a847b650e998a2479470f8b071dca39743da86871b2635dc60f8c611c22348479190e9186a3512874d0511ce61dd42cb86c5060a446461a905321d2332489f83470372115480e4f1398a2479470f8b0707b6421470c8c611aee307c3da91d51c3a412c77285710d0e364c6168e111ca2394c7a39119186a30e47898cc320a248443ba83af13961b1431490551b960d1c0dc8b791fda422c4cb91eca14b464482c8e6717162ccc43990a51bd2450c9028eb91eaa1db476e91bd1b114296682800d183e1a1c8fd8d931aee31446308e112236446461a85971ed236bc8894f5f9d4a43dc7008d1723f603748f451bd98ce471a8f8c82923f530068fd8e391ce23cfc60088b71a2e47ee7f98d051c2233ac91d922d23f63bbc7348b8923e246f41ae8cf5210e440c8da8e5d06ae3d7a8f8cb271fe647ec73b8e671dde38e473890f723e2421c547906ca3e343fc675922f18d247c47f991fb1a0a0d646c2828f19d648ec60e888d18a648b42ca90a5013a3d548d88e1f002e155467750a59fe647ec7348ceb247648b48f58c291dde38e47388f3f1c2234141ac8d851ef6429405788cb219225746ab828f183a22346298fad0b862d947328faf1b1a373c8db8e28a3e312d48734f67a42e414a8fdcff31f96112c7478e95201a47ec7ad8f671fe638445c48fcb08963a3c8068c291a0a33ac91d922d163e48bc2ca91eb23e243dc70b831923ea059c1b7907120e6437c8998f111fe643fc675923b245a47ac7088fcb08963a3c61491f11c2e0c648fa88cb21ae43dc60f900d1a0a3a5432c922f18d216540b78ca7217233ac91d8fcb089648b42ca8471149237c473f8d2f1652417285cd0b91f96112c653816f18aa307c806922f19d631a491d922d17ae3cbc17190a321fe329c0b78c551a5e41746e282030f7639bc410890b16d5428e73f83050f7620847438f7f102e3aaa85ccdf1217239fc8518ff3194e3154675923b245a47ac7e5844b1d1e3a5432c859505a6208472e8e871dfe2d749178ceb12ca44248e48eaa96bb3d545ae8d8319e1428e3dd86c51d5639bc1a388171ada4724851921f0c56387c6f28f8b1dfe45c47aa4f119d723c4478681451e4a2f5c5db8f2f1cbe418c1b78bb71c222e246af8d3106822c945c050639f263b747aa8eab0c1a418a792cceb247648b48f58e11063247d41b790df214a059c4bb8b8923323c943688445209237949208ddf1f262ed474b52419a0a05149178ceb20c63aaa7b3d0ff245e33ac63490e71ece3d0c87f8ceb245e31a48738f67169e3ae46ef8e1117122d4c91d922d0b2a3d5467a8d59248231cc7378bb51daa48c459b859519d648ec9168f551aca33d41b785511d96466c7c8905f127644ba59bd11f12ee2cda920cceb245e3aaa7a1c6951d552d3e9178ceb102e3aaa7b3d0ff137e21bc6af8c1f1a0a34c47088fcb089648bc6758c69247648b42ca8f67137e21bc7088b89183e30a45a98d0519d648ec916922f0b2a2d3c7a190f71e7e38044bb924119d62d4c60f886f1e8643dc7008c291e7e48ec9168ec1137e38445c48d051f96112c91785951bc211143e68efd1e1a3aac79982ad028a267c56f8fed034a0ac471d8e152166191c6958a71199e18347fa8e6715163d546eb84fb1d7e3b747659122a48349047aa853f1516341c45b8e671c160d1c7554f679d7231546538f6717c2428c678876f0c56092c8258e1d1c321eec31486c5060a327c7558e6f1cfe0ab40a286ad243e34bc6b68fed19ae10b47978efd234e3d5489c8d591c8e36fc0b390650aa13d0e7f989bf169e33ac91d922d1d8234147088fcb08963a3c74a8659245e16547388f431fe639c4675923b245a3b047088b891abe34146988b211f96112c7478e950cb23c2c73d8b1f233204fc098841712ee3bf472890791be62cdc65e83a9205e3b9c5998ea5247e399a7a1cf431bc211143e68efd1e1a3aac1568145133e2b7c7f682b11c7642cc3238a71199e18347fa8e511eaa375c5b98edd1d953d0e7f98ceb247648b47608e1117123f2c2258e8f1d2a1964785859524823d547a18d05236a39746794f439d4a35547738f42969f43fc9178ceb18d248ec9168595170a2edc5da8df1169e39ba679c4c3137e48bc675853f1e063aaa920cceb247648b47608d591dba3d0e88f8f431f25397e7f98e111712397c7e5844b1d1e3a5432c8f0b1bbe3f847c98ea5057635547c04b4f8d8a36a45a787baa0c73fcc87f8d0519d648ec7e5844b1d1e3a5432c8f0b245e31a4916859518e62b7c2df8e6f203a2ed472e8f931dce3b7475291b51ea945c64b28fa0a173307c6ba83051b5642e47eb51f1983e40345a98d051c0247c47f98b5322e230a47088ceb1f96112c7478e950cb23c2c599857306ba22dc8318c4f18aa3a9475c92411e7d418e2b98d0506ba2ccc5a991711c2233ac91d922d245e165468390631b12373c3b68eb919aa3d546798adf1d5533ce6828fcb089629bc7868145055a33ac3b68eb9194e061c9178cf319d648ec91691eb1c2215cc8fa9097029625dc68284f10eee)) (q (ReplayFast.packedGroup 6 0x18dc73f8b291e3d2ffe1528bfe9f8b1c6c6d78fc51c2244246ce8c4916ba0d647338b33174a39b42258e491ae2403474b86bb0fb22f0c5e28a8b1f9a41a46dc8c390e2636d439f8c0d15723a4c7908ba51d2e0bd45e28bc113ee2ca478f4f219cfe369c79087b521de41747968d351b1213c46848ea3037a3f725aecdaf16d63f148848c4911f23b948da8eb3174a39b42258e491c22403474b87d9151641a46dc871306b241747338f2d166636246e78a6f1f7e05147864fc59c9244246248daf1ae236748068ba51cda112c7e28b6b16b93f167e68c391516303c55c9069200639fc6d38f2106d22dac1828fc496bb0e7c85f819b11f239246b88d9d201a2e94736844b151641a48018e7f1b4e29248858f2116ba3f52884ce0121ee39c45e98e7b1be636745d28e6d08963a3c85286591d2e2abc6988db90e26347482e8d5f20e646046a68e512212380487b8ba51cda112c389905d151641a4724900d200639fc8828fd0a21338448e091f51dca39746f487b3217141765e98ba51cda112c7478e711d4a41746804b5d8a2633725b5c77d0d2a3372851d069200639fa82ecb6d174a3a5c6af8d55230142e65d58ba521b23ecc7b18da3027240827eecba51cda112c74790a50cb23a5c5578fdd1a01441677287b30f6a41cc6bb8d9d17562e9486c8da71ae63ecc7ea8ffd20ae36846668f6706723c827e8cda720e636745d58ba521b23fa466e8ca9221602147e891050f661b547fe908c9e232cd44398fc6a42718341928f62a0e727fc5748cdca0072e9474b82f5178a2f04009853b200544ce63c8e509c93300c7278eef1a06392468891331cd234c45d28e971abe46046ab8e451a9a399439f8d55210e275c839871b189e484c77288f91ae23f32899d1331dde38e473890f71a06341c06e88b71ccd3d965d58ef3179e2f2c371866f1ec944ce7778e391ce22f92839cba51d2e35246cb91811abe39a270bcba521b2338c8e98c731cdd46de5c28ca7205a2e5c75c4e29a3ca2abc7bd51e99df2469260bcc1718264142864c90b19e132066408c7d1c7f39b45bdcb7b1d5534566978d149833306460a8e3ea46f43dc25a92369eb31a543be917719ba48b47558cb9197e488c66d8f589a9f3c2c8f281711ce23a946a78e5097c747945578be29af735341148d7a98cb1c4c73450ab983e43dc7008c490e5e22348558daf19dd39362869124a1572d3c855503f9dca003488c5043a3e21c5c5df8d611a5234c45908b1f2332410c81f8e4d18ca43248f48fad16a6170c81251bd9ac647c45df8b210e2e2b9c04e903f23d23e5a6e5d22f19d63aa28a7c0851b593c1e5df8f069c0f364c88d8e071fd13296652914ea42302747d04cc39cae450289fc3471c1539666ae8e591d2d3a865548e571d662d6464a8fbea29b3d8c3068eaa96af34cc5dc8b8d1f362d5c20089292299342e7598d0a9ba33c5480e4b57971a2ee41a08f929a8b3f2c2258e8f01ba340473890f720d939ce74f8fe69ffb3ecc6678fd4a1533f2c2258e8f214a19647858e7b21f241648544ffb9ff6311c7fe4d219f96112c74790a50cb23c2c73d90f917d93cbe675923b245a0c9414e8f2ea15312d47334c6598ca45948544eaf9b363fa2874cd9722353c868268e0d1e41453e72e83571e25404e5c690129e270b1462d84c71ff140d67e5844b1d1e340481a4be79fb22f9c7d151458d1e45128abcd6507d6455a8f4cb1f233204648f451e59d8647c28f4c09320f130063d98ee5245e33ac8788eaa9e8748bc6758f4297cb36dc68b50ff97ca43fa61fcff3187d3ca67f98f289f0b3fcc7c25069a0d243fa68ecff31a3934067f98d009ee73fcc7b94e379fe638da73bcff31ced42ee7f990baa22b3fcc88a4d859fe636126f7cff31bdd3db67b690fea1273fcc84950ad9fe642b2873d0e721fd42967f98e94a0373fcc80d4f4d9fe63d3282acff320a9321e7f98c86a02b3fcc80a4e6f9cde43fa6b7cff31add471e7f9904e9ddf3fcc7774e699fe639a27e8cd73221602144c48fd096832ce45948e411a8245a281ace71206930f665591509a0b38e48fdce711e5947c68f880dd23f53d7e44686611bd547c68f8871323f547c67f991f11f96112c7478e950cb23c2c73d90f91ebe2a3c8f84f5fa0b234d28f8cff323f647c47e5844b1d1e364c7af8b551d2a19647858ea51e5947c67f991f1001a3b947af8b5523f631446828fcb08963a3c74a86591e1636bc7a28ea51e5947c687f8ff3245e33ac63491f121ce47ec7af819f16aa314491d8fcb08963a3c74a86591e1648b42ca8157223230f46f49143240a3ae47aa8edd168238445c68b21163e46643b691c70db62d4c83c4b419cce38046d78b4123f634142438ceb245e1a1c8ba83db16f23aaa8f8d1fb1ebe067c6288f47001a3b948f88d050a72477c7f98fcb08963a3c74a86591e163a9487b8e011a0e22dc73351f1a3f618b47afcff323f63f2c2258e8f1d2a19647858f5f23f631446828d930d0e47c47728daf222547c67f990ff1f96112c74791fb1c2233ac91d8e950cb23c2c73d90f9245e31a4916859501ba1c4c8f890e7214a3fcc7e5844b1d1e300477791fb01ba3a5432c8f0b1cf647a47008df321ee39c46158c2d1d1e3a5432c8ebb201631446948b21116e3ddc68891e50f6a3c4c6df8d510b86453c8748db918a2) (ReplayFast.packedGroup 6 0x47da6fccbab1bf13c26784922c9be337c49164ba797562e9a5eacbab17a940e65d590389d632eac7584efd9dfa48b28b3cbab22cd40de5d59036974b2eac81d50679756419a8c2d18524593d567aa922c99c32eac67051419b4632ac27a91409b1719bc6289118a437362c90d51719ace45c27a7cd59172a448a8e2c6d1238a23a47d74fc5983e4142661ccc31ff13bce8748d97160e3a447fe51e39a1a39ec6f95187a45a461c8f18ef923493d4e87b8e011ea6341a724cd7718ae405a70bcbab1d312f0e9168b391a622c7c55785951be22efc6ff5181989e3c12916cbab0f2a48b279ad0fb1d25427e84f8bab97562a3c79a4bab975646045e18e171c923bcc7e28f4f174a39b42258e8f214a19645e98e7b1d2e09cc8868e711d4a364c8348bc31c2e2f1c8c08d9318ba3b946038deea0d3003406e8e671b7220a479a8df320d23574694809d1f5a170c91d8e50a21b460472490f71c0203747334bc397864434414918097873f145d58ef3191a2f0c79ace4923022f4c73d90f91e6a416406e8e6697872eac7798fc51e9e2e9474b83dd17862f046ae92109e6b1c4c8c04e499c921c4c8c04fc7966a3f1a727c5991d25300e6018e4f1cee3cd291dd18124762eac67b921a9c93392445b8fd09c932e948c0882920d236e47248b5d201a2ccc5d58bd31cf639b42258e970fb248ec45b835d2322345c7528d9318ae41746038e5d06ae3bac1ae8bab17a6460445b8d171d4a315c6c98e4916ba2e94736844b20ba301c72e87b521b242ec593882920d230e461a900d200639fc18286871fae36b46d58cdd20ae0d1c70381d9199e4072775ce111b121db45378e171e1a33dc84d4b5d916e3612724c71323032c9c5d58ef3174a39b42258e8f214a46047ad8fc51e9e39246a98e651aba39146808d5b1a1234747388e69201a3a5c3ec8b5d1e5a1cfc6dc83591516399c8348b331dd62e94736844b1d1e42948c08f5b17563bcc7e28f4f1c9235747228d011a9235c46a98e6516ba1cfc6ad8d0913ae06a48398f011dca23e454590691f9a39a48068e9705ea48544d68e7e9dd738446c48a6f1dd63c32724cba51cda112c74791811a0242947ad8e49179e36dc5d28e491cda112c74791811a0239c487b906d06ba2f125e7ce4520ba2a3c6844bc59a1241760dc803319b939265d28e6d08963a3c85291811eb63924722905d1c2e3a5c734900d05ea2f145e08bcf1bae26b473f8b291e3d2f3e0b7918116ba2e94736844b1d1e34046b88d1d20e62f3c0c38ba521b22eac6cc91f92176397447c9115181e3f325e7cd0906b234d2724cba51cda112c74791811a0239246de905d1c2e2e94736844b1d1e2f3c5e58bab1de646046808e711a3a3a5c7968b5d214a3d6c8398fc51e9e0f741398bc31782372491b8fa31f423c846f488b721aa399c4f284d51fca328c08c83571f5a39742e18f051cc93c866ef81b69c932a3c684505d974a39b42258e8f17563bcc8c08e97214a3d6c7e28f4f07ba2f0c5e0905d174a2eac77991811f8a3d3c5e18e9707ba2f045ae8e491f463eec4758a8b2219417672292371f460ecc7d0523797563bcc7e28f4f013a44345d28e6d08963a3c8c08d011ce222dc91b4e499ae24604734900d174a39b42258e8f17563bcc68090731f8a3d3c74b83dd21b22f0c5e080c5076634247d089d71b32375c85d88f91f9a2a2c55c90690eee3a4a651ccf11ff6328c2638cdca303357c5d58ef31f8a3d3c6ac8ba51d2e34c45939180978f0b141da8cdca0e741cc5d58ef31f8a3d3c6ac8d5f174a3a5c6988b27230141ce5d28e6d08963a3c6808d1d20e6314c69a5073989e34225afcb5f22453f165938fc496bf2d7c88f4b6b985a3d967bb8d109f8b30a47e28f6516d6366c8394b6b9eca2dac5e38d31174a39b42258e8f1c9241747908d1d1f12442282ece491eca2dac5e38fc51a0e43dc8da905c9f13301c62c8f53916e399a724cfc5178e3d947248ee51ea604ec7d8888d22121a1c7b851099eca3f148394f5397562e9486c8325053a407a724ce491f8a2f1c7b2907316d62eac7798bcf1796368c6d28df119ba37d447f8f530c1a2f1c72e8347221139265b58bab174a436472487b51dca42e43d9901f1f6a18348838cdc9c933f145e38f6520e62dac724900d174a39b42258f89180e43c46238cdd0d8a3c6429f863721453e267b28b6b178e3f145d28e6d08963a3c70891b520ba43dc79f8d071c5234045478d08a213076480e50739a622e94736844b1d1e417487b8d071e4234045478d08a17311c461e4f659b3e2f1c6cb8f65217235dc8398c5722121ed4772800d0f66446461a8f89001a3d945d58ba521b2368c874901e9f133ed480c856b1ecd42e685c8fc517a639ec87c8a8f06ba416406e8e66a1733f145e98ea521ee341c70088b701ba399a884cd9720e6315c6034bc79b063f147e88bc71a623c848848d9116d62d747b290b924352f1e6988f21174a39b42258e8f214a19645e98e7b1d2e1cc45e38bc31ce234047288d971eca35448aa85c31f123ee46d78a8f1b8236ec78790ef18ae40fa6c1d0f71c0231227e8cbd31cf643e4882d05918913f7636a8c3ca437314490d50b99b222c1c78a8e9121713c865d28e971abe355c8c04b5d974a39b42258e8f1a3a3122884ce49201a2e94736844b1d2e0bd45e28bc11bae))) (q (q (ReplayFast.packedGroup 6 0x39741ab83611bce32f465b8ff115163fda5aec713197643dc7008c4916ba275c7788bdf18b641a46eb8c810896348c777900d0bfa31b40b78e5d0986479a691ccbb21ee38046248b5d13ae3bc45ef8c5b1b3236f48348dd71902112c69183db1cba3cdc2618bc11c9e38c46f38cb7197a427c5578fef20a608a46dc91249c9f39a480685fd02de479e8f38fbf1cfe227c7274b5d96ba38c66ac8d531ab638c25aecb5d19762f925aecc8108963a3c8528b5d197643dc700835d06b2399a5aed0871eb632ec87b8de71fde36dc65b8cbd213e2abc8298b5f172a41b2829ccbb1e5941a665d8c8108963a3c8528cb7197a427c1ee8a8b21fe41a472990531fb2354c6ad8b5d197643dc7008c491de22f7c640844b1d1e429462d8f051cca1c4c7ad4b5da10e2f947ad4e31997643dc7008c491de22f7c640844b1d1e42947188c5b1e0a39943898f5a9c6332ec640844b1d1e42948438be51eb52f0665d90f71c023124732908703522f02829cde7196e32f484f83dd1ab23fbc7ec4dfd996e32f484f8c7707d646ba7c1cb9917723e0a778cef1151643fa778cef1197643dc7008cb7197a336c6fe8cb7197a41ac7788cbb21ee380484f894117721a0c7cd8b9906b2399a6fece111e2e0d647334ef1996e32f463b89911eba1c6c65b8cbd18ee26447ae8ef11b3a37f46ef8cbb21ee3804640844b1d1e427c55787d9196632bc6568fd50b9e30a479f8d9f1ae22a2c1ac90531b722f9487f8e671aee1db45998d091f1e34045b38e2a9de337f465d8c8108963a3c5c18b971de234245f28d00997732f465b8cbb17be38c47ae8fd11902112c7478b5d1ce232ec5ef8cb7197a38c47ae8e11213e31dc8d78b0319f61c4c6804fd1932231da718cb5d1c2232ec5ef8c8108963a3c85286591e1638c4640844b1d1e39c465d8bdf197a32dc69c906b1a02283487f4e319c62313c7784e319d4a38c454590fe9c632e4c5dc8cb7197a427c4a086831bfa3e6a65dcc8108963a3c85286591e1639c465b8cbd213e2abc656816f194e315465d8daf1902112c7478e711c723bbc8068b5d1c2238c485286591e163f447528fdf1cfe26b46b98cad19620c147e9851b1d06262475992111aa605bc7e08c7d181e37ba63ece711902112c74790a50cb232dc65e909f155e3f346dc8d9523b23402908cde71902112c74790a50cb23c2c62a8e71197a32dc7288d8f151648445458d8f1902112c7388e391dde2d740b78e11201a32f46568c7d19623f7c73f83051ae626b47e989890a36107c85b8eb31c763a0c8428c331b5e3f047e68c230e7e014c6b78edb1b8e1ab460c52119d4a2af42fe92111e0a443c5fd8ee51fe20d847fb4cbb9eba367438d8ef1081e438c7528de9197634046dc90769fa3379c62a8abd1b3217f48878e5d06ae3fc47728a8b06c232f465b87131fed3f7e7ef908f869231da7efccb7197a427c9018c769c63379c640844b1d1e39c48348fef21fe28346804b5d9902112c7478e71214a196465e8cb7195a2d746bb8d99157a38c47288fdf1de23d748478d0118c23f445ef85fd221e1ed46b88f6696bb32042258e8f1ce2429432c8f0b1d4a2d747a48c3107520b5c640844b1d1e429432c8f0b1cf62d1c87c900b18560d745b54c319e9232042258e8f1a0232bc65b8cbd170e36ec84f81711aaa3e046188f5d0e3632b46c78ddf1faa1ecc1d48dee96bb32042258e8f214a19647288cb7197a427c55787131a0231e454590fe9fa33f445da8c769fa32f4c5c68cb7197a427c4a08c771a6626448d78f9320260d046fa8df11ac22cac816508f996e32f484f8aaf1fde2dca7efcc8108963a3c65b8cbd213e2abc62b8c5b1a022f7c69c8b729c63313c55e8e3105660f6c79b87b51e0a36646598caf1fbe308c61691c69c630acc7164f059b3206a47828e3117813bc655e8d99195e32b438d896f1faa3bc48874dfd8a4631da7a4cb871902112c7478cb7197a427c55781711e92363c640844b1d1e32bc656871b1bfa363c3d98007211e2f046f74dfd9bfa3f546f48ddf1fa21c4c6804f499eba356c63b83491f021c4c0608d011fde3d227e8cb87196e32f484f8aaf02e2355488f80c11f0148466308c4f1b3235dc6598caf195a0acc1528e43058e1294772905312e238b25e0ccb3195e1cfc7ef4d39997a32dc4848d3897a732f465b868f0ef62f4a729cd6518ed41a665e8cb720d143f6640844b1d1e429432c8cb3195e394472990fca477340c6244bc79902112c74790a50cb23c2c7874be99dca1ecc7da4cfb996e32f484f894117722e5c67d8f9b17d234e610e8bd29fdf32dc65e8f5d1a723fba834c9fd15ce2f4a886ccb9197e2f4e6fa8df0a25b0e3461e5011a3ca2abc7588ce11c8e37d274cd0a50cb1345665a8cbd1bf140ee653872f19e12eae5d58aaf1abe38445dc8b971c42448c816821d22c640ea916cd152459336e66d922ca447488c9164f2397563c8c74c84dd24493c8e65e87211e4616548088ed6a4632eac91851fd975647f27f7cfef245933d667a922ca43b48749164f6fa45a027c0ca8f6ea0df41bc9165219a43248b278bd22d17563c5a8c1cbab23053d767ae922c9dff3bfc9164ec19d8248b25a2cbab168a44b2646cc8d24593cae5d58f2a9dc72eac77151eba3d648b2904d209245941ae835922c997732ec91651f79756) (ReplayFast.packedGroup 6 0x375c3a88e931be604644988d511f592fa606e8bc6a3f747ec5e38bdf0e9a072c5478bc717be365c65d8c8108963a3c85286591e1632bc6568e671966380487b8ea512de315c5f491b29fa3357404e81191f592f7e5ef8fd1178d2f7e5ef80dd178d2f7e65b8cbd1eba2ca484f8c1f17be2f1c8fd8a8f1902112c74790a50cb23c2c7528d9318ae36bc6598f451cba0d5c26187b51c1a39c471c8eef201a35dc6308cb7197a427c65385fd02de45bc7f8905119623e1c7868ac90eea43fc7088db91edd2f7e5ef91af18ed47ee65d90691902112c74790a50cb23c2c73d90f920b2399c06e8bc7996e32f484f8aaf178e38448fd8b89236236e483751fb9902112c5e38e1123f640346138cbb20d232042258e8f214a32f465b923b178e38448348c8108963a3c85286591e1639ec65b8cbd213e2abc5c4920923623d747f78d5916be464291dcf5b1a3a391491d8e6716ba223460e8e230aaa3d747048bd30bfa2f7a613ce7f197641a474790a5197a32dc6568f5b1a3a391491d8e6716ba223460e8c530d0e388c2aa8f71060a3d746958e091b02352461387ad161e005c6ef85fd0bda420c7068ce51dee2f7c83590fea3632f1c65d90691902112c74790a50cb23c2c73d90f9241241647338c1d1a0e43dc5928d31236236e4640844b1d1e429432c8f0b1a7235547788ea49a7338445c48d5f196e32f484f8aaf1c4244748918df5027e34e46f85209978e482269ccbdd20592f1e5e38c8108963a3c8528d3924763d6c7f78eef201a32dc65e8f5d20d219647858e7b21f232b472990591c9a39fc1828e849ca734e46244e859bde29246ba8fd696c72abc139895d224a2d8c7d64e4d9ab232042258e8f214a19647858e7b196e32f484f8aaf23e637c472691549a7332042258e8f214a34e47428d39196e32f45e38f5d1b5e32ec640844b1d1e429432c8f0b213e2abc7f78d591ca62a3c7528d0921ee38e47008eef1cce403460e8c53111a155469587ad161e005c10390831c1a33948608ef71bbe3fdc8e78e7f23e637c47268f2c9fef32dc65e8bc71eba36bc7fb8dfd1bd62f7a729d0691902112c74790a50cb23c2c65b8cbd213e341c87b8ea5238631da742cf5b16b939366fa895d1c9932c6640844b201a36bc6588dd706463a147e185651cfd3bde6d78cb7197a427c1ee8c8108963bdc7298e7f013a43f269cccbb20d232042258e8f214a19647858e7b21f234e45948cb7197a2f1c7ae8daf1902112c74790a50cb23c2c73d8f571a3a43bc62786871caa1ed47728e5d209a38341b084c306ae3b645e38c8108963a3c68e8fef1cee403465b8cbd1eba35745938daf214a19647858e7b213e2abc139921d224a2f7c653816f19e23fdc8e78e7f06463eb45b18df29eaf32ec7338c59183a32dc65e8bc71eba36bc446855519de005c70f8e890bfa37f45ef4d39a0b234e47334e53996e32f484f83dd1ca63f6269ccc1d165232dc65e8bc71eba15548778e0998b2382469550ef996e32f484f85fd17be46bc63b4bc7997632042258e8f214a46c45e38daf197641a4640844b1d1e429432c8f0b1cf643e465b8cbd213e28bc6578cad21de30747788daf20d232042258e8f214a19647858e7b196e32f484f8aaf16ba3bbc8068d390aaa30746d78c8108963a3c85286591e1632dc65e909f145e21445578d57151e314c752888d1a563cb4103895d1d0e48745ef8ca7081e37ac84e8f871bd223b47868de1224a43fc305831116ce3d5a69ccd07232243dc7528d55171e22345af8de91a722f7c2078deaa1df399c7008e7720b243dc8068a8f1d4a1a1c4b78d9b21de3b943d98fb51faa37a46eb86370a7e1d4473f90ff1d2614ec74091cb1be52f1e7ad8d1d16ba399c4468e22a36341a4640844b1d1e429432c8f0b1cf643e48d88bc7151e44128d8ccb31b5e30ac60acc591b3625bc711910f182a471c3da4ef198b2366c6bb8d9f197a32dc77891b09eaf3e5450d8f5696bb41a47228a8f210d43f68e790fea3f741a477791fb1c8935466a890fc9de330d45fe5209997632042258e8f214a19647858e7b196e32f484f8aaf1c223dec6f98e67241212d487f5209996e32f484f8aaf24124572721cd7f221d405e62a8d770bfa1d0c80b8e55101e33ba659ccbb1902112c74790a50cb23c2c73d90f9201648ce6158c2d246547ee7778e691c7238a48fd4dbf911a3dc27e8ccbb21ee380406e8e66a1fb364c640844b1d1e429432c8e5121fa0acc1638ee518d52f4e65b8cbd213e0f745e98fd11ded32ee640844b20d23a3c85286591e1639ec87c8cb7197a427c5578cbb06ba22dc68390f71ce23a946bb8dbf1ca2313c5f691911b3e307c6bd8f5b1b26477c61a8bfc9af72e546bd4dbf86ba32042258e8f214a19647859069116e341c87b8ea51ce232ec73d90f917da46440d48d8d1b7e32042258e8f214a32dc65e909f155e32cc6578cad23020f6c7728f370f66390c87e8dc11eb62e5427d906f224225bc6f48fb4997741a445b8e44a0d332dc65e90691eba367465d90f71c0231247788bdf195e32b438d8187081e3f543d980071d663a0c6b88fcd181e05bc7df5069997643dc700906916ba423c6848de71902112c7478cb7197a427c5578db917ca0d646808e671fde3d3a834ccbb21ee380462489d71de22f7c62d8d9916ba377c8878ee50e26)) (q (ReplayFast.packedGroup 6 0x35a474b4efd9a6247c459c8ceb1b0a3ae45dc8b1f23ca357c6ff8ec11dfa36e469e4f079f96112c7478d09214a19647858ea521ee38046758d851d722e645cb8e6701ba3402858c595233e3d547979140a33f33ac6c28eb91f96112c74790a50cb23c2c8cf8b99172e2e4c8588f0719d6361475c919f172e435c5988b4f1dba47c45dc8fcb08963a3c9178c691a4245a47388d0123be15c47f087b51cba3b342618e6f1d5635948ab83470fae45148f88d2119d6361475c8edd177248bc63490d716623f2c2258e8f1b92467c8b48e711fc22e5c68091df0f6a3b3473791570bd22c745c98b991aba37ea8a2cfbb228a2fbc6eb8e4b1b9e3efa858cea51a1243dc6808e0101ba399a72cc55523d534866758d851d72467c5cb8b991706435c5988edd245e31a481a92331b261d0c7f0910f03960b5c3da90e71a423b3472c8e6f21621f5a783cceb149e48e4858cceb1b0a3ae476e91f11772455a8cfcceb1b0a3ae476e91f11772467c52791571d2d467e8cf90a71a76350486b8b4f19d6361475c8edd23e22ee47cd8f9316062fbc74b90b11f75467e5a78ceb1b0a3ae476e91f11772199c7cd8b03233e3a5a86bc595246237c486b8f071ac2429a783d0d70b2a48c46f88d63169e33ac6c28eb91dba47c45dc8667208a08447cd50a7a3e22ce46988ceb1b0a3ae45dc91e5163e458c85350d7a1ae3bf46758d851d723f2c2258e8f214a19647858e7b21f247945908b8317322e5c7839169208639c46a48d531aba3404343858d1ca22d0c8ba83db1fc23ce479b8bff1816333c7ed5043995a33ac6c28eb9172e2e645c190d70b2a48c46f88d631dfa2d3c7e5844b1d1e429432c8f0b1cf643e48f2922f18d245a47388d010b1a364c79c90bb111a00347338f470e26439c82c809d20853c1e6758d851d722e5c5cc8b8321ae16549188df11dfa48bc63491f1206a364c7f0858d24660b5c3a18d21221e3b940068f4721ce1a0c7838509237948ce7e5844b1d1e429432c8f0b1cf643e48059232a2d332b46758d851d722e645c1922f21ee38047338c1d051e1a1c61f85551a55435e2ca92311be2435c6758d851d723f2c2258e8f214a19647858d091d4a43dc700916917322e5c73380dd1a0145a68f28595246237c46b091f119d6361475c8bb916722c7c698903119d6361475c8edd1ac647c45dc8b2922d248e286bcd631ac22d3c6758d851d723b748f88bb923ca2c7c5b68b931ab6435c6758d851d722e4c5b68d6123e22ee48f28b1f137a41840b650d79f022ce4593903121ae351c7dd831322cd2d3e6758d851d721654347877b169d2fe66758d851d7216542cf8407169f48c46f851bb9f96112c74790a50cb23c2c75290f71c02037473351e19b461b448e28f951bae37648f05061a37641826c2cd8506ae48bc6758b4f02de47247554d85a082385472e8fcb08963a3c85286591e162d3c6c28bf92286317c70090f718aa2d6c5478ea4a3d730746954c5f9c2a36140b78e67183a317c695514382de3f2c2258e8f214a19647858e7b21f241647338c1d18be34aa5fccd8502de385472e8fcb08963a3c85286591e1639ec9178ceb18d2061c54590e717f2399c70090f71ce2386c6f991431f96112c74790a50cb23c2c75291e523e216546af91eb1dfe2e3c18c91b323b248c45e151438e2634025fccc1d18be22346774d859b0a47940b78b4f23e22ce46988e5d1f96112c74790a50cb23c2c9178ceb18d22c7c2ca8c5506ba2fe46808d5f116e2e548a18b5b1d4a43dc6838cd51eaa33d47a78a8b178637fc87392311e5a3f2c2258e8f19d647c45dc8eb918aa43dc70091b31a02372c85588b71ccd372e6838b3119d647c45dc8eb9245e31a45de8e6f1a12372c70d8ecd0f69450e45b8fcb08963a3c85286591e1639ec27d91911e5a386c7524d8586ba36145a7914318ba329c0b78cf106ae385472e8fcb08963a3c85286591e16307c8ef8d2b1d4a43dc70088b71ccd361662e91431b86329c6c29207169e05bc6e68cf10c56092c68b8c1f18724732903cc5d22863f2c2258e8f214a1964785900d1e1a2d3c0b78145240e26941258ce51a2e302479888b10ae22cf26c2cc651b092fe66848b5b8d0e2d6a68bccad22863f2c2258e8f214a1964785922f0d8a3d349158ea51a2d46ce18c91f116422c7c8cc91eb2366294c2fa8b5317f241e4368850d1f2a45b489051b3a3d6357c8f88b391a62479458f8dff224214345a9902e97f3059c0968f9517f24482817d1f1167234c48f28b21163e466483c902722d640ba600cc4f195a3a1409d8c351b4636846bb901918021a1c7a1829d240a307c6148cb5245e46cc3da8e5d1ed2485c883901b068e224480e8fd5120a1c6c7118fb09c5747c459c8d3117723f2c2258e8f214a196478591e5163e3a946848f3f1a0214346af8b971bfe38aa742cfe1245e33ac7728fe91d553e167c2900d1cfe0c147424c89995a41546448f98997b1a1c65e8cad18ae364c6cf8d770f6a3b940068caf1b16415c61b91d4997b36bc8ba4cb7a44639b26c5cd9f186a362a657c6e32235362e772800d0f6a368c6c582a51ecd32b66568caf196e32f4640909f089609cc74790a50cb23c2c73d90f920d232ec5e38bdf1b2e47ec87f8be91cce32cc5938e011cee416487b900d151e39c47528c5712de46cc77287b31faa) (ReplayFast.packedGroup 6 0x3a1470d83db1cf21a1c7088cc9199a32e46f48f4d0ae62e9c89091871b821fd4620923d1bc2318a7a6cceb195a386c1ed87b513ae384465c8d011e9a386c3da8e0d1c693d3671e9215230e3d647668b791e99442e65a8d0d1b6630a47118e71246634041da8e3d010a442c6d6813b1cba386c7d84e23a1ee388c8588f071b6638446f4918d21ee3cb438990071c0236e45458bd7199243ec76b8d351bea47146eb92051a1245a47478d010a1a2e548904e23916e341a919c35d1d492e9e78385731e9d35f66569103167248f48c783eb1af944f68c38e85195a44f47428b21163e31a48e98df71f06409c4c88ba6a27b469491e8f83132235f2902d205203336644eb8d771ae230ac6cf88f920323f3439f913ca40b3b9470d5169a1623c1c54590fb1c2246348d2900717ae3b5c6fa8de91b723cb48e286d121ee38041ac8e671a36040c6eb8d831a6a33243898d7108e2342477a90db0fea461c7a787771a023a7471e889f030e0c147eb816f24153bd67428f071eaa38446f18b991f0636bc69e90751bbe34046768e3d060a16440a28ef51fad36fe4c88e6ca00f30bc7364edf997e31a271bccad183e367c76f8e369f8b329c7e24f8d9b4a1df47c64c4194aa310437051e59d62361668a8df497f32f548125035a33e38445de8683244a34cc8b98d411ad240d28ccccad18f6131c65391991ff140d68cf8e851c221a0c8168f9b22c6167c5d24c61985a30ac8e35225a20648928ccc7f510f6407a8f8cda3053a3eca7b3ccad1b3635dc63d8fb50c1a224482b8da11ecd340e6818e45116e399a7e5cc1d111a0dcc677514d87ba467a742c941233d42c6517919ea13f1aec8cf4ceb85ea467a917c851233d440e26e919e9e0f2abc8cf4f2f82e2467a5a0c273233d3d563ec919f8b2a467c7aa8b411e5e3c1c881922f19d614fc84f8b410b2a467c7aa8f071b363a14858509fa13e45342ca919f1eaa3c1c8818d9b245e33ac7728fe91d5545363d9914c968348bc6758c691682439a611cc2118463f325a0cdaf168216548cf8f551e0e366c7e5844b1d1e47c46988b39233222dc630903517f247c46758d851d722ee48f28b1f1abe062c6ab9006a06b347473390350d0e36fa8cccdaf0b2a467c7aa8f072206366c8cc8b83221e1ed4772800d22d2481488d909f1b4642e28cccdb9233131862ca919f1eaa3c1c65e8595233e3d547838d9b18ae4814881910f1dca003488c8c611aee48cc60e8e23182a43a44fa8c211ed12d062ca919f1eaa3c1c8818d9b170645a488792050f6a3b94006911b213e368c85c516999d6361475c8b971e0e3f2c2258e8f1a0240d47389168a3332c9c8f88b391a622c745fc8ceb1b0a3ae4341919f1e0e36f46e48bb923ca2c7c8cc8b411d2e2ebc8538bf919d6361475c91f10d0616548cf8f551e0e440c6cd8b21163e46645cd8d611be232ac91890290b2a35846f8923123ca32ac69d8d371abe2ca48f88b39163a36bc5fc8ceb1b0a3ae4341919f1eaa3c1c8818d9b1b7a37245dc8fcb08963a3c85290c5218e432c86690cf21a22fd4326849497eb434c6fd8c6f17ea16546b08df1246232ac69d8d371736357c5fc8ceb1b0a3ae48f88683233e3d5478391031b3637245dc8b21163e46648508b511f8e1b4483a8db116c22d9c89a8fb717de16546b08df1246232ac6af8bf919d6361475c91f10d06467c7aa8f072206366c7e5844b1d1e429452790df06624784902906697df3e745f78e73025a0cc483890dd1d7a15e46ec853b1a4e3a7c8df920518ae469c5bf51bf9e0e36f47e5844b1d1e42947ad90351c8a112c74790a51cd23d6c80690871cca3c347498687132e29ec8df4bf58cce02bc7ce806b17ee2fbc5fa91351da63e547d7853b1fce349c74f8b3f16c247847e3920520ce2b62814c889205247847a1922f19d631a414e90e7240a37a46d192311b723e149178ceb18d20a7487392051bd230a49188e2b23e22ce4698868317723f2c2258e8f23ca2c7c7738b931f361b6c52791591c82357c68e835d151e351469a4e2b980238aa7c2d1f10d063f2c2258e8f214a19647858e7b1f0a40d48aa853b172e45b47f98c491c0243dc7388c2d1856413c3da8fcb08963a3c74a86591e1635546a68cc11e1d45b689186d122da3e52853d0a7206237fc33380af0b9a1a343e282c3208a2e948628f9d1a7a37ec0358bef17ea2d4c89a8f951f5e40bc739853b1fce07ec633864d059a3faa633d1671a8d39ce3688bf9233e37248f891c51ce6346a833cf5b1cd2347481a8e45201a32b45cc91f1177221cc59c8d3123ca3f2c2258b1f245e46648a98e411ac2419c2cf91311e1a01ac83a8c671cb52d066988bf919d6361475c91f10d062ee48f28b1f1f361b6c527809522b22d0491c4f07a3e233ac6c28eb9177248bc63491e5163e3c1c5b68b931dce3bf47838a8f15160d748544efda1ce1a0c5fc8f9b0db6293c04a9159168248e2739c1031a4e39ca760d0591a6946ee4bf8bf7226d3c1e2ca919f1eaa33ac6c28eb91f96112c74790a50cb23c2c9178c6923e23d0c7878d091c723bbc8068f072376357c76090a71dfa32d46f88d6b1cfe0c1431b904521ce26fc6048eab01da18340ec8adf068e430a8ddcfcb08963a3c68490a50cb23c2c75290f71a0246ec5f288b71a0d41168f88ceb1b0a3ae45dc8717208a)))) (q (q (q (ReplayFast.packedGroup 6 0x31149178e37055a030c70d83db1cf219ac66c81b921153ca6733888d051e3ca266bd0a503b22b7c6e786f319da0d1c0dc82ad16b60f6c70c908b19ae3fb2621cf07231a39c471c8cab196e326c5bd81d915be38445c68de3188e311432c8f0b18fe39ec621876d1c6e386c1ed8e7922663d545998db11b723e3a899c66b0b1a1d848998f5a98ff3c2c7528b251cd9310e32c8f0b1cf638448c6920b1ce2399c71c8359232a436c06e8f5aa1b73c1c732915c9c6f22dc8ca4e2fa41631225bdcb7b1cd92ece2918e6ca04732b464e82e3204547ae7478ced0896182c87d4ed19c3e33947684f7d82de37547be91ea9da315c47684b25a33e2ed47088b8d1a62148c594914b164a34fc6a08bb29ddf1df48834c039eb6421a734ccad0d2a1df46434c65917a3192788cf551e21319665689bf1a2540368068f7a9ccb32b48c1887f1d713dee7838cad1ef639946e08c651cd2300c7778e2f111a36e488e9125172e2e3c25a90871c6e436a7bdcf071dde39946e08c651cd238bc5c48db9223939967348e651ef636e45f14f7b9b7232b47348c6518063bbc7178f7b16de39946508c43111a314c63f8bd5171e421c343828f1e512f56783919f1c222ce46988b21163e357c8168e21224644745ee822917aa2d4c81251b9a33e357c5cb91b8a1b7474c86d4e65995a31946018eef1ef63284621888d18a639941d48daf23ca39145478f29210d436e75c918321cd47961ac8c64a21b32b488691e518d1474e8e98cbf21b52ece8cf8f2f17662ebc7934f7b98ca39a47778c031b3e38e47388f2d1ef60d647224e2f9aae0d6472251899e0e46227bdcf071ef638bc54790869cd339a406e8c64a1b732b475c90db1bea3ac2632cc651cee3bbc6828f071eaa467c5a88e771cce44f47088b951abe2ccc7778c031a622c7c76f8c7f1aee313c70d87b51852367c5458c1f23aa48047aa8cad18063b7c70d8eef1cee399c5998b51227a2e5470887b51852367c6bb8c4f183e47545458e5d06ae35648ee8ea71f1e3f1c0d390e723a631a462091fd0442339a8eecedf1cee399c5a88b9523ba2a2c38d9018a40344747538bab1f1e3f1c2fa90e7205a474c5b792009a0b34d48434c6598ca39a28eecc031dbe386c77288f913ae366473b8e67172a2d446148f071dde300c6b88fcd0e7e39946a691dd223944f65a88eef18063b7c89e90871b32386c4eb8d051dca23e45fc87131dbd2fe67348be31cca1cfc6b88fcca27b39dc69a4d059a0a19e476f4d059dbe1c6c73b8e6717162d447778d050e263b7a682ce69203225dc68250199e0e44748908d591882439c1d885f923093aa67548cf096a339dc7338eef18ca39a427d8f2d1c7239c2632cedf1b86319276fceef1a05475e07d86611f7d48be9178e8f19da112c8d28b9f1746475a620ccad19c231046568ce117ae3b7c7ae4c419e1232e4634520b969637ca902ccad23ee2aa47fd4ed19caa30447984e638cb23c2c6beccad1e5a438473d8ea51be61a1c7338c1d111a0a3c7944c839e5a438468691e31d4a399c62c8c82a1c332e465f8cb6990732b46868e7b1e5a37cc7528e670d0e22341478c1d1e513c8e656919f177a37a49118cbf064a48f487d86831e4635a46414c639c2227bc5998c6321c248945de8e6c98c733ac8cf8e111bd23dd490a8ba713de469470b8f1d197233346648c631dae2e445cc8df51afa06547318d0d1da233ac8588e11242a21cc8e28dd70eee48148528e8f1c7a061c0b783051c6a3a744c4889f241548167ad9205210d3b467968e711d4a340470d8e3d1da21ed2731cceb195a42c46318b91172a33246668cb5197237a470881950fea34348c38e7b242a22dc8c891951c8a341c4398e131eb643dc75890a51d4a37d471e91c51aea05bc1828fd70bfa3acc7314d7d9afa474c8d24c639bd238445a98c6318822d443fa9187174e343473d901919d6467c6f48c631c222d4c6208b511e5a1fd48c38ba71a1a31547388d01242a38f466690e11cda470c6b291731b5e3a946ef8d99198a05bc1828f3ca03346444ec8f551c220d7445b89ef16663e3c6d88cb91bd22d4c80c8f0b227a3c1c5eb8cb91bd238445a989ef16422c7c5d391870fea35f469e8bf8a27b44f477650199c223cb47388cc913de39ec75291911c363b943899019006a3d32870ce1107d639b25a8ce851eaa38445a98bd7197227bc5998b21163e2c746be91a5204e2d448e990e1174a2ee47ce806b165e36e47c74c41997237a489e4c639eaa3c1c8588cad1992333465a8cb91bd238444f78b33169621cc5948e131f1e22dc7588b6716d237d48908d1b1f5e040c6318c41230e1fd491e8e2321623d546f48e1110e627bc5998f8f16d23ebc6eb92329c4739147ad8e23214a39c471e8d751de9310665690b11eaa3c1c6f488731c2227bc5998f8f16ce44845a58b2918c62da47d78d1b020632d465c8e131d6237d48d28ddd1882436c8bb90b1195a3d547838de910e638444f78b331f1e2d9c8908b4b1652318c8d28cb51972384c7588df51882436c5b48faf1bae36bc45b9075199648cc7228f5b214a3a346765177a21645da919cf551e0e37a45998f8f16ce44845a58b2918c6343465a8cc91c4648149194c419882467a631ccad233e32e43378195230e48f4620d1e9235e3f2289ec66f032a44f27a6cf07195a) (ReplayFast.packedGroup 6 0x1bec8f6510199da44046bb8b5b0f6a39746cf83571ffa3f12880cd09214a340432c87131e163a947a94d95a236329c5d38c5506ba22dc7bd90a519da42741ab8e5d16b6365262ed18706ba43ec45b8b331e6a31746f4850511d627f45738f7b221a42948d28ba1173a37dc7d28ed11c79317659990fb1e6a3cb48c3835d174e31746868ea5116e39ec8c8910118b6331472e83571ba9360691e8e6d165246ba7fec7751f0d3a2e0a2909d1d163cc2768d11b21c2329c0b783051b2a316c7548ed1134936567968ce91d4a46443898d0c9f4b34bc6b38fa4a20343845bd4e7da1c239f262ec8b7174e42f45998f3506ba317467487132321446e870881716f533ae8708cf7032a027c66d8e1298e30fac8b94c5d98ba43845bd88ff058a31c43da8ee51cba33ac00683572236440285ecb331e6a36cc85e8d931b2a46441ae8ce8a17b3cb46868e7b1be646446cc8d351d493dee32c8f0b1cf622dc79691911ce238e43898f5a998b43844eb8cc51cfb0b145bd4ceb832a027c82b4f3590e6427a71fd0e1037238fa73fcc411cdd44ae7338e291be531ae7088e6d177a43845bd8e7b1dca395c6ea923d18d643845bd8e571baa48f45d9917098d733a462789f1037231ac8958d0d230e2e5c8d7899102462c0c7cd51719b5e45c26eac8171ba945c673d8f0b0cb242947088e6d240638f48708b7b1d66395c58f8b3907d6470c8c38f590c6e0c146ea8fc3247a26fc5c9903521f542c6653816f1eb233c27c1d1411eb235ee3d9853f1ec5467e8c39011005634528a0d0e116f645043068cb698e30b146384fd19ece46946c49115843a24248864d899b1230ec7334d89a1f241647148df2987722dc8c884fb23e93d9e8ca920b116e399a85acd0d16e634628a8cfc921c2384c8d28e11171a2ed48a88fc91ac22f5c8038b2b230e27fc6278687068e42d28a8cdf9221a32ac2228f931bbe26448c38eaf1b461ed477291510f6630ec7b34b2b976a38445c68d31235e26445958f93068240b261bc3491652452a656cd6513221dec7ec4f559eaa32b42b88d9f1dca23e472e87b51aee36641ac8d711cce3f346dc8c371666303c8ea8d891b9e44525a0cb411fa12d8e5b1919e9e0f3c1c6bd4e859d0a3e0a808ccad2021471685891c49e9f3c1c7a74bab9756467a5afcf0716bd45368a6917096af3a145ab4f3b9eaa3cea806d00d1cfe047c4838f349cff39fc2258e9d15c643ea8dbd1b7233d2f9e8a68be6a0273a148094b739e0e2dca749ce93201948f6656923c990b32148cf4e479e0e391a69ecf071a79456e783915aa28f42c48a351ffa3fe467a596cb2d233d47f665691fca3e747cc8cf4e2599d6389290acceb242945ce8b9919ea387470c8cf5203a406467a8d7d1af233d30fe6568c3e9e5f3cbc73e515d9e0e457267bccad19ed41de783907698f33c1c63c5131995a44c283dd0b120f5334e6698f7aa17732b485d4ded9e0e37b283acf5520e9344e6568d1298ff32b488a50f59e0e43d28c1ccad23053d867428f60968b2d148cf4f2b995a3caa771ccad1dc53f8e6758fe2a3df3c1c8f751d99e0e47628facf0723e9427e7aa8d889eeb3dd48cf51f7995a47da5a4d0b1169137e66568df8a35746ac8cf514ba296467a8d6d1ad233d346e8588d1aa35346a48cf4ecf9d9e40328c7ce7f201938867838e20998f32b4663501f995a407a810ccad20414236656908ca0af32b482b518b995a462a80dccad203541566569054990f32b46435047a08e467a786cf0d20193ac66568eb0a207440c8c75193a162464a819d033233d40f681e919ea05b40b48cf4ce1995a338267ccf0719f13dae7428f6a9f033cbc7c04beba1622faa751d09f1d4544967839124a2473c1c89151219e0e44827ecd14d1fb1447e783911ea23b3c1c88e4dd1a20615e27ddd14d1f753c6e6758f1a9f5f42c47d74fad96823eb27d5d0b11f553ea68588fa89f4f42c47d34fa599d63e9275bcceb1d6d3e8e8a68fa29f4345347d04f9d9d0a3e727cdce851f353e5e8588f969f2b42c47ca4f939d0a3e4a735ce851cd53e3e7aa8f8e988f2c947364b859d0a3c1c8cf8e111712357c6998f93035e0d0488f902d1a7e2cac8a550b58c1a42d48954c4ba33e326c5bd8cab196e39b46258e17080e2e144c891870c1a377c6b491a9117637640ec8adf164a311c1a38dd121160f6c5ad8d0918fe38f41828ddf1322461c3068da70c6e422c85e8fd703ca36047fe4c7f9e0e38448528d010cb2456c63f8f2c970b3a148cf8cab1c2e35a47088b8d1a62326c5c28f9322960d045958f7898973c1c6558cb719362dec0ec8adf1cda2c947088de3170a46346258ce91d4a31fc1a38c431bbe26448c3860d1ba242f477682c71cca31e48ae8d19232a465c3b08f2898873a14783834724162b7c7088b8d1bc6310c742919f229a482c5e68e11171a37447848c8d1aca46bc7cd8f9316561db41a08e6723a20b5c7ec809d2329310e7768e6522ba3e6c8ca876d06b2399a794c73f1fb537460ec860d1eb2365c6e88cae98972f346558cb719362dec7368c47189645340ec8adf0ae20d1c0dc8b5b07b6397484584c31bca333c306900f1c0e3c246eb8eed132235946ac8fa2989732b47858e7b2416326c5bd8adf1896311c7948f0b1cf6310c8528cab196e2f3478e8c9b16f6076456f8e11188e)) (q (ReplayFast.packedGroup 6 0x360c62786871e0243dc7008e6b185231647338ca91cba0d5c6278d771b3e307c3da91d51e7e43ec22590f71c02360c6dc91311e1a41d45cc91d31baa468a654c8b71a0d3c0678088b71a0d3bee7a98db91eab43dc7008d83189e384470d8f55135a463c38d8c411ace34bc6eb8d771b3e307c3da91d51c3a412c599909f1652373c78d8dd922623c3464f80bb0c52329c8e94c599b061a1c60d8c59051e367c72c8c3f9aee2c3c8ea8c3e9cd730a47358a8b1cd6360c0c38efb1c2243dc7008ca91cce2e445998f3f214a19646ca844b210e3d6c27d8ded1e0e0d7479d897723ea352468490191bd24034728871b11f20e7c39f83a9164642fc7868d0f14de468a843d0f71c0234d48434efb9cd6360c79f90f71c0232a47338b91030e3bec6b890a50cb241fc6848d0109f63c1c83a8e511b1e1cfc1d48a8b227643dc7008ca91cce2e4479f90a51bce313478b90e6a27744ec620871b1f9a23e40cd839f1d662c8c883900f1e1a0d1c22590e1190d44ee7358d83030e35c48c691a521ce112c78b8f0d0e362c8c89d4efb9cd643dc7008f3f1952399c5c88efb1c2242947a78efb1c2243dc7008ca91cce39ac79f840f0d2a2a2c8d18d3510e634246808b951cca32247884f4f95163c5c8738c4d188141fe87b8e011a692e465ca8b9120fd313660190f71c02399c62684fb1e9e3884015910c9e2f43dc7008ca91cce3cfc69a88731a1234045ca901916ce3c42644cb6722413bee6ef90f71c0232a47338e6b1e7e42948c68b8b1df6300c5458c8918f632e465f91a31eba3c5c69a8873081e342475c8d01230625dc8904c89a14a3cfc6548efb1a9240340cd8ec31e7e32a487b8e011cce2e2c7358db9151630e46448d351a121a5468089772031403687b8e011952399c5c58d831cd635c479f90a50cb236e45458daf1a6a34246808f0712ee394480c918b8e7e350638d8fcc9df743dc7008e671bda31367ad8d35210d32a61ac8e6a9af335e46548c4ca0b73ae467091d321ce32bc90a808f231d436673790d918e6338a602d0e11c2541fe6808d0896c7399473cd0e7222a474a657d1d31d72439c6708f751bf139ae79f90f71c02429432c8d831a622c7c8c68d071cd634a46578d091a02355c4ae8e291c22314c59c888d175619842aa8e590f5a2c3c1038e791d0e2d8c6578e6b21ee38046838f3f1a1234047148c531b06384472c82071d0e005c67287ad20fe39e4587895d163e355c8c68d3116722eac4468c1b1bae30146c18e59040e3a1c00b8ce50f5a39e4587888d21ee38048c683a920b63bec6a086c5060a462c8068dd519a6474c8d24c05980a360c330888d231a37545bc91d3181a46942254c0d951e360c6948c0d1816303c6da8d091a02355c4ae8e291f5a38446298dd70aaa39648bd8e0b0f5a081c36283051bbe39e48c78efb24060c8c7348e7e980b30148c586c522f6227c6a04b639f5a2d8c6da85c3126237a45bc8e510752416c77d8e93231632a4864923c980b32fc88b8c049a83375c2aa8d830cc246348bd8fc3068e39a46a09054995f43dc5478d069a83242c8e98eb9234a338410b8e929cd743dc6838e01116e399a62ed0f71c02399c45b8d06a2f7314c330855522f63962601cd5b1ab2300a746d0fb1c4a38f27b2cc2d18563d9266dc57f08f6336a7bdcea50cb23c2a692cb8d1ec23e6c8a4c40722193646371866f19b542f632c8f0b1cf5322e4698ca711da40846458f632446173c27a8f8aa043438424f8b7aa3e33b943d98e5d21c247c4810921316f536568708d811b2a48f460390bd1b22365c686835d116e45226c8d0e11b2a48f46538c551b022dec263849f23263fe44d290e11b2a48f46c08b7b093e131c56f8d911b4632dc3068347216536464d28e910c5643846ca923d1b022dec24f8e6d1f6a183485c9222a3271fd443d8cb6980f31548708e7d1b36301c7728e5d06ae46645bd50bda1f63bcc2b9835d18f222dc8708d95247a329c6c08b33171633a485e8f0b1a3219641d490a523221cfc8c98d910ae631545c58eb123fa460c8908dc1026227ec6fa8f8f05c604e46e78fff1a4a3f6a8c9ce13232642945378ced1eb2051438d818721123dea8c9cf8f232636bc4538dd719da3a345bd50bda1c23a9485e4f7b9182403a779d0e116963bca85ed18d1e5a3bce709918322b533c624f8ca719e23fe43328a971f16415a6cad0fb1b02378c6ca8e65080e167c8868ef31eb21db45998f35116e343473d91911e5a469485e90e11cda1c6c5bd81871ef62c9462e8ea49de743ec5c5876d166634c47798ddf1cda2ed47358341205a2ca46a0914a9de743ec6ca84070b3e44348d2876d116e378c73290bd1b0243847798da316f6336c657860d03b246840064ef3a1f63654203859f221a46943b688b71bc6399485e8de91b023bcc6eb8db916913dee5dc922507d639b2779d0e11f663bcc2e781e5211a32ac61c91a69b2b39b459990fb0eda2e2c5da8f9d0b3a36e47c74ef38dc63bca8d4c71723513176627910f1cba130c1a3900e9b0343848c38d81230e43ec62e8dcf14de36541ae88b71bd2141447582c913fa2b9c88691a517422d2c6fb8fa51ef642947688e3c9b2b329c87d8ba718aa0d746d9911b1b2a2d546d791012236329c87081450d5a0ab484e89a50496339470c908516f6403c7f68b79243e) (ReplayFast.packedGroup 6 0x471478d89651e79453629d8965229a2fc47d44f3d9c7a2af48fc8d991e79398e73891871c7219647ad8f0b1ab22e9c8ec91250a1a398c8aa51d9863235f48aa4c039cd639c460291fd230e486487d8ceb1bd238e460190e1180a47f48c3921921f6489c70b8ccd199246948868d1519d637a485291d91cf633a46868d5b171e40448c48bf3229a31ac71e51d99cd630148fe9187243243ec6758de91b062e9c686835d1d49300e32c8f5b18063c2c5d391d91cf60c640c58df323220d647334c6b860a35d46358fd6968f21cc8aa4d83a23631548708c0523fa461c90c90fb234a360c7d58df322aa399c7be8b7a9b0705bc87c900b2236429460290e123fa461c90c90fb244e385c8d2910d23ee33346648d83168e3c6c7b283891c6a38f429d89651b722faa71ac3051c6a26b47078fc29b07446c8528c5521c230148fe9187243243ec9138e17199a33248d292151c7a360c4c48e3520b2399c7be8b7a9b0705bc72b8d82a227470c73651f7999a33248fe921919d6373c8fb8e6b21f6182c8c383571cba17d45819113230e18ac1ab8e6b18aa2c0c2fa8e0d1cba341c8488dcf1c2a43ec90a8e3d185238d47d84d07a14a196488d8f0b1cda35948a583491d4a2d6c820511399da429432c911b1e1639b46b2914b18aa0d247528b5b208147de870911b23922dea70acc551c2a307405a8daf19dd486690c91f7180935b65dc8b9702463e6a887d1f1221d3c6e87c8beca0472e346ac8123223e06bc7c94eed9ce235646a98eed1ca13e2e62a87b51cba387c7c58357204534be69782031ada3c6a648d10f1922444a5f2cbe521f13f3685286591e1639ec87c4c0f98a2364c4f88e6097cb2f9473d4c23984640546078d711f993d4e4b785fd19c23ae2764cabd23f23b248074cf1a04243847d987b30b9e395c6788b7a9c0327f488650f79dda3aea738ce711cd52f9674c8f0a9cd739ac5f290f71cd638047a990f7116e341a7a9c0dd1ccd46365648ee31d713eae08c8faa9edb439c7b691af18813e5e3418f96a293167c8a44d83a1c239b45bd8d83239147362918b932069360e1f58ddf093e45cc6b28c409cd739ac747844b21ee38046c191cd1cce46347088d9515163d4a8c6cd831d1e112c8708b7b068e39b48c691a521ee22dc68381871c26310434a8d9d0e363a0c87b88b71516341a741d0fb1ae2403c26183691d0641347068fcd18722ae474e8ec51f9e38f44fb8e249c27384c6c190f7116e341c0c38347231a3a3c22591a521c233947968e9119ca360c0c38347231a469445e8d2b18821a546479213185d3cb687d8d951e5a21cc8988f6b1b6e3102709c9a521ee0fac45b8d07231a3a3c22591a521c2384c6b291af18e2474c6ef8ee9098e4812774ce8f089643846c1918d21f63654913921518c63ba27b5c6950e363efa695c3eb1aca46bc63891d31bbe2aa47df51cd9cd63a3c22590e116f639b48c691a518363cb46dc84b5187230d487d91cd1c2234ac6e7845309aa33b48e987cd176a2e347b08f6a9a5746347358e8f0896469473690e116f60d6460d8f2d1b7230e461a84b521f647346c18adf18a6223461490f71a0e34a433083471c2634ac3d68b0f040e41f48408b791c3a3a1c6da8b4118821a5483d8e0b23a61d446258f4b0c52224464f85bf21853dae7b5910ca39b43dc1ac8d071b0619841a3918d1d1e112c8d290e11f56310434a8e8d239a37a42aa8fbf01da3acc85f8f630c1a331c6558f9ea39b360c8c68e8f0896469487b83591a0e3eac6208e8d0d2a0d1c749910d1c2e4714655811f1c7a19842aa900f060a47346d38f59060a16440a28d0b1fad47368e683689d272ef46b4871720793eae8709227013a44344fe91c49d1b3a3c2258dd70a7e18dc746507b8d2a13548fe84c71ff536de6319227242a3ba670b8ee91c7944c65998dcf2262427c7965131a31a3a3c22591a51c2216440b78ced23a62e6483a8f2c9a57306c6954c5d9b2a399a62ccd6518e139ae87b8e6b18b231748988db71a0d44c6873918d234a360c6cc90f71c020d647338c1f1aee386c3da8c4f1b3e47546b88f2d10e63b9447c8b3313ae112c61c91311e1a14a453783111e6a3e3c7088b991e7a463c29d907b1f563a4c6eb8ab91f993cf63da8e0d060a38d479e8dab1b4e05bc6574c5d9cd6360c7b88a8b18b936de6c18e6b1ee236dc9074c59a1ee31647fc90f71c022d9c25a8c5896cf22dc7334ff99516341a7b8c88d1ee1408e8118ff898b331647358d8316ce3cfc4468f709e7f39ac6148f3f214a43dc7008e67235a3d6c6818d831b32275c6b88e1b1dca397447c84c31a3637a48758357194e3c4c77c50eba3a6323438d896f21d63f3268dcd831c3639741ab8c4f1aee367c60f87b523aa35c46cc8d1b1732474c2fe91db1baa3b3c5fe4d1b9b06386c72e84c31dca23e46278d771852367c60f87b523aa38348268d7113ae36644f78f3f10e643dc70090751e222da47d78d1b1bae37640818fcd1a2644c455c84731b0d2d9e6148e6b1b0631646cf8c1f16ce3cfc70890f71c02360c1ac8e6710e636542258f5496cf30fc7a94ecf9d9a41526c3cd871d9d46b64398b95235a3c448868b67076244827b8c687183a3dc46bf8c3f851e1a1c6278c3f1cb1316673590f71c0243ec2258c291e7e31647338efb1cd643dc7008c591cce))) (q (q (ReplayFast.packedGroup 6 0x2ed46078c591c22404c6fa8ed7173a2e7c8c3882921f636046dc896b1f4e02748be4c0fa1c22dec6078c610f6939f68708e6d16f639f47f44c3d996e43845bd8d911c7e381a6d4cda9187938166cb90e90c1a381281ac5bf131e422a8f8c53f23e1443e71f8d9b0a7e443a74cc9f11df13ece8708b7b1ec63ecc3068da3196d353e8708b7b1cda22446a78d2f1d31353e7358f0b1d4a2ca458f8b9317662c946a78b39206932968fc8b5b1e353fa66758e071b26488c6528fe89c0b38147da50f79de6460c8ae9190998734bc8108ceb1bb22e7445d8e171956368c66150f3a1e6416477990f6a46b43845bd8f591b42329c0b79235196e368c910816f0f66173c72b8eb3225a3fec64a8fbca4433d8c64b8c931ff618ac4d2912d24413a6671e8e989b4b36947704da19cda39ac6c890e119d648f479190fb1b4243845bd8f9513fe366c7f48ee51ce24384675923d1bd22ee4341915f1f362e5c9018e931f2a2f446388c051c2e352c7958ccd1a0238f41828d751fad368687690e119d648f46f4915f24313c8e7ca829d064a32da6c8cf951e563644602515f9ce239ac8708b7b19d648f47ca8ddf1762457c5bb8b83172e3c8c6d0866f1956332468090ed1aee366c7f487b51cba305c2618c25238e0d1c2b88ee2a2bf39c4735915f1bd24384675923d0d062ee47ce8bb10a46377c7498b7b1f2a2ce45e88f23234a19bc8868d011a1a01ac6768ea50b223a346cd8fe90f6a39742618f0318c1457e6f490e119d648f43418bb91f3a3a4c6998d5f165a2ce45e891b9234a44342228d3d22be380a5e8cb391f2a4384675923d07d6440c7918683053a43ea672cf59002e33947368ee39d1a403a7cad0e119d648f48c38dbf1f2a31647364f959cd63e5485286591e1639ec771920b1c5e2f445a691871bd238448a390fb1b2a3eec7338f711d493b8e7388f9521c233ac91e91871b7e30148d28ee321c233ac91e91871b7e47a462c8fc89dc738448088d011dc643ec68a8c849f2b461c7ca8d3b230e3e548708ceb247a34548d28b5721c233ac91e8dbf1bd2404c736910d1ac22caa69dce1121c233ac91e8dbf23d231647e44c85a1c233ac91e8b8d1b7e37a47cd90131cda443464280d31a7632b268acbb51cd92d5e8708ceb247a36fc6f48bb9202639b48868d651ac22d5c6425011a022408c5db8d149f2b4384675923d230e3e5487d8e8519b6489c73d8d0d1b7e408c5da8e6ca44f39ac7ca90fb230e3a1466d90e119d648f4717920b244e48bc8c3922721c233ac91e8de91abe2cac736522f9a1a2f347338f71188e3a925e6ce6b137e2f345e8910d21c20d749178ea5028a38fc2b88c4f0d0e39543da8e5d209a38342618c7f239e375c9168e3c99073dc47335227a1c233ac91e8dbf18b239b28a3ce7121c233ac91e8b8d19b6461c6f48e391eb635646dc9122a227444c6234e85a1c233ac91e8dbf1bd238447428cdb1696451c6de9227172e45fc6418c48a44f4384675923d1b7e37a47088bb91f362c0c8d78e6ca28f39ac8708ceb247a36fc6f48e11177243b47cd8b03235e39b28bdd17b1ccd3e565ce8b9f21c233ac91e8de91f2a461c8a3922721c233ac91e8b8d228e37a46df8e6d1aca2ed47ec8f9b013a16ac3b6912322fa3432913cddd21c233ac91e91871b7e37a473d8e2f241636547338e6d1aca3f6404e835923293e5670886831b723e5290ccbb90d063e6a8a3ce6d1bd24384675923d1b7e46bc69d8b9f1b72451a69dcbb51a762e347cd8683165533ae6f48ceb2432489c8c991871f4a33ac6318d0d1ab247ac5c48de91b72448a7d2ce6d1ce243ec88d8b9d174243845bd8c551f4a35947858d0d0cb235648528e3d12ca3adc5d88fd89f4b39ec717920b1f4a38f46808ba71efa399a7d2c9651f493a2e1a48f80a3d7318c7858659214a48649138ba3173a43847088ca702de0c147368b7b1ba2375482083569ba32ce488d8bbd07d637446d78e8b23d5318e9138b4b243243ec73d8e2f18c639ac9138e7b241638bc5e88b4d243243ec6f48d951cce3eec7528daf244e39f4717888d1d12387c00b8e2698c738446318c551afa470c7364fbb9a62356c7368d6516520d247978fd91f76452c3bb8b2716fa44a481991650c11489e87092271ace446c0b78ca7060a30847358ceb1bd2486487d8c0523fa489c7088c551ace33e4182816f223634348c390e119a2333c68a8f7f1ac618ac125904b1c3a39b45bd8bbb186e40f47528dd913e233f4845898f193d30868038cc9199a2dec8e483570c56395c8258e1d1fae1eec67e8c211826327c8498daf1d1533e68c38c051abe3564808915b18f233e468a8d6316422c7c698902522c22c9c8194d679cd637a4675921921f630148fe92271c22461c8d290e11806429471e911b1ace461c4b291f72021359e6868d671ab63bb475291c11cba0d5c6ea8b7a9acf39ac4b28d6702de446c62a8fd91cda3be41a491c91d4a0d5c4f88e5d1b5e3952601ce711c723d6c6ac8b891b72448a8fbcd151cda22ec6975227980a43848fe9187243243ec9138e17234a44348fb8ccd199233ac6f48ec3180639ec7858d0d0cb23564852914d18d638f2601cec3180639f46de8c55180a43848fe9187243243ec9138e17234a44346668ceb1bc637a473190a51b06318c5a390e121f6489c88691551f56) (ReplayFast.packedGroup 6 0x42d487d8ef322aa2ee47088de3216a43ec86d8ef321da43845bd8cff176633a46ef8d95222a30742aa913f0e36464288ad0fb1de637cc73350b5a1da43845bd8cff176633a46ef8bb91c2214fc79190b5222a46947178f83068e3acc8eb50b59cd63c8c67f90ed17663a9429f90e116f633a46ef8bb91c22370c85a8d0f0f663acc5c2834723ad2e165458b851e35475e8eb900f030e3f425c2ce2922a943b67368cff1772311c67490ed234a38bc7ac8e111bc643845da8b7b170a0d1c6f48e6521f63e0c29f8eb3201e12d40c38fd0a1db2ee488a8e6d176a2e125dccf591cd62ee46e18cff21da357c76190cb1f3639b48dd8bb321963b0c6998dc89f373e4c7cd8961160625fc7368d3323fe45cc59691531a7e03bc88f8bf7226d37267358cff16422c7c5dc8dc321da357c6e48b39237240c48b590c517622ce458e8b5f1aae37ec0d384fb19123e3a5d8cb53204d46ee5d991bb0cb242945d88cff19d22ce49058e2f21c22dec736834707d6440c0d38daf1cce33946298fca976343ec3418d69176239b2865d115234a432c1fe8d69176239b2865d0cb1a7e31c473650cb9cd646ec32c8de31cca43ec29f9115234a2c7c48490a51d862ee46e18cff21da357c8708d31167246e4818916b2196434c0d08f81163a31bc5a58ba1173e43ec4df8e8f1b42379c6e490e1151e36bc6dc911d16f639b4893920318e2291c0468e3d1cea352c75185ed1c6a3a748ca91710a2635ea7c0cf8119d238bc9058b7b1cda0d1c90183eb1c7a440c18281a722f546ee7358ec31b42370c67f90ed1bc62c7c7858e7b1d4a2db45d98d551b5e2a3c59c91b922a603bc8dd8e65222a43ec8d28e2f2416465469a8d9d06ca314c7e58fb31d22005a8ddcbb91f263e6c8dd911e99ff33fc8708e3f1f3a38446d08c5b187a47c48c38f9d1c2236fc7368d6d160646ba62dd23d18b643947198daf1c7e438472a89f116f530f67388f9d187a313c6808daf23e2461c7088cff137e38fc8708b7b1cda27c472a8e5d09860d5c7f8923d1b7e46bc9018dc51c7a10fc7e151f19f3a38446d08cff137e38fc8708d9b0a7e47c47d98b7b0f663acc6d7911119323efa7cecc4f21c23e7471f8b7b13e236bc72a4f9d9d8630f487087b51cba0d5c7f8923d1f3a3dc472e84c30f6a33fc8708ced1ee2438472e83571fe248f46278cff187a443c3da8c3d22fe408c2b88c60a21f399c88787b50ae23182887d10f179a408c6864bcd9cf62f347174ceda14a19647858e7b1c5e482c6328cec9f3b30148d28f9d1d6247c48c38f95202236fc809910d1bea1dec4958ef922a231828f8ce3f19fe366c8f84ced9cce22dc8ca5023a1c239741ab8ff1247a313c67f910f230e36fc8118bb51cd93dc63da8f7118c1404673891871b7e2e3460291a51f3a40448098d01221a33b43bd87cd1f2533fe61e90e121f6313c67f8e111c7e38e48528c791a1a39ec6018c05234a3ac487c8c1d196a1d0c2aa83db1cba387c1ab80171fe233bc91e80b50bee2e347ce8ced0de6349287ccc3d18f2343473d8c03180a3ac48d28e39214a38fc67f8e11189e43ec87090f90d0e2d6c6ca857107b6397473384c306ae3fc491e8b8d22923e746928dcf0de633b40a28fbf1e62375c6e283051c7a2dec7368d2f2356335c81a862103ae37d46f291e314d6411a87ccc3d18f2343473d90f920162c8471f8c4f1eca22dc65283db19fe38445c58c3d18f2343473d8c03180a3ac48d28e39214a38fc87d90e11cba0d5c7f8923d0eda3e7474c8d249f3b2ed47364d25a29234947ce8f611b7e1f346fa91871df233b4306903498f338fc67f8e1121f631e46418e7b1a3247043da8c6121c238e471f8cff1c2243ec63c8c831cf634648e08e5d06ae3fc491e8f5b07b60acc8528c3d1b2a15c47b88e671c2245745c490f30e7e422467686f30f9a3e745da8e6c990743ec67f8e111de645546f98d951905300e67f8e111c5e3dc462e4ff199d63fc27adcde91fe2399271cce7119fe384487d8c3d1c7219647ad8f0b1de639ec8aa8e7121f630f471c8f5b1806301432c8cff1c223c2c73d8ef31b2a37cc87b83591ccd300e7388c03230e19647858e7b187a38e47ad8cff1c2243ec7178c5d06b2301c86d9194980739c487d8cff1c2230f471c8f5b0a0a300a67fce3f19fe42948708da11d5e39741ab8ff1247a3b943d98e6d1d5242946d08dbf230e366c7468fb29d53480c71e8ea91b3618dc7d94ea998b2461a67fce7121c236847578e5d06ae3fc491e90fb189e33fc58f8ec3187a38e47ad8ea91cda2e5c6fc92191a663a4c59a8573176246e469e8d6922d640da754ceaf1cba0d5c6d08c4f21f6438473285052306329c75491870cca3e2a6fccdf91ce219647858e7b187a38e47ad90fb189e3abc72e835719fe3b0c6d08dbd21c236cc81d91d9247a39947368b972352486469e8bb1221a35a48d24df98cb23c2c73d8c3d21f6313c75787b51b4236f4733920b1cda30148d28e931bf244342388cab234e398a757cc4f21c236bc72a89f116f532d662790e10e8639544f88b7a9ad32ce48814cff9b4243846e7868319fe48f262ece2f241631728d4cd69235130f661e8cb51b2635dc8708eaf1b2243843da8ee5001a43a46c590569d5f3abc5bd4cb5a1c227fc5bd4c3da1c2461c7368c3d196a2f5c73e923d1b7e)) (q (ReplayFast.packedGroup 6 0x3cd659988b723221db479a4d79a14a19647858ea4a2eb31843da868b1b5e45d262bcd9f183e315c6bc8e491936406a61cce7b1be603747334f999b3e477c3da8d7718ae307c8ea90550d8a30e47cc50d9a3a64362721cd77194232747c383571cba390c84a52298bfa27c49148dd499ef00ac0d98d84a31b46348738c7b19ee474a6c2cd851d6131d663a8c7319c633dc91c50f1a42a463a915cd572456448a710cb971d6238848789122a45725748aa50f1843a36126cdcbc912de15c48c18d9b21e20d1c9158e5d0986403c29f8e789b3725bc2b88d9b20aa468c3da83690a7e4444608900e97cb3a3c5f24fcd9d1e3f32876d0ed20b52eae58f8baa96773a3c59d5031963e40c268ece8f1a3939c67478d011ce13dce8768f72a0ef41dc735516b963e45aa8b1cb1f22c5463e876918ea2f33a3c8bc4b2196423dda852ce8f21493a967528e6a9e1b43b47864e519ca239c2813cb1f1642409a634ce8f1cd6429432c8f0b1d4931ee8d190e718f631a265cccb9197e3d7278dce8f214a196478d8f0b1cf52f267588cbf179237d28c3cce124713a3e74790ed889643b48c390e1238648f46df8b8d18b239b25c6d0e1238648f487691871c222e3488991a501ba34346ac81231b72448a8d2d0e1238648f470891a5169633fc6238ce91be6399c62e8a8b116e46528d2ce1121da461c6df91a516f63f245da9013221a35843bd8b2a96f743845bd51139cd643b48c38cff22263a928e1d1c321c22dec8cf911b068e43ec0768e871ba943ee6d7900ea38741041ab90e11baa2dea8cfce6b1bae43b48c38cff1cda35948cf8e1123863a947858659214a3a3c87d8e6b19fe470c7528f0b0cb242948cf8e1121da461c71e8e6b233e384487691871eea33fc8e18ea51e16196485290e116f637543158ce91cda3e541828fdd1bba05bc6538b9d174637447174fdd9fba385a71ed2151c7943ee87d8581087e3a7471e922d1a5e469425d9009221a20a43878d0d03663e827eecdab1fb9470e8cf8e1121da461c8e18e6ca33f39ac6eb911b21da3e5467f919f1cd639b48708b7b1bae446c8768f95230e33fc6ee8dd5098e0d5c1258f151e5e301487691871cda35948708b7b1ab60d245c38e8b1fb23e8c5f38dbb15ce3794886908b234a0d1c7174c059d4a301462a911b1c5e3df462e4c05980a46947008d591aa6486a700ce011e1619648528e8f1bae3cbc87691871aca3e547ec8fa1175a40f48768f95230e391c543921aa07b443481e88bb1c7a26b433990f71d3a34344118d18a33f43ec45e843f233e46949168e3d214a19647858e7b1d4a38bc9058f5f1a69467e804919f21da461c7368d6506922f9c7ec910d17ba2ca48a5519f9cd6438463490ed19fe3a9467488291a1a467c25a8d88a01339ac876918719fe35646ad8ea51052343290dcd0d1a33486c68c4e01a1da461c5738e009e5f43b48c38d651f2a33fc73d8ce91ab60d247978fd91a32141490d8d0ca1db39ac87690091a1a33fc75290e11cda2e4c7918ceb164a48f2791ce711cd633fc87690091a1a3a945c98e11170e39b48708b7b1a023c8c87d92350c6e38f47468dd9173a22ec8d28e17221a32ac8d3862b1baa48f45d98bb5229211147c952359cd62e4c73690ed2012343467f8ea521c248d48708b7b1eb237544d28e911ec6325c6d79198a46b2c9491e4e8d9bae34ba5c9ce711cda438487690091a1a340479190fb172648f47469234972739ac67f8ea517262ecc3419219229246945948d68a01339b48048d911b2e38143d38c5122323704870862b216248f487485cf1f6618dc6eb8f591e4643ec9118bb517ae368c7da8de51a9e2e748d29149221a11147b08621208d353e79190fb19fe353a702cfb31eb236448708b7b1cda38146d18271244643a40ec800d23423182702cf5921c22dec6c88e05217232da804cfb31eb2365c6c890e120123ecc7368e6b1e4643ec7088cff163e2ce41f58e8d239a42947bd5009a47a329c0b790090c56395c7a090b9196d395e6c88fb3194e05bc80483571e2a395c8708da321d2407a7d9d0e11eb236446cb8fb30b9e2dec3d98eb31b5e403c1a38c609e4739ac8768cff1e463a944148d0c9e4736bc4df8f590a7e43845bd8e6d1e462ca4645923d17662c948b98d4b200a3a840768eb3217e4502750d00f068e31828a0d1411ec5322e7ac8f2321c22dec29f8ca719163a848a050eda1da14fc87690e1177248f48108ca719d62dec7368c8b2282324c72b8b58a1db43845dc923d204205bc8768b7b239241041ab50eda1c22ee491e90ed1cf63c2c32c90a521f636bc8708b7b1cda0d1c8cc8dd70c6e38f462a84c7198546668708b7b2042403c0768eb318aa3a1c8cc50eda1c22ee491e902119d643b4859888d1b5e37aa859d0fb2166460c602920b1cce31745998e1113de2ca49128bbd1cd942ce87690b321f62d2c7798e9b234a3844803910d1d2639b2859d0b31b7243845dc923d2042448c5c18b951be633c45bd50b39cd643845dc923d204233ac67f8d551a9a3a9468c8c55075242c45bd89a5098e0d1c44890b299e33df473350eda1f638bc60291a5230643b470891551d36401c8868e931cd9401e7088c05230643845dc923d19d62f6428691c5200e44946eb8da318aa352467850ed9de645525dcccff177238448768bb319d2) (q (ReplayFast.packedGroup 6 0x36145df8bdb206240b48b590270452459c5939032a0db35546bc8b8f1bd231548368a8b18f60ec48c485050bf246147338c29185635e45b68d5f1aaa367465390a50cb23c2c73d835d1a6a2c9c6e98df3207205bc207871b0452459c6a38d4b21c541b67608e669d6b30a46bc8e67214a19647858e7b1b720d7487a8eb5151e41b25c7ce67171e35e26aace671aaa35e25b6cb6d1ccf399c6348e67214a196461f8f0b1d4931a66348d7906b23c6c6ab8c610c56410485e8e2912ba384425a8d9f1c42474c6bc8bc91d62314c653872f224a35e46f48cf7207608846705125a24a14346fa82e31f0e0ed4162901aa3a72d8c8e9912521ce14346c28bd723e63a4c657918f1cde2ba48a74d9f985a30ac6af8d791b3e318458783591e3612d431587b5215a306c85286591e1639ec63d85551eb648ac5b88b7516ee2e5c8db90171d7130fe6cf8c1b187d399e7338c69185a313c6888fcd167622dc5f64c4f985a30ac6bc90a50cb2313c63087b51a223f34785900b1cf6347c8aa8f071ca20acc6d78e2ca17b429485e9154967730ac59d8b210cb23aec8054e679af2399c7088ec31ae2429432c8f0b1d4a313c3438e1b1b32275c54583db1dca3cdc9148e5d1a622e5c876871b12de47e477288f91d8e3b2455e8d99185a308a698cb531af2357c5b18df711f2384459c8d31237235e475890a50cb22d7c7b38d591a9a37042868ce11ca237d409c8f28a373409c8b591b923fe43b48e98f8d1cdd39766bc8d9f1cba0d5c6bb8c1f1c222ce46988c7b1d721a0c7ad91b916de458c91c8f6907d63a4c5ec910317493d9e6bc81871ae2429432c8f669ccf35e47618d71214a19647858e7b1d4a1a1c70d8d9913ae2a2c77288f91cce35e44bb8e1b1dca23e43438a8b13ae36645c48d71214a19649148f6722b5399e6f98e67166648a47328b6316e6448c7288d590e7e35046704b6396c635e2891cd79171236e48914e659af22e2463d8eb90ae639943b6912113f63e3a7b3cf671ab23534670918b1ca13d9e6bc8db92239456e6bc8c7b1d7221fc8ad4ec39b3e35e46d78ec3183e384459c90a50cb23aec6988f0b1cf63a947b38d77189e1a1c82c8d790d0e313c85286591e1639ec7088b391a62355c45b8e671be625745d592291d72474c5e48dc31ea64494114850d1ca236146c6918123e642ec72e918f05fe262426191ce9b87370c6148d79214a19647d890e70276460c7729125230208a47285059a0b246447338f0709f62e54728907523023c3491487b507b639742c8814523aa130c63f8d9b1ab2350c670896f0a7e3bbc798901b0be242126a1cd791b3e35dc60f91d51d72350c8dc8f3116de1d1c8284d9b9af213ec7088b391a62366c5d58e651d72474c7a990e69b372e545af4f539af237a467b8f5319c236946cd5229989e307c65392290bfa05bc72a8e430f6a0f6c72e901b06ae3b347bf908c9d873b0c6e18c291af236e45f190a50cb23aec89590591cce1c548bc8b29164e36bc7858e511cf63a948c08c3b23221ed47728e5d1bda4134706813b09860d5c69f8d591f623d6c8e78b451fc6463a895d0a50cb244ac7858e7aa25735e445b912a9abf357c6bc4dc39b8635e66bc8e709f1b30b438d8d9d1dde3e343be819b06d2308c8074ec1a14a196475d8a8f1d8135e66bc80dd0e263dca6bccd7918d231246c98c610f6a313c8ba8daf192145d66158c2d22ea31843da8def001a42b480a904118ae328480d8ba91df2313c6c98f8d1cc200cc65c8493229e3d1c88c918f21ce36e46f48c750a7625947cb4c499a3a31228bacc2b185a38446278c610f6a42b480a90411b2645d462b8daf192135e67388d79197a3b0c7cc8d78997b38446cf8713183e037465e8d7718a2429432c857123be1ed47728e5d23aa130c1ab882920aa31cc0dc83471baa403c6eb90ed21e23c2c73d50f1a14a196475d90f1173234a46208b291eda1a0c646811916822d947d74c419882461c87391a9191a04648e29184973341647338b99034e2ca47b68c8d1e2221cc5b48faea1e337cc8c888b71ccd415677c8cb920aa439c019914f21e143b675c91d321da32bc67090e7242a463c6ba83051b563f5a842cc29210a386415685bf211240d47a8877923d932e665c8ce11d553e66389868701ba32f46c98c51214a196475d857123be3e641a383db1cba06e49148f370986403c6eb8e07107e376c6f48ce11e1639ec86c8e7b23be06e47038de91b7220a42b883471cba130c8078dd718e60f6c389868701ba32f485286591d7630e46398f3516523db261cce67187241646948d5d1f5a2ca46da8b651eda42247d786f31e19436686c918d1aca3e846dc8829037215c41a391df1cba130c8078ee507920f6c70c87130d0e32f459988b72322427c6e78a6f24193e867338c3920b234a46ae8b411f4236d42e18de51fb639426edcf99214a19646ed8f0b1cf5376e6ed882918f615c462892291d7206e41a391df1cba130c8078ee507920f6c70c87130d0e32f46e786f32419376e2b88c5124523ae465e882918f632340dc834723be3974261900f1bae0f6c70c871301ba429432c8ebb1e6a399c6f9905902323ebc6ed83111e1a164415685bf1fd948369068f0d060a0ab42df903521123fb43bc90009c0f367c772800d183e364c6bb8c511c0e446461a85971ed1) (ReplayFast.packedGroup 3 0x10bd1af237a45f28e6720163c6c70890bd1b7243d2708ce1115162d8c84d8f0d06b230ac6169074a17b429485e4f1ba14a3c6a733ca8f1ccd35e66bc8d55171e2d7a83acb8f20e943d673390f51af1426e630909a985730ac5908d10985b13ec6bc4c6198c218aa688d0a5185a3442630cc61214b35e473390a50cb22d4c6dc907696a72d4c5b184b51cce2d4c5b18a8b1d812d4e6bc8e6716a6429432c8db920ed2d4e5c78b531aaa2db46af8d791cce3ad47088b391bd241b462a872f1cb2315465387ad161e081c7438fff193a0b8c263908d190e11c46d4506da0da37dc6dc91ef223a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080062000000000000440000000040400000400000220 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080062000000000000440000000040400000400000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  exact peel_all [5,9,34,58,66,102,106,157,161,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b51,b53,b78,b80,b81,b87,b93,b100,b102]) rfl
