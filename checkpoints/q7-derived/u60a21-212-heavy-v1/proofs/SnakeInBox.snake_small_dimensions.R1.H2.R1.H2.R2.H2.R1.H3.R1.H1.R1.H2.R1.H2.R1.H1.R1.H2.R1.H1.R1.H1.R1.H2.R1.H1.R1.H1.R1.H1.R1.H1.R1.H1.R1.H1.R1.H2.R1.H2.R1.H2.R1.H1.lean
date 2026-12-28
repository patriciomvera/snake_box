import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 911196409186092210184164016176)) (leaf 123710025162959)) (.fork (.fork (leaf 136901614280873) (leaf 123705863938201)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 35738356146207)) (leaf 4407743)) (.fork (leaf 443643552467) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4391277)) (leaf 132507192058031)) (.fork (.fork (leaf 100617059377319) (leaf 52631811)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4571575)) (leaf 55056939)) (.fork (leaf 136901614297269) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4555249)) (leaf 68726792233005)) (.fork (.fork (leaf 136905775554777) (leaf 141303419248833)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4538849)) (leaf 1188499817268446144018875940960)) (.fork (leaf 47834326425623) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 47830836387863)) (leaf 4260193)) (.fork (leaf 58384725) (leaf 4473289))) (.fork (.fork (.fork (leaf 450892194535) (leaf 117110136348821)) (leaf 139105067180253)) (.fork (leaf 55530505150469) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 136905775440055)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4424177) (leaf 836910939368709853920291733522)) (leaf 4506089))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 5218508)) (leaf 454248047345)) (.fork (leaf 4588017) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 441898509007)) (leaf 124808194449539)) (.fork (leaf 575) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 990414902064898750246649167888)) (leaf 911196409186092209084383756336)) (.fork (leaf 46734143692805) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 96211495690287)) (leaf 457066963705)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1262776220732490710621275799678)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4489723) (leaf 136903762043093)) (leaf 101717107974313)) (.fork (leaf 123709622509721) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 50064736314)) (leaf 43432789811215)) (.fork (leaf 4571549) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 49796268086) (leaf 46173003905)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4358505) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 119311039013063)) (leaf 56531679)) (.fork (.fork (leaf 69827243728991) (leaf 4309347)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4522453)) (leaf 130304007577645)) (.fork (leaf 4211071) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 48934106603545)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 457201197817) (leaf 95115071037483)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4563499)) (leaf 4596271)) (.fork (leaf 4522457) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 46977351692)) (leaf 99517413531813)) (.fork (.fork (leaf 51407077454) (leaf 56515293)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 42334217674757)) (leaf 140204578889919)) (.fork (leaf 437334549187) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4473337)) (leaf 58006419)) (.fork (leaf 51132995575877) (leaf 58384695))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 141304358904033)) (leaf 4260129)) (.fork (leaf 6425) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 53689057392)) (leaf 4571527)) (.fork (.fork (leaf 56548065) (leaf 633)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1267728283084220674327277469824)) (leaf 822024830477183337389646970892)) (.fork (leaf 464449839883) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 78624276406403)) (leaf 4522397)) (.fork (leaf 127008828317795) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 72018481422339)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555177) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 92919001391241)) (leaf 4407731)) (.fork (.fork (leaf 461496689413) (leaf 33538661785629)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53331750395921)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4440477)) (leaf 53332555767885)) (.fork (leaf 68727060930605) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4211031)) (leaf 831958574674898568059919368264)) (.fork (leaf 473846227747) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 141304358969585)) (leaf 106114751783085)) (.fork (.fork (leaf 49108821) (leaf 4465183)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 62127843434573)) (leaf 4588001)) (.fork (leaf 58022805) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 53331750363153)) (leaf 4210987)) (.fork (.fork (leaf 4391295) (leaf 4276581)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 56367819) (leaf 4571571)) (leaf 250)) (.fork (leaf 473577759523) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 123709622395033)) (leaf 96217938911367)) (.fork (.fork (leaf 4292909) (leaf 1129071441495734758279226654792)) (leaf 4522419))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4440571)) (leaf 4407799)) (.fork (leaf 48929945346057) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 55531042054213)) (leaf 443509318355)) (.fork (leaf 95115071037453) (leaf 4276579))) (.fork (.fork (.fork (leaf 58384741) (leaf 4505991)) (leaf 53332690051153)) (.fork (leaf 4325725) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 96210421899279)) (leaf 4522421)) (.fork (.fork (leaf 123709622493337) (leaf 1158785629363652716749034913876)) (leaf 54335955))) (.fork (.fork (.fork (leaf 673) (leaf 4489713)) (leaf 110512261111943)) (.fork (leaf 136904298930329) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 57809787)) (leaf 965653078595662189055595044870)) (.fork (leaf 47421063) (leaf 4506087))) (.fork (.fork (.fork (leaf 53926305) (leaf 408742683381)) (leaf 85218258313243)) (.fork (leaf 4497955) (leaf 123709890896033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 135805324288227)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4210971) (leaf 458677773053)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 461630923525)) (leaf 134705544077493)) (.fork (leaf 931005867408065628105368862776) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 139103322218709)) (leaf 439079592649)) (.fork (leaf 141304358969569) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53331750412305)) (leaf 4522465)) (.fork (leaf 871577492225609516479488393248) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC false 3 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC false 16 33 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 679)) (leaf 114912858284177)) (.fork (.fork (leaf 55614063) (leaf 54843921)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 66528037642341)) (leaf 4358525)) (.fork (leaf 4473319) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 55974555)) (leaf 140204578857083)) (.fork (.fork (leaf 55528894341157) (leaf 4473257)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 56875785)) (leaf 452368769771)) (.fork (leaf 56908557) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 137997233135739)) (leaf 50796579)) (.fork (.fork (leaf 4571573) (leaf 931005867666333557036501762104)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4227393) (leaf 822053844696854088489839919116)) (leaf 50993211)) (.fork (leaf 4407711) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 841863304062557166928214507588)) (leaf 69827243532351)) (.fork (leaf 53332689936415) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 50075595) (leaf 68726792429613)) (leaf 106114751766697)) (.fork (leaf 121506572230797) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 17 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1084492905179650891422031331382)) (leaf 132507192074449)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4292941)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4211019)) (leaf 4342043)) (.fork (leaf 137997098901619) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 51132727140421)) (leaf 123710025179351)) (.fork (leaf 408608449269) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4587987)) (leaf 140204444672231)) (.fork (leaf 4243835) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 70926620958809)) (leaf 426730054437)) (.fork (.fork (leaf 70927023349823) (leaf 585)) (leaf 53002939))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 96211495673871)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023611969) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 70926621089889)) (leaf 136904835801289)) (.fork (leaf 4325729) (leaf 56498907))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 66524279119897)) (leaf 4309293)) (.fork (leaf 52883652708) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC false 28 57 11 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 467671458581)) (leaf 4342093)) (.fork (.fork (leaf 44964896879) (leaf 53332555702301)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 154) (leaf 727958917284696616160911966214)) (leaf 46843117578)) (.fork (leaf 44535523123217) (leaf 405521064685)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1188499817268455151218130681952)) (leaf 46732801122309)) (.fork (.fork (leaf 4334095) (leaf 56924943)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 139104664461493)) (leaf 4456953)) (.fork (leaf 53959077) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 132504104607917)) (leaf 139100905971885)) (.fork (.fork (leaf 130303739125805) (leaf 119311441666201)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 406997639919)) (leaf 931005867666333555936184696888)) (.fork (leaf 1158785629363652716749034520660) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 881482221023039860632889884708)) (leaf 69823350956063)) (.fork (leaf 4276565) (leaf 56711925))) (.fork (.fork (.fork (leaf 4424185) (leaf 4440501)) (leaf 455590388467)) (.fork (leaf 4506001) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC false 15 30 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 846815668756404478836625522758)) (leaf 55401045)) (.fork (.fork (leaf 132503030849709) (leaf 130304812884013)) (leaf 56351433))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 140202833862863)) (leaf 629)) (.fork (leaf 57613155) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1238016210762704572061983604852)) (leaf 98416693764227)) (.fork (leaf 4530727) (leaf 4235779))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1148880900271092483464258256976)) (leaf 53332287332425)) (.fork (leaf 141303419248849) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4391293)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4260201)) (leaf 172))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4292891)) (leaf 111610833232003)) (.fork (leaf 4538777) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4276489)) (leaf 639)) (.fork (leaf 131403384741935) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4506083) (leaf 443777786579)) (leaf 125909315919971)) (.fork (leaf 458812007165) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 460154348287)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 53017886822) (leaf 4374849)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 48932092846089)) (leaf 4522491)) (.fork (leaf 127007083520135) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70927023743041)) (leaf 98)) (.fork (.fork (leaf 70925010313297) (leaf 841863304062557166928214392852)) (leaf 4342113))) (.fork (.fork (.fork (leaf 476933612333) (leaf 34636696870927)) (leaf 4555235)) (.fork (leaf 4210975) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 127008962797667)) (leaf 141304358985975)) (.fork (.fork (leaf 453979579121) (leaf 54499815)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 92919001325703)) (leaf 135804116164759)) (.fork (leaf 4227405) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58384753)) (leaf 4440573)) (.fork (leaf 99516339658901) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 950815326183454880137059500096)) (leaf 106113677910169)) (.fork (leaf 47797941) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 455858856691)) (leaf 4309361)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 437468783299)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 119311307448473)) (leaf 141304224555201)) (.fork (leaf 4522431) (leaf 390084141765)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 708149458509379421723259224078)) (leaf 105015105675311)) (.fork (leaf 4292907) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 138005018534011)) (leaf 1143928535577245169356555534414)) (.fork (leaf 140204713140347) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53332555735117)) (leaf 569)) (.fork (.fork (leaf 124802288099427) (leaf 44535120011273)) (leaf 5021748))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 58219437)) (leaf 56892171)) (.fork (leaf 53332287348809) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 131403384938543)) (leaf 136904298930377)) (.fork (leaf 1208302022488926717672722595944) (leaf 4276553))) (.fork (.fork (.fork (leaf 57056031) (leaf 66528037642313)) (leaf 65426915254343)) (.fork (leaf 139105067245805) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 70926084087873)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 96210421899303) (leaf 140203907735783)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4489645)) (leaf 4260177)) (.fork (leaf 4489725) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 478275953455)) (leaf 137997233119347)) (.fork (.fork (leaf 4276505) (leaf 4407779)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 54352341) (leaf 577)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 56695539)) (leaf 4407759)) (.fork (.fork (leaf 4243837) (leaf 132507057823917)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4292989)) (leaf 105015105904687)) (.fork (leaf 631) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 990405230067978467210733617168)) (leaf 136905775440087)) (.fork (leaf 70926889607261) (leaf 4358465))) (.fork (.fork (.fork (leaf 4571561) (leaf 48158433)) (leaf 31339772813337)) (.fork (leaf 4276533) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 118210990497927)) (leaf 615)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 135805726941411)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 54139323) (leaf 97318390276241)) (leaf 67627683438675)) (.fork (leaf 4456905) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 39058595863)) (leaf 911196408632676376074215096368)) (.fork (leaf 464852542219) (leaf 43085619283))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1049843277800703140339202981928)) (leaf 56138415)) (.fork (leaf 58384761) (leaf 403910255337))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 42280214599)) (leaf 123705863938193)) (.fork (.fork (leaf 4473321) (leaf 871577492225609516479219892256)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 4588005) (leaf 123709622460577)) (leaf 861672762837928402911926845468)) (.fork (leaf 100617059360903) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 35736342749209)) (leaf 123705863954577)) (.fork (leaf 4407767) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 40132468775) (leaf 58039191)) (leaf 132505178595473)) (.fork (leaf 35738356211759) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(endC h 59 true (by decide)),(incC false 13 27 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96216999387271)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 53565813) (leaf 132506252353737)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4489629) (leaf 55630449)) (leaf 131407277777123)) (.fork (leaf 128106594902153) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 43891023967)) (leaf 4440531)) (.fork (leaf 106113677861009) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 50976825) (leaf 64328745918563)) (leaf 599)) (.fork (leaf 4227429) (leaf 51517563))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 95118829920301)) (leaf 54494462076)) (.fork (.fork (leaf 92918464454791) (leaf 7129)) (leaf 55024167))) (.fork (.fork (.fork (leaf 54696447) (leaf 141304224686305)) (leaf 136905372803301)) (.fork (leaf 4227417) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4358523)) (leaf 53554823278)) (.fork (leaf 53330676293663) (leaf 4440517))) (.fork (.fork (.fork (leaf 4571585) (leaf 106115557138605)) (leaf 4358451)) (.fork (leaf 4432411) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 66524816023605)) (leaf 66526426767385)) (.fork (.fork (leaf 54663675) (leaf 4571567)) (leaf 55827081))) (.fork (.fork (.fork (leaf 455724622579) (leaf 87421577420827)) (leaf 461765157637)) (.fork (leaf 58384693) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 88521223397525)) (leaf 119307280490633)) (.fork (leaf 1247920940039705221736103870584) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 411695833851)) (leaf 74225826193411)) (.fork (leaf 4555201) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 51697809)) (leaf 4587977)) (.fork (.fork (leaf 444985893593) (leaf 138003542139035)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 57285435) (leaf 136904835915945)) (leaf 42336097181701)) (.fork (leaf 132506789388457) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 56154801)) (leaf 4440557)) (.fork (leaf 69823216672815) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 51173457) (leaf 69827109511223)) (leaf 1119161876109595754168954421316)) (.fork (leaf 635) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC false 18 36 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4538781)) (leaf 68727329169461)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57629541)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 58384713) (leaf 443375084243)) (leaf 133605897429091)) (.fork (leaf 1143928535577249675705230868558) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4522393)) (leaf 464718308107)) (.fork (.fork (leaf 58203051) (leaf 86322065875085)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 649)) (leaf 4391251)) (.fork (leaf 655) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 13745036271621)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 58384665) (leaf 99517815234611)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4506097) (leaf 4325753)) (leaf 445254361817)) (.fork (leaf 4588027) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 1109252612881106658073752371264)) (leaf 45501833335)) (.fork (leaf 44) (leaf 4391243))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 23641312026627)) (leaf 34637770743823)) (.fork (leaf 4473315) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 475188568873)) (leaf 51138609226)) (.fork (.fork (leaf 88521357598865) (leaf 58384705)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 66524279136309)) (leaf 135802505322675)) (.fork (leaf 88521223381137) (leaf 926053502972490749277473914934)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 926053502751125314043747418166)) (leaf 50333204542)) (.fork (leaf 1168683104938148213610415063128) (leaf 4522493))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 55040553)) (leaf 96218475782191)) (.fork (leaf 55073325) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 1158785629216065251710269030484)) (leaf 645)) (.fork (.fork (leaf 469013799703) (leaf 70926889590881)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4374829) (leaf 4292993)) (leaf 653)) (.fork (leaf 76425118900227) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4588003)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57105189) (leaf 42414448713))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 69823216607263)) (leaf 44535523156043)) (.fork (leaf 136905372803273) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 62129722662957)) (leaf 4309265)) (.fork (.fork (leaf 4587973) (leaf 47380054034)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 50616333)) (leaf 65427317907539)) (.fork (leaf 693292364427837485998026178580) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 140204578824415)) (leaf 58384717)) (.fork (.fork (leaf 4522423) (leaf 140204577906811)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 52271319)) (leaf 49930502200)) (.fork (leaf 83022322917507) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4292929)) (leaf 58186665)) (.fork (.fork (leaf 47834058006599) (leaf 4260113)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4243787) (leaf 625)) (leaf 96214716899343)) (.fork (leaf 68727597867061) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1049828770395719859609753681960)) (leaf 4555181)) (.fork (leaf 134706081079523) (leaf 65426781003799))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 62125695688749)) (leaf 4456945)) (.fork (leaf 70926084153425) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4456935)) (leaf 35736342732817)) (.fork (.fork (leaf 4374801) (leaf 110512261243017)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4374835)) (leaf 469282267927)) (.fork (leaf 29138736029701) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 52451565)) (leaf 57088803)) (.fork (leaf 990414902064898750246514917392) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4440523) (leaf 4342101)) (leaf 671)) (.fork (leaf 841863304062539150880236142612) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 67627683438643)) (leaf 68725718556749)) (.fork (.fork (leaf 106115691372719) (leaf 473711993635)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 127005338443943)) (leaf 131407143362735)) (.fork (leaf 96218744217647) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 57072417)) (leaf 99509896388659)) (.fork (leaf 57729796874249) (leaf 51714195))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4555261)) (leaf 97318390243373)) (.fork (leaf 1059748007188411278803332268172) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 136905775325399)) (leaf 123709622493385)) (.fork (.fork (leaf 44535523156041) (leaf 4506057)) (leaf 4391281))) (.fork (.fork (.fork (leaf 50198970428) (leaf 57990033)) (leaf 407131874031)) (.fork (leaf 4235779) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127004935774343)) (leaf 132505178546321)) (.fork (.fork (leaf 50812965) (leaf 55531042086981)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 861672762837914890463374573596)) (leaf 841863303177095435342177665044)) (.fork (leaf 99517816021045) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4424137)) (leaf 54303183)) (.fork (.fork (leaf 134704738771141) (leaf 4309321)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4358445)) (leaf 58383297)) (.fork (leaf 52212482138) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 133605898084451)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4522451) (leaf 47245819920))) (.fork (.fork (.fork (leaf 122) (leaf 4260209)) (leaf 5218380)) (.fork (leaf 593) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC false 15 30 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 945862961526514563876414799934)) (leaf 69825364418591)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 70927023824991)) (leaf 4506063))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 123705863954585)) (leaf 53330676293649)) (.fork (leaf 4432411) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 861672761804897222335639683100)) (leaf 35736342749201)) (.fork (leaf 140203907735727) (leaf 55777923))) (.fork (.fork (.fork (leaf 400822870753) (leaf 1247920940039705221737177874552)) (leaf 132506789159081)) (.fork (leaf 4424105) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 100617327796375)) (leaf 138005018599603)) (.fork (.fork (leaf 128107132035269) (leaf 106115288703129)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 51809779796) (leaf 673482905652448238364382052364)) (leaf 653673446877058986333161201670)) (.fork (leaf 405386830573) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 109411541508227)) (leaf 4530727)) (.fork (leaf 35737416622125) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4342109) (leaf 140204310323383)) (leaf 54680061)) (.fork (leaf 665) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 34638307647519)) (leaf 72019286728707)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 737863646672391243276268879882)) (leaf 51533949))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53286355050)) (leaf 51944013910)) (.fork (leaf 641) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 101717107974297)) (leaf 95111849811981)) (.fork (.fork (leaf 136905641205941) (leaf 58384767)) (leaf 4210983))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1109271653573455062323789299776)) (leaf 4260105)) (.fork (leaf 4424129) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384687)) (leaf 127008023044231)) (.fork (.fork (leaf 623) (leaf 127005338427527)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4563499) (leaf 469148033815)) (leaf 85214231765019)) (.fork (leaf 4506031) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 139105067032699)) (leaf 50632719)) (.fork (leaf 139103322218653) (leaf 50452473))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 1010224360840251973481320742936)) (leaf 67626341195803)) (.fork (leaf 105015105871919) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC false 20 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC false 19 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 42951385169)) (leaf 122606352326811)) (.fork (.fork (leaf 4489697) (leaf 1228113899115955198962762645616)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1218209169838954549289179250796)) (leaf 4473241)) (.fork (leaf 4309329) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 140203773255855)) (leaf 70926620958785)) (.fork (leaf 4243795) (leaf 4555265))) (.fork (.fork (.fork (leaf 48453926946) (leaf 68727732084829)) (leaf 473980461859)) (.fork (leaf 50059209) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 136904298930391)) (leaf 52229017165851)) (.fork (.fork (leaf 113811198697607) (leaf 4227381)) (leaf 4227441))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 70927023808609)) (leaf 48588161060)) (.fork (leaf 70926621089897) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 136904835670185)) (leaf 4292939)) (.fork (leaf 45636067449) (leaf 4227345))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 53762445)) (leaf 4268551)) (.fork (leaf 455456154355) (leaf 4972590))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 131404458745903)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 35738356211743) (leaf 99509896421429)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4391291) (leaf 1143928535577249675704961974350)) (leaf 4260161)) (.fork (leaf 136905775308983) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 931005867666333557035696324664)) (leaf 54876693)) (.fork (.fork (leaf 141304358985951) (leaf 4489665)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4456857) (leaf 123708011454617)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4211023) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 68725987057749)) (leaf 5014110)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 51129505521691)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 470893077275) (leaf 58384671)) (leaf 62128917192777)) (.fork (leaf 70927023825015) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 48722395174)) (leaf 87420906365063)) (.fork (leaf 140204578660475) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 5021876)) (leaf 1084509830362490931463398277174)) (.fork (leaf 101716973494325) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4465183)) (leaf 24740152582149)) (.fork (.fork (leaf 67626206978075) (leaf 141304224768237)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 460020114175) (leaf 438945358537)) (leaf 4210999)) (.fork (leaf 132503030833297) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1030033819615609698665949691936)) (leaf 53332690001951)) (.fork (leaf 1134023806189555049689116655690) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4407775) (leaf 137996964618331)) (leaf 70926889394241)) (.fork (leaf 935920755438411884356153589818) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 50436087)) (leaf 53778831)) (.fork (.fork (leaf 141304224751841) (leaf 136904835899561)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4325757) (leaf 4424089)) (leaf 53942691)) (.fork (leaf 1188499817268455153417153937504) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4374837)) (leaf 35737953542169)) (.fork (leaf 66526426865689) (leaf 4243789))) (.fork (.fork (.fork (leaf 4538769) (leaf 66528440164409)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973658265) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC false 19 9 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4292961)) (leaf 54532587)) (.fork (.fork (leaf 135805190037703) (leaf 125909316690019)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 127007486189767)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53823291506) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 411830067963) (leaf 132506789388489)) (leaf 4227413)) (.fork (.fork (leaf 647) (leaf 4555257)) (leaf 681))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4407755)) (leaf 4571537)) (.fork (leaf 88521223397517) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 54712833)) (leaf 4325759)) (.fork (.fork (leaf 42334217707533) (leaf 123709085573321)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 67627817787491)) (leaf 70927023743073)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 26)) (leaf 4587989)) (.fork (leaf 1079557465668652625655670014100) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4292987) (leaf 86322064891931)) (leaf 470758843163)) (.fork (leaf 51132727140365) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC false 18 36 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 43433863553039)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 66528305913909)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 425119245087)) (leaf 4358529)) (.fork (leaf 4325697) (leaf 44535388872717)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4506059)) (leaf 66526426865737)) (.fork (leaf 137997233119323) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 97318389293101)) (leaf 53331750412365)) (.fork (leaf 4587985) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1025081454921766890906921844766)) (leaf 99509627953173)) (.fork (.fork (leaf 42686259806) (leaf 4243805)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53332287348821)) (leaf 30238650343447)) (.fork (leaf 140204578824383) (leaf 65427317923927)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 66526963769429)) (leaf 425253479199)) (.fork (leaf 56187573) (leaf 4571545))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 643)) (leaf 4407803)) (.fork (leaf 4538821) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 51337317)) (leaf 69826572574767)) (.fork (.fork (leaf 4440533) (leaf 464584073995)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4309257) (leaf 1257824460501553204927940493436)) (leaf 58384685)) (.fork (leaf 96214716899371) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 7147429601283)) (leaf 48934106603603)) (.fork (.fork (leaf 132506789404841) (leaf 4456849)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4587983) (leaf 141303956119769)) (leaf 4325755)) (.fork (leaf 101716972740661) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4211043)) (leaf 53331750395977)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 87421711769627)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 454113813233)) (leaf 66526426882133)) (.fork (leaf 110511187435657) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 451026428647)) (leaf 4538785)) (.fork (leaf 50601672770) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53332287234073)) (leaf 53582199)) (.fork (leaf 138003407855771) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66527500738633)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 120407060602907) (leaf 118207768879239)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 67626072694811)) (leaf 396124676821)) (.fork (leaf 4342091) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 762606125262424593148619816980)) (leaf 47978187)) (.fork (leaf 64328477483107) (leaf 53746059))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 58384737)) (leaf 136901614280857)) (.fork (leaf 130) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4440541)) (leaf 57645927)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 657)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 55450203) (leaf 445120127705)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 911196409186092210183895384112)) (leaf 106114751766673)) (.fork (leaf 51353703) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4268551)) (leaf 4301323)) (.fork (leaf 141302345244833) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1143923699357457876775989264462)) (leaf 4210967)) (.fork (.fork (leaf 397735486167) (leaf 137997098901595)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1084509830141125496230477217846)) (leaf 87421443301511)) (.fork (leaf 48731943) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 95118293082253)) (leaf 70926889607285)) (.fork (leaf 57662313) (leaf 475322802985))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 46734412161093)) (leaf 91819355463811)) (.fork (leaf 48856629288) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4555259)) (leaf 136905372803303)) (.fork (.fork (leaf 53330676293661) (leaf 53332287348761)) (leaf 4276563))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 62126769446957)) (leaf 55958169)) (.fork (leaf 141303956250817) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 124807791796355)) (leaf 4407783)) (.fork (leaf 911196409186092210184164016208) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4391269) (leaf 4366867)) (leaf 136903762026697)) (.fork (leaf 70926889525345) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 119310501748873)) (leaf 141304358772929)) (.fork (.fork (leaf 4276601) (leaf 4276569)) (leaf 4555191))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 14844950634499)) (leaf 140200686117039)) (.fork (leaf 130303739076653) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 466060649233)) (leaf 56171187)) (.fork (leaf 1049843277800734667185862017064) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 125908377215173)) (leaf 4440493)) (.fork (leaf 4358501) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4374811)) (leaf 47235773)) (.fork (.fork (leaf 44535388905489) (leaf 109410601984131)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407727) (leaf 457335431929)) (leaf 990414901474535384244131266576)) (.fork (leaf 458543538941) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 45099130993)) (leaf 45631544647683)) (.fork (leaf 113809185431687) (leaf 133))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 138005287166179)) (leaf 55433817)) (.fork (leaf 35737953558581) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15846144cab834630a2654c2d71851329e61487f7184d32966148111184d328e61481e9184d328661483c7184d327e6148017184d32766148729184d326e614838b184d326661487b10cc9325e61484510cc932564e08c28992719bc6144c9185aa30a2647c753184d32362018c26991701946134c89946e309a643c6e5184d32161a98c269907309c02282c295eb2bd46134c81984e1c7c1614c7f93f2309a63ec83d184d31ee2738c2698f3248c6134c778b9a309a63ac3ff184d31ce614872f184d31c6614838f184d31be4578c2698db309c2b78c2898d7309c3278c2898d3309c3ea8c2898cf30a423b8c2698cb309c0748c2898c7309c5038c2898c3309c35e8c2898bf309c2798c2898bb309c5218c2898b7309c14c82c298b3309c3e282c298af12146134c558d8e309a629c333184d31464fb86ad01fd313e355855f0b5a1e9413888fd02d6226449a84610131313641a82ce98970ea429d4c199832305452e804d0b760c2418b8283032a1c2c60e4c239876159c45089fb0b9e28d46114c3392361b142ba8c47178e2f145e085d708de30cc60a8a5d18322f1c5e28283032a3114385834b183a120c18b83990b7612cc14f8147189530ce184804d07e20a7c18b814715fe0fe46198214989714cc10a4c4791e62f146234c4991e6311e4ad8214988b305452e8b2d16520a0c0ca870b1835310e30785d708de2bfc02683f1053e0c5c0a38bc30a660852620c98d0c9a0aca61fcc1514ba0a0c0ca870b184130f65b5865898771abc10e8c3995422a7c5a58b4d0a0a284c33c83510f1930de56b8a1a986b0c241f8846e986714cc4024c3191e6183c4ad8805185930be0be84b30cfe14cc616c3f9177a0852615c25f00fd30a64e38c24984f19d4612c7a7088d308e6118abf16da284a611cb6b0cb130865f58bef183f117459287b8983b2c9c5958c1b88ba2fa43dc4c1993da305e4ba8c1594ba0dba609c0eb1823264c45983d11501303e1bb8588981b224c2c44c0b8aa21622604c1970b11301e31a8588980b0a1c2c44c038f6a1622600c4550b112ffe2e0858897fb0fd42c44bfb80a216225fcca270b112fde36a858897eb091c2c44bf38b1226d40e54bf18b120b1c0e54bef8b1212640e54bed8b12236c0e54beb8b1207440e54be98b120ed40e54be78b1211ac3f54be58b1203743f54be38b1227fc3f54be18b121acc3f54bdf8ece19925eec0770cc92f6e526866497b3085c3f54bd780ba1faa5eaca2d0fd52f4e36f87ea97a321a43f54bcf8a3a1faa5e6c66d0fd52f2e16987ea97931d0c3f54bc78fd6232c24a4bc58fd60ac424a4bc38fd61f7c24a4bc18fd6285c24a4bbf8fd61b3c24a4bbd8fd6215424a4bbb8b1207bc0824bb98b120f3c0824bb78b12007c0824bb58b1229f40824bb38fd61fbc1d74bb18fd612841d74baf8fd6237c1d74bad93ba19925d5c3270cc92ea64228664974f13bc3324ba5829219925d1c92d0cc92e862ec8664973f08943324b9d8eb619925cdc4090cc92e660368664972f0fcc3324b958cca013c1614b938cca28941614b918cca0cfc1614b8f8cca21741614b8d8cca14441614b8b8cca057c1614b898cca17cc1614b878cca09141614b858cca1dd41614b838cca023c1614b81887604125bfc67d02092df61ec810496f700940824b79950604125bbc73902092dd61cb810496e722f40824b71820a24f446b4b6f820a08bc46b4b6d820a01e446b4b6b820a293c46b4b69820a1fcc1d74b67820a12941d74b65913e19925b1c3af0aca04125b0c117075d2d7e47583ae96bb167c1d74b5b83e20eba5acc021075d2d5e53f83ae96ab1cc41d74b5387260eba5a8c8b1075d2d3e1d7807300012d361d786f100012d2e1d7836300012d2626c81ca968f08440e54b4580ae072a5a1ca2b03952d0636c81ca967f0d1c0e54b3d812a072a59dc9bb03952ce616681ca966f127c0e54b3583962a4c2c44b3383961d242c44b31874e072a597c1cb134e1622596c1cb056e1622595c1cb091a1622594c1cb143e1622593c1cb06721622592c1cb10b21622591c1cb10e61252590c1cb0a5a125258fc1cb02f2125258ec1cb12ae125258dc44105852c6605882c2962f27641614b158d160b0a589c2f105852c4640982c2961f06e424a4b0d933a1252585c65709292c261578494960f1f6c24a4b05892a140c3f54b03892a17943f54b01846e125257fc49504ea1faa57ec1cb0296235a57dc1cb125e235a57cc1cb0bb6235a57bc1cb044e235a57aca7105852bce0c182c295e3257c1614aef8c2e0b0a576c9d305852bae34282c295d30bac1614ae7858602443324ae5858626dc3324ae38cd20b0a570c2c30592199256fc2c30936199256ec2c30b1a199256dc2c303a6199256cc2c31522199256bc2c301f6199256ac99511ad2b4e32888d695a311ec46b4acf81da235a566ca4711ad2b2e46b879f02092b2646b80af02092b1e46b89d702092b1634488d69587235c09281049583235c2d48104957f235c0198104957b235c2ad81049577235c27f80009573235c0aa8000956f235c49f8000956b25441614ab384ae0b0a558c42705852abe000809d11ad2ab600089c311ad2aae014800095531c340004aa786e20002552c88f00012a8e00085bd075d2a86000841b075d2a7e000808d075d2a7600089b1075d) (ReplayFast.packedGroup 6 0x1a425d9cbb3164a2c9c3dc83171a2236a61f8828306112ece6d48bb29b9323cc4ad8795042a2f0c48d83171b921d6270acc8d15292f0626884530c66223460f4bc792362f1c5e281f50e4e11bc2eb8bc09c2733bc1164e11925621244ed4bc197820c5c53982151406383e3ac82629c1b1e940934e0b861600245984e0991e615d2696c5cb1a59381e5d68ce70baa230a6f3c0851bcd3816610846f0bae246a6e5c6c5090615d41a588f31b961e52701ccf70765380657f8c2f07321b142418575069636a46184dff99ee2a526e3c8f31b8e1e526feca7301c137ee5808b310d9217bc0eb4df98ae207726fbc5210fe1379e5cc8c970ca616ac6f380689b2b36541674df58c4a20541284da39b46246a6f9ca41130e15026a2cd450ca937c647087f50b0137be066845d182a1a7a6f6c783195137ae18a80749b972fc45f987b9062e246c446875908a6372a6bbc4d10f7222342294c218a960a0c184872707e2134418b84530c6622346104dd1896630fc30783f9177e37426e6cd170c1e12cc1cc86c5090615d41a588f31b9a1e526dfccf71b7d35ce2cc8d729ae307046b84d999b32009a60ccc190c8d30ee13e8c3a985f35dc6174d9b9b360ab261fcc3f0cfd37a66bb85329bcf352415f4de58d820ea411d4c1b8a96306a6e0cdc112152f0657f8bc09bc7280c53983169bc335343c085c5169e0b3a6e7cdcf1491377e00184eb0e95377616785c50f01376e5f08be50689376665c898717421a444698dd79106375627580029b131c5c27a8d889ba7340438d8b430405374618b891b07e2368a6e7c47d1ad626b26e6cbed17e6117418b891b0c661d646e5c4d11b9329cc5014d95882236526e3c7591235371644c84609b8714f440a4dc18f7222343d94dbf963a2c840024dbd81de056c1d84dbb9926334c05a8345145e2da667a8b689a9b353461d4db987521b026d4cb2b17da2fc422e87b91b52246a6dbc84d13322bfc6168b2b1b6e15d4507834b17da2fc422e87b9123622343ac87b31406242c4544c2d83ea1e54131811f185936de60e84d10e4e11bc57f8c310bae246a60ec54b08a618cc4468c1c9b6b134460dc4530c66223460d4da799de1d926b4c9bf1ad1345e68b831717d6246c2eb8da708b936ce3e788309b630c043904daf82d6026429e8291097e1c5a5d9cbf317660c5a6d6c53d097d35a664c8cd3112e35a26a7c7171b11355e61d8d571872353c3ee4dab854a282a6d4cd110bae369e319846f09a21c9a6d2c7590f29368e23785d69a97352c4d14da19982243a6a7cd431a9e0e7a6a1cc971a85367e1ee82ec9b3b0574041896e984f338c6134c29941e29425a3cb471692309e2178789184e05346144d9b950a36661718c3f82fa35de6bb829f1833013460c8c3f0611365e68186389b2b189409e84bf1b271c5c3de4d918e2e10446c7c625097d36366b386c09b17312445f805a9b130a4404c4c1787e2305c0664d87932221026c2c5710ded360e5148ca70dad36063f088569aff27ec2b384c912de020c470815d0fea16042434d7d890e05740414bb987ba05fa5d9cbed08ba30d648d8c15186a175a6a6cd4d04f92da65b48bb317722f940ea4d7b8f5603e42f58a549af320142ba4d77828e246a6b4c09b149235a43bf4d759a0e12b26b9c65d1ae3286411e8701089630ea6b7c16b013225a423088fd113135b658a85ca9ad715c40e64d69904e0cb26b3c3a91251359627581429ac7325c0e34d6184e6357e47081e10fea233a6aecb330839356e4778add05bd35662c38b55057d355e4fd8567099235563d588e114aa04342f589a301f134ce6738bad151e0f1450482a50b7e002c6994d538cf235465a585049a9f09f46a6ca550bd603e44d18d4b821a2382693cd271531352669d89289a8f03541ee83aa9a8b0ef40ad89409a8732e44694d4199020b7440684149a73339c5ce81451a7134fe31888d29a7b24846124d3b87522a6269cc18b118534de0f988f114121db42a04d3587ba1132699c8c30a9a2e5a698c991077934be2b885969a5b1fec6124d2b904e083a694c6c11a4f0ea400a4d25878a13ac0054d23953234861d48a869a3f27ec2e74c3b8376240c0d48c3a97832f045e283f9042a256c08f4d1d88ba0c5c60a8d1b86120fc268ccd110f71345e141830907e211bc2eb891a9a2b1344319845c9a270864068889911fa1e945288a0f0aea183c62384b30732120c2088625097e1c5c3de813d059d344652e870a982b30540ca4c17982e031a687c8a1187530e64938c38984b09dc6124d0d817a2782685c69705f5342640c84c29a0f04a447f4d058b660812681c3eb00853406537871c99ff0e0c44e4cfd8ac6069267dc9830c8133e614b87c099ef118c06c4cf593ee1ab2679c31b107533c6272814099df0ff40304ced94621b8a675c34d10d933a6292817099cf254c3004ce584b61e1a671c42d014133862ce81ec99bf0f2c00d4cdd94f21cb266dc38d115933664c6864c99af0a843e94cd588ea039a669c569185133460d68c28999f26146144ccd8c8630a2665c29b185133263e58c28998f1bfc2fe4cc58dfe093a661c6ff0841330661484450cc932fe61480b90cc92eb65d68c28997b16bc6144cbb840230a265cc3e7185132de01f8c28996b29ac6144cb38e3230a2658c381185132be44d8c28995b)) (q (ReplayFast.packedGroup 6 0x222779cd0305e93bc667d86129ddf34344ea4eed99f60992775cac910ed3ba6671891e9dcf338c10d4ee599c6171a771cd0b0a893b8667b85169dbf32fc0f94edd9a161f9a76dccf710c53b6667b81649daf33dc1a24ed59a022212769ccdd08853b4666e80b49d9f34042a04ecd99f207e2765cced08193b266768a489d8f33b41154ec599da01d2761ccdd0d212a8e55184a89d83342c52c4ebf9a1a1a1a75ecd0b0cc13aee68581009d73337c4534eb79a0229b275accdd06253ace68082029d6334042d84eaf9a020fa2756ccf7039d3aae68583689d53342c3814ea798e62292752ccf108d13a8e683811a9d43341c2d04e9f9a1a24c274ecd010e353a6e68080409d3333b430f4e979a0e200274acb0311893a4e66c896a9d232b2445a4e8f966a20aa746ccf10f913a2e64c809a9d1333b43b04e879a0e01a2742ccd50ad53a0e66c81be9d032cd45304e71990239c2728cbad1ca139fe5db8cff0f85355e6738d56988b33dc6224e3199ce38c25a3cce3168d376e67b8dda9b0733dc6c14e3d9a1638f25e3ccdd178d35766418d5c982b342c60a4c6d99ee2364636858a9ab7341c6ad4d39975a34e2703ccb51c0d37367008dcc9cfb33dc57b8afb0742315c2c54e7b975a32d47284e799a0e0d5a73bc16b12d223f273ac4eb0c5539ce67b899f096e2a52738cce700fe09e42f34e6f99c620e2736cce309c539ae5d58cd908720b9432d4d3f992e097469f4d219a422342734ca871ccf0ea43df4e6587ca0a42731c90115d238ea730c51b11fa1da43d24e5f99e204ba6a8c679153e3542715c7e110ae105c7154d6d807a2fb617b8c2f8312366e1188d9b01e60e64617830917da12cc6b6860e9ae735cc4704e5d8732120a72dc6f91cb302dc72bc5ad189b157c721c6ab1c6f38dc2128e42988f05bc612cc25188e391c6264d6d9c8e0d2a612cbf3188d38de1fd8b4f059d30763938c1d09a138065938b2f1c0130de68582bc9863322417385449ca3339c32a4c238ffe25c40204d7f99e216d26e5c81d1ba318c471f4c2f896630bc6e8891a9c7f325c66c8e3f1199310e5d58cd9002a24a432d82e500d1312633883a29c8f2cbc5968b291c8d3536686879a985b33741374d57990204ac57482389bc32d3c16785c50f0233740dd8de11aae25541cf4c1b837613242b389fb18721ad43ee4dc7881e12b2689cae9190222542078801047237ce6f984349ae304346b84dc99b0e079a5e3c7a31942276a61ecb130e2624642d04e4b99be018a610cafd15ee2c542be85309b6f28d43034b57865a2d5a72acb9911c23954068889911fa1e94528884d133236dc70281bb18422b047258c3d09a213245e38dc9059e15d436284110c4a12fc38b87bd027a17fc3fa8581090e0574041896f073d308672a80d1113223f43d28a511b6e2cd47028c2117362e645cf8bf10696283c68985751b8e37243e784d11062306c61681fb0fe2253c6a6839e985b3954068889911fa1e945288db7166a38146168bf10696283c2ba8c49173e30846e387cf106237242688c1b11c2344c2ff87f50b02121c0ae808314b606ec54f8c831622152c14183091236310c25983991b96104431284bf0e2e0a440db869f11e6256c62d8b9b17322e74572839f187625bc6bf8d4d14aa132461c894f0bd6308c3f880f90d9639444678ab1186201fc0ac8507066e0c2c4f7828509121de4209843515c630dc414830f12d6200466a88430d6e33cc68189190fba02640668329062a16e471b813b10960f7426f4c3194b631c463d8c7d18ea03340f087dd05d216e437e86e10652171c06a832b12ce071415e8ca71402110a6dbcb2f1b6d30b672a80d1113223f43d28a5117e23814616834b141e30c42ba4d5393de1de45714c239846181c6a94c2d9caa034444c88fd0f4a2944426899912362fbc18b8e4b09a229cc5018759185930de3fd8c37184a35b45714e55973237841cf4e5399c6180a728c4ab1879393e4268a509c9b1e9447e4c17982e0c5a725cb29165a306a623c60f09660e64079823103120bdc01e863d123a20d43de82cf0e2e311c25f85750c4a1b142084e4995fe391e68b8c351a31307660e8c209c8b1e442094d0f8b8a0952622c4d115ee2bec5948b2d188a306c34f82c1019a32240e74d7d9afa18a25abcced14922d5c2f04c3d9a1e30f260fcb1307be046a688cbad19ce230a68dcb2f188a346c18b4c15810e31a44434bed97e22fb41418c151a22307a721cd7311c1390627583c49c7f349c4694c2b80fa22ec3084af595ea339c5748c7d097630aa71ec491194626aa71dcce7190223b463d85e69a7b1fec69e4e39929e1fc271bc075062a085271ac2830d3d38ce0d0888b135938c65d6865502ae230a717cb15086d38b61958a8d179138ae0c689e49c53339c5d688c307de15e26c8c3a911a131361a58d9b0462062417b803d0c7a247462687bd1866364261acbe917de117461a83169c4f2a7c6d34e25882637ce3c883369acf359c4684e079736062c7034d45930e339c5d68a411a8a37ca711cce7175a14fc05682ab0af228ec710cd650015387e2648d0f0cb138766258a86985f2bfc6174dd1988637425d9c5ef058937ae0d08dea97e7246c5f985d7176611ba6dbcb271b6d36762438d9d073d386e3de813c9c330f7406a4bb397e22eca70bcc93126a) (ReplayFast.packedGroup 6 0x417662d85ef15123a5282dcc5d0bde1d743764da19666056c4f98da0a0b3317407b89330dd9415e62d89df077e3a5282acc5d13be1774376505397ce16444c480e49dbf2b1c2c882e11dbd41465f383dd08e20392827cc5d0d4a01bc376504d95ae1a942448a1aa097316c2fd873f1d294126599882709aa3682753cbe1104e1c947534eff904e13f477f504797ce209c3e880e4a08b2b1c41388f11dbd410e62d81df1d29410662d839d1d2940fe62d81c91d2940f656b82b5143540ee599830d1b4140e659980c91b4140de59986a31b4140d65f3864901c940ce56388031dbd40c6563811d1dbd40be56384b11dbd30c663f8c3098431ebc55a8c209c67325c2948e32a05b2f8c684862e9a832bc46738d40976f33fc5db80da9b4f2bf46d3502b95fa384a814cb1f1a121c8a813caf719fa22aa812caf719fa15b2811caf719fa06c2810caf719fa262a55bccdb156e042280fcc8119ce01fa80ecc8119ce105280dcc8119ce08e280ccc8119ce179a670cce11209405e6738bad0af140566738bad1335404e6728234a02333fc5db8464a01f325c469500d992e26b26accc971ab12eee64b82be99df325c2c34bb599fa2ed40b94bb1976233bc5dd87d6998f2ec46778bbb054d33d667a8abb1441314655d8c50975f33a45d78cc6998733a45d78cc2998b33a45d78cc49c4f2bf4713500b95ce22043d04e8b9606209c3bf8e8aa0132c0c0b68e8aa00f042c2c987050f59401600782090355400e463831f043d40062bd852f1399304e26e86f3182613da623c8e103c2311c33887469ae323846b881e0989323846238c489b030e7c6c084170a8530ee1cf8c3b01f217aa6d8c1bb1b62196270fce1f037538ae71581ba9fff06ec18083849ffb06ec26485669bfb0c5c6fe88309b5336a418b4ffb862e0e241924c3f87f2016c40288be9cbb0fe41a58c3f1cb9343e1fc805b187e1cea6bccd7907f139661a5851b1cb2283c03d4d998696016c6cc84829c370d2c2598e5c985330a41a54e5b9cb60cc41a54dc382d609446cd8dc2989b05ac1288c4d12d2049a72bce5704e205aa6d6c16b1b3636b2617cc2f0d260942706c2511c1a31325f6c2cf0efa2fb41f28e1a9adb0b3c04c8d6d12fe04f26b9c2cf0fe2343c6b94d93859e364c09e4ff98cb204b43904ff7809219627fac45d019a18cc4114dc19b82117271ace3501993fce3b4851a9ccb1df404c8bed1cc93fc63be80991c6e29a42304fef8efa29a40684e439c860dfc3be4dc58132371471b4fed81ea1cd425783d49c1f246c70782149833246c4188c190bad36966d2891a9fd7246c03580a89fd3256c10a4de99bd208527f3c05b09661cea7f2c05b11e622fa6fbc851055211fa612cc251bed2c063c88a1116012b8e3c885f915c53f8e3c8833a9fc31e440874fdf8f2210d27eec79100cd3f6e3c88a4a9fb317bc3648b0098df17bc1e68c6e9faf17bc11f4fd58bde00d27e9c5ef147d3f462f7865e9f9f17bc37a4fcd8bde0a327e5c5ef11c92fd60ad885f17e92f260ad8595179137b60ad8dec972f056c2698b969f93056c35d4fc782b62a5a7e2c15b0c7d3f0e27586a902753f0627581e517912a8e27589c915453efe27586209f7b13ac45b4fbb89d601627dcc4eb06b53ede1d4831902753ed61d483c317913ece1d4826c9f6303dc4738c6e9f5f03dc0b18ae2958b03dc43f8ac49f5b03dc50a4fab81ee08ca598c9df11ba2cc27d4c9df12962b8a6aec9df0a3235727d3c9df0a6d3e964ef83e09f47277c3664ca98b2209646544fa18b2210c45514f9f8b2226027cec59114793a061ee802d1d013e6e1ee85f717e93e661ee84df02753bae1ee83591dd53e5e1ee87fd15453e561ee85489f270f740d34f9187ba265a7c7c3dd0a013a3e35283111d1d3e36352884f16013a4635283951d213e2e352826915893e26352804a9f0f1a944f84f858d4a0e1a7c1c6a512713e06352841e9eff1a943f24f7d8d4a149a7bdc6a50d353de62fd83b916613dde2fd801d18dd3dd62fd861d15893dce2fd824d1ab93dc62fd8a769edf17ec3f64f6d8bf60aea7b5c5fb0dcd3da62fd81529b6f1f7423384e898731f744fd8c389aa3284c3658db71aa13d9e413894917e93d96413801317913d8e41389c519513d8641385bf172d3d7e413886e9ebb209c24e4f5b904e06ca7acc8270db93d5e1448e8e9eab115c7474f5395363a3a7a8c8651ab93d3e4a68d5c9e9b059c6ae4f4b8ef635727a4c74f1ab93d1e0838b309e8b163c5984f4394f631ba7a0c33d18dd3cfe1248ae29e7b143c5714f3b928e3a4279cc96515893cde29c8ac49e6b05845fa4f3386862fd2798c51517e93cbe067813a9e5b238c5e44f2b885232a2794c90d172d3c9e4548a029e4b07d44cc4f2391320342790c19d08b13c7e48988669877295461d4c439a0e310a699cb9b1a65308e6808c229c2333747084e73991239ca618cd0b1861307e6838c1e987b341c61e4e1799ba385a70accf71c2933e667c88249e3b33dc0024f1b9a0e28ea78ccd070ead3c5e68386e89e2b341c2034f139a020202788cd0106cd33c667883029e1f33c42654f0d99e2207a785ccf1120d3c2667d82a29e0f33642bf4f0599b22682781ccd90cb53c0666c88cc9dff2b9c49d4efd99e6269277dccf303853be6681868e9def33cc2f84ef599e6))) (q (q (ReplayFast.packedGroup 6 0x183c6d18c1d09262b9c7f68e011f022ad470d8bb11cba06f43078da3183a124c5738c8b207e0bcc21b4f819a3a2f7421b87af18313b7e5008ede9f0f0ca43af8c391b5a3ff46c9906b1b39400e65d8bbb1ad634ec19080071e2e38f475e896d194e40c2724cda3183a23545738d1d1c922f7469e8c1915da1ebc09c8dc6a003386c5d88e5d0c1e368c60e849315ce3fb4700899f200234742399095156a0bcc21b500b8a7e405a852c97319dd2ec65de8de8a003386c3078da3183a2b9c5ef8bdd1cba306409c90949fdb2f0c6f44df787da406a68bcc251be142ce5c68cb910e22e546e54ce19d76359c73c4d4d96d6387a56ccb9f0ca63a1a77bc25d12aa36dc8364fa59b8a39345b78c289ef7363c6a74eed9bfe3c74776848f06ba3dfc67a502395622bbc25587731a5a04fc5548e931446240480e8c7518fa31a46408b3920461cac0f583c900323dec7d28fa71dee2b647ec903f07a6365a77bcfe31a5a216c62c8a9d1e7a008c77b8d4d02a233840fb4eed9bfe3c742478eec9adf349c5dd4daf96d6387a6cdcd9b03c61d046d74e379c6e00442be8d6e989f313c71b50bf9bba35cc55090bf1a9635ea85fcddd217e3ff483d8d2d1562316454e8c811bba2dbc64b8b990c622b1c5b58e1f0956240409f901d1446056419b85071f46152c60e8e451ede1a547498cd510861adc5548aa719e630e46488cb91bc21d341d58d6b1baa220c8598883095634b409f8901203a0cdc7228cd51d26141c7b88f6f02b23dfc4298a231902377468b8e191eb632442558d2d027e240480e83371c8a335474985071ee23dbc0ac8f83144630747d68cbf19022dbc5a58c6918fa31d46b886e11da230b467d8b75140237dc7f69001176233ec3708f711ede34b409f8b6f19d642946968ae7167a3d84811854d0e0e39bc772900b17ce2f645818f64a14b354c6d1860f214a400c5938b2519f63e247c38f811efe211c2e48c511d222adc8148cf8a0073f9c6148e4d1c852ec67cb8373096a09ec1728f611cde3b945738c9d17ce354c5d890030d4e304423c5003a0062bf45568e12a0070c3c10690a52006137449b887ca007400c59990050f3a203c0185005a00a3d9c7908e0513d63c7c7b2902b084626f41dd502b979a128c33582b912893816085836b0185345e68b888319223e0c7be8cbf1a5a2a7c5b78b4b16662c9c59e8b3b1c0a40ac6a98c6f0c1e083462e905b1c363cac8138cfb01ae41dc7688a0119b628bc7f38e91184e1ddc72c50279a5a354c1068c911ee23dbc7bf902719b6076c67a8e031da238dc5f08cbf1aa62b5c6488c2d16ea3d845e58f651826313c22d8ff298272f846968d53041a0c3c56b8f5b192232fc6168f9716ea12d413d82e51bee3d846098fed17963e3430d82ef03f93e368008bb11eca3e342ac828a9f1b400c7c684db0db53e368028f8d200e108c04b81d8a00f401c82590c11a06092c79782411d4d4306251866b1352142a813cf7f1efa3a4461385c9204e380c2898cf49a2f408c81080d70b923a4468b8b1d191e3e3268bcc6f1c062c8c82d81db19e942ce8598d171c0a183c8608e371c36104467d8e15189e30a485a8185148a42aa85acff3216a42ba860d0771da2280466d8a2f1d22430470d8c291fe6129c7f350c19c9a390a68bcdcd082218c45cc8de11baa220c65c8f6f1bba2dbc68b8e0b0c1e430459a8d8f0c622e646f08dd5110635ac23e874d197232447be8d2d16de2b5c10690a721623b4466d86e11d222d1c6b850c19aa643048588b0d1f19430664890771da2280466d8a2f1d2219cc2158fe71cb142fe6a58c3aa17b2e643188cb912aa403c85dcdd71859428e8518d42a173378c6d250b79c9a383409b8dc4a11f323484750b5894e3aba859ce371ede320458e8aff164636fc7bb8da318ea183c6b886e11da2313c6148e091af22ef47f450b19c6e33ec6ff8c4f185242a4857cfe7215b212411490ab9cee3712854c6731d5d429e4418f591972324465f8b99192e2dbc5a68c6118e63d8c5f390350dc23b446168b751ec23d9c5ef8f651fe2068418a893519863a22852cd2d061e3dfc81190210b92380c7488b2119ea1b4c7478e0aa1473e5c1d550a1962a3cf284fcd8f1e463fbc0088e76a13b2e6484dccbb1ab142665ce8cbb1a7d396e5b78e5aa12f246481f5095991e40fa5e0c54b1781424e68a8b2b1a3142466f48fe6a11f3c7470a848f19e942366a58d7aa117288c2a58fad1a2a38d40178c851ea142266d29087a0c22cbc5968b291e4e378c5f58bef1b814216560907ea1072bf457b8ae11fdd420657b8af91d661d44758507f98722dac6d8507d95fa2bdc58a8530a0f72b045b58e1ea0f32d3c6ee507799223b0a83acb4f1ec941a68348d1ca0e72b0461c8db1169e35f46c9906aa0e32cb45948d519c6a37bc834cbe91a3141be5b58db095871ad45b58c3918922b0c5608b6d20de35f46f88c2501be38ac8348d50a0df2b046d8506d969a3542835c5ff1be141a67fb8db6a0cf32cc8074ae182f62b844ac506599662e64140827320c7403c6918d10a0c32cb4594854b1b6936ee67b8cdd1b75373e6768c971b9d34de5638cbf1a6d376664b8dd89bcf341c6f34d45975234046a24d6996062f6c6b4505f9902339c1f685e69c47341c5cf8e229bd714a46768dea9d2b316c3c8800d1d29) (ReplayFast.packedGroup 6 0x42347238843225945ae69d8dd522ae3cd25f9ced91dc218645b44e479bba454a8cbcb6b232e391c5f98c291c9a3c8c8b58dd11bba2d941919131228d2e16111851f173a01f42248cb9226218c469f8b8507562ee47758c0d0c21374651191971a7a391c5f98c291c9a3c8c8af8ddd1a9635ec5b28e1f1cc635cc06f8dd0a32f34f47238bf3185239347919197233245ac5118ddd22a6352c8968d7b19222bac8bf8e1f228e42f43188b990dc237846b88d3b150e46448c95199a2d6288c8cb8d3d1c8e2fcc6148e4d1e462d346ee91531a9644b46bd8cbf19222bac70f9147192e32e43188b991bc21d3469d8dd5150e455c8bf90bd0dc235c48238f631ece2fdc73d9193a32635ca8bfce4717e630a47268f231bba451c5cc86311bc20eac4aa8d4b1af6387c69e8aeb22522acc511877319ba337c60d8edf232a35cc13f8e0d227e3e948bf8d70a32f391c5f98c291c9a3c8c8af8ddd22a6210c8965195826213847495193895644fa8c5ccaf2315464665a8e30a1272c9c8494f0786461e2c648902f208a39040c38f0716b32d64616518f805e3c7a8c6cde116ba30b28c5c6e1185946262558edea30f32cc6ac4d5b95da2f0446a90cd0a8e356a6fdcaeb1782235438390cd1ab73a846ad8b131622103c6fd51858ba639e2615c6271855440e5968b292205460e70b8e76a3031ffc3c78f749cdf12047434c9b973632d46af8d6121ea399e5438c4b1cce3b4c64d8e6e987f2bfc61f513387da44cc82f517f8dc245528beccb9173218c48078dd5110641da8bdcb691dad45e667d8e4d08220dd42d28ff31cee45de5178c931da140c6318900e9c0f147c7038e1d178d43b664890ed20613c9e5ce8f26a2eb2dbc6148ac11be235f483751738c62459a8b8cfab017541be8378d1ea2170314885516fa2562dbc6144c518d3a31428b6cb1d16463dda8b3ccb322cd44ee52d913aa2d730746d15167a2ce419a8b4d00f22cf0c746774ff599b633ac7cb4f2784ba32cc6e54bc9834216ac01c8bc917d62fbc7078d191e4e34547fa8dc10e4e288c6d991658246406a6e8c81d173a33548a38cb31ba1383e5e18e0f1e49458e14e8f011c8232d40058d10a2c334540178e34a1df43bc005515f9bba42368468c3896a72d4c769515d957a37748a4515b826e09ec5514e6f8dc239ba8accb9b196a09cc3708d111c3a30b2823cc5d208d455e5f08be71e55455609b827b1f2d454e68f908da11a3ff28a8cb99229f25548a6c6311a85452e4aa8d42a293355470f51479a9630ea8a2ca3320cd450e64982291d8545060cd8d76a27f31d482f4e6f86da39ba61fcfe50c1e3fa45de8c3ea27b307416087271b7e37fc70a8c891bde2fac60b513b862a3e5a89ccb1d16463d0289bc19b1a3144d680c91338ea2406a898c78b173a32e46e5512f973a31c469f8d9ca25b2a84836512b9aaa41ea894c6c50822363c7218fef1c9a2dbc614907b1af637746a55127972a3c52892c82f22472c6481f5121963611cc21b511f8742380a88ec8711775425658c9094a2371ae46428a631ee5446673b8f229e23320c79e50f5995643d25dbcecf176e3c4288bc0d30f0a054475251159752394471881811781444e822874ca223155c2078ea2a21f10fc29a8bc0a21b2bdc57e826098cb31946318f3ca21720dc3b18e8ca1ff352473c4e6b96363d42859c871175642cc73590ff201d442663d9018a20f27444ae8bc0a20b220c5e3510393a2257478f51019d86361426b4bb789722eda87fc8f50b463c6c6e48f029cd72e7c6b58d3b064200546218e6b1e3536d62a581fb112a36d287ec1fb112a382a87dc8531f9a3ad287ccb1b211541a66d483790b4e41a287bcda9030202b456b50f584e63442879cda90d06185456b50f18ff23462877ce411e0143b66259076a1d72f74874ccc92091439e7e884faa1cb20dc74950e38d722c6c53190e2a1c343846d450e3990a3d2286dcc8521b54386174826715ad437686e8da8a1bf01546689038a1bb25744e88ad6a1b71c4c7a450d9933e385286bcd91186d43566048ed4968b2d146d450d3973639425a2c43f0a6a2b5a5a1cb43168a3cea868ccb31ca1433e4249076a197433431690caa19b155c1ef8f1ea1973adc74e86730d723c7a864c0ad03020d7c5e550c782b23e8c34a8eb71d3a19cc35c8e0aa18b2ba463d901ea18713c46ff4b0d95f22bdc7594b4797360d7c0ff90171a463e02734ce691dc942c67688ca71d75429e2ab83df11f23542857c7631d4542d658a8d74a18311cc6468f48a00f2c6c7a44f8d9be23672609cda915af2b5c68e4bcb9bde38d456bcb251a31409e5748901203940ae2d383791e3f346468a4e05962a3a82790cb150ec635d2802c54b0b4e0de46da4e138b0a3aea556ccc9206d30467ff8df11af940a657f8ab79bd235e2628c2d90ec63a9276fcaeb1f0f04fc749505198ba4142801d045151e3c025e2cf25178a383a7c0c28119dd30d65de8d789c03380461a860e9867391c307500195e2345c6ce4e49997633ba5d8ce1b0c1e2ec472e8ae71b4630740de8e011fda3924645903f027230646d48b251a3237a4506882f182e16e46819001172a2e346198f8119fa1ae46cc82e91542312466a86b701c6400c6c08fff1f0e38f43a580071aca3c5c3f1906d1b6e324476f4f81956a386c5d88e5d037a)) (q (ReplayFast.packedGroup 6 0x337c8728e0d14462bac89f8d71228e064c37091a89b831adc7d24ffb944646de5758c91228e42f43708d71227e12ac6aa8e1ea35305d45cc91550756452a872caeb026243928bfcb6f169a45fa8d2cd3d1c9a3c8c7238ddd1ba2210c8968a23234a37748d49146a34b46946b94bc98c0a2e7440e8f01002a079c69d863121322f246b151b19bba037c8d28d729ba32b1c6e851c7993e3d82831cb9d04ba18c465990629ba334f46e886c50822363c6c991c7236246dc5b2907b0bfe37c48988d9ca36f46dc7918e4d16de30a2707cbaf1d15471e8db8f231c9a471c8d891b71e46393436284111b1e364c2ff8e4f1e4a37448cb8b29165a2cbc83d908720c241cc6f88feb1c1e3fec6e08ec70d8a10446c791c90d8a10446c78d931e4639348b785ff235638e4302817716ca3c8c7268e4f210e383c7928feb0d8a10446c78d930bfe37c4830907b22522ad440e91c2a393038c6a74ec7a3820b6c8e28ec6a38f2dbc61451c584ba3672763c81d173a2d948018ca11b9636728e1cd9d0c6237f28d5cb6520f637c47938d9ca36346c469e51af96363ea28d8cdd10646374440e8cdf236e3c8c726916f1c9e3c9436284111b1e364c2ff9129156a46c483d908720c2422406f90731be23fac7078b6508da38e47f28d9d04ba18c46fe80e31a9d46c68db8f231c9a2dbc6144e599e8e3fe635c8e6a9bfb2e746fe8e83233f00546978d3b1ac606848cf4dfd965e33cc2458dfd162a20348868ff9218946fe7268411026e20b46fa8ff301a646fa8dbd1b71a7947067f291ad217146de6e891b72381423669d8015234d362e58a862d1d4546de6ee832316ca44c48a351c19bba457c6e89147235235cc8e088ed1a9a352c6bd51c19ba23774895915f01c63e948a391a91ae631ec6408c5316de31645508a9f234a0564283916d238237446ee912b22be038c7d29147235235cc6408c59234a141c63d8c5322da05645b28cbf16de2a8454f8b7716e611b47c591a510a63f3419b8fdf02b231ec6e88ba319aa30a460e9129120246dc6568d710aee3ad467d8d8b211a297c0908e591cae20b48d891af151e34bc6958ddb234146be7418cd705fe46bc74851b7974634fc48083371fbe141c0ac8ba3192e335469d916b002a2ccc7bc91b7211a19cc8d58e8319ae0bfc7488e0d069216dc86351b79a7600545d18e5b1fca369487e881d1d0547067c591a510a63f3463d8dd117462d9466a8c29183a470448091a510a63f3419b8fdf02b22ba463d8ba319aa30a472d9129211a46c48d380151a5e34ec6dc8acb1ae215dc75a8cfb14be396441691a11d8a383c68185ab1b662c548db51c1a38203f48d38a8f002a079c7ac8d3b1b722b2c6b885771d6a33ec8e18ca1208a045416d8e5717ea22445df8e59198620b476351c39746372a8e0d1a510a63f3419b8fdf02b231ec6e88ba31852396c60e91291fca369487e91a7002a34ec5658d710aee362c75a4ae399662b8a8dfc09f1d2146f62bb8eb4a37742348d851b981a60b6474851b78c5a3a828dacd3b002a46ce40e8e82a36310648d591af85b238326c5ccfb1852396c60e919722523f946d290fd1746207474180151b7237ac6c551ad9786362a8d5c15919e610648638e0d0692034c74850fd95d233cc24584191b66383458a90fd215d46a65b280df1e4d469e40e8f029597064c6569168a34b398c6aa8e1ea1df2e9c40e90ef21e937465638dd09aff04dc6bf4dd19ba23c8c72686c50822363c6c985ff22ea44b48d28d3d0d6e2b047918e4d0d8a10446c78d930bfe37c46be8db1108630e472790871c1e422483d916f2252353c0ba8d9d15522b2c71c919919f621247f28971210213047b59082a34b37447918e4d16de30a28ccc6311732452c6ea888319722bac648907b1af63c8c7268e4f22fa3b4466f8a010dc23f946af8971227e420c7fccfdd066d2b2e83d8d9d0c622e648a58dd51a762a1c3a68cb9192e05d46488b6d197e2b0456586b520ca3fe482391991e553fe67288e7b196630e46ce8ff8a3472ecc40b50539972325c6b58d8519524034768886b20a53bf60ba893522f942361bc85a71c15374669e8b4b169a37448468ddd192232fc5b7912b185244b4894917f1ae6335435b8aa9154e451c7d28c97197218c45cc900f0e9a0eac6b58dd51eb23e5423e83b71106455c77e8cb9173218c48078c97225632445508a9f0df61dac5298fa31ede468c7d18c91197e375444183ab22563e945758c2919be44fc8b58d7116661b84768915519f629146278e0d1cb204c441b8fa31f0a3e2c4808c0d013e31a47488e0316420d0488b8b30a34742f43708d7118ea30347c54efd9dfa32e45cc8631201e1d347ad83ab156a337c5008cc723463e4c69a8aeb232a3b7c70690b719e609ec8aa8f0d145e39fa8d1ce1f1a9635ea77ed0bd20ee385c51786e116be1afc4249047205a3d8c7b38ccf198641d40d08f2f1d1212042b98efca34311f47628deb233f00e4796519d92e23a4a8cdcdd51c66356401c8fc0a327325c44181871baa3d8c8078cd3111641d2571cd111f6b002c5438dd51c66356401c8fb4a09b056419b904d15c545fe6488cbf225632d45cd86b519aa1adc8ac91471f4a325c8b9874d1a7637548238a8722ae3cac73d919997ee3d9a606caeb12023bae25590189ba337748a9508d9bba) (ReplayFast.packedGroup 6 0x322468a916108e639aa8bacc8d1cd543c62db89af1a1a43c48644c2995da18b48668d8b215e34146fa84190182397a878d0e31d6e43c468a4f5393fa0bf47a94df798ea37da776cdbf1dd945764048bc09bb3212466e8a331bb145165d08cb5228a28cc5f8cdd51106385a8bfcd3d22fe2fc48ae8c290d8a10446c78d930bfe45d46f88d7d1e4a45f489684c722de37747919129156a41ec5f79197235236745d1825d170a42145b88aa901c6353c318919f1e0603f420c91ad1bea05dc7d14b71a2fe2fc48ae8c290d8a10446c78d930bfe37c46be8f2522ea45f4896907b1b3a2e14842825d235245bc6ee8f2322522ad48cb8cdf09da2aa40718d4f0c6246b47d18df508322dc27d1cae915fa2be42db908306aa10147c28fa3221225e40cc8e8c96e304dc5b851a9a2ba45fc36284111b1e2fc46148d930bfe45d48be912d1e4a37c483d916f1c72418c6ce517d9a7a3c948bf8bf122ba30a436284111b1e364c2ff8df11afa45bc6ee8f2322522ad483d8cd515521adc4218d9d1a9e421428f917d0a3e3c8c6c78cdf0c6246a46fa813121ca474c841517d8c6245f48d48dd11bea199c0988fdd21053c968bf8bf122ba30a436284111b1e364c2ff91751e4a41cc7f5915d0d8a10446c7917f17e230a46c985ff1e4a41cc6488aa7155233546f8916f1bba3c8c83d8e4f232e1adc6ce8d4f1f6a38e45778efd1a7a457436284111b1e45fc5f88c291b2617fc792907322de37c46ee86b71a9e41ec6ce8fb51c722aa466a91290bfe28047918e4f0d8a10446c78bc9210e42247f2919912e2420277ecefd1cee34f483d8d7b22fa42f467d88490d7e37443708c451366357c61f8fa322653fae8968bf1185217fc6f8907b1a863672899cc7522653c9666a915d0d8a10446c7917f17e230a46c985ff22ea37c48b78ddd20f62fbc42180e3225a36746a78b65229234f436284111b1e45fc5f8915d1852364c8b785ff22ea210c89680df1c7211b466f8b651bba038c6a7907b1be236745548cd51e4644a455a8e4f1e4a3fac57e8af917de465c40e863120be46b48308dfca2932e8c40e8631233e3c028aecb6b22b9451e6598b4b9a9630ea8e8d1d1187145767268f2322fe2fbc894915d1c8e37748958b4b225a2d9469e881d173a451c12e86311e4e35cc8a48d4322be038c7d28d55233e3c047418cdf08da316463d8c531902141c8b683371fbe05645118aa1153e43f40ac91bb1f1543f660e8e5b21fa3f926a1cb651a8535566ee8f271ae6398c6aa8e1e9cd343d46558e68a27f312c8c551b788e6423a5c0cb650f160c8c8014d43864644c2793cb6501be3c9a5a5d17f1c9a3c8c6ee912b169645748948ab517de465c66a86b715522a9c42191471f4a457c7da8cb91ae62bbc69e86311732350c8cd874d11060a4c7ad8cc717021dcc51191b719be439489f8e0d238635c25c0c6311732350c1d58d3515de32e48958ab515422a7c2a58b81216e294c7b7876b1f464524648912b1cb644fc80c8d7118d231f437e86e123163b947688a01026633ec6278e351bfe13c461f50b7a1ca383485b88bb04f646a478786e119e635c476f913f1f1605625c0c4ab1c3e352c6bd51a38d6a2e6c65a8e171c3a46427daccb917de1ad45d08fb52321420667d8dd1234642025bfc1811b652dc62248b7116fe2e048e651ad973a2bf457b8f231c9a393c7f291ad210e346c511849321061e4c6798ae7162a36cc2d58d631ad634ec1908c431cf2337c68690c4a3a73eac3aa50638316051483151c196d23b6a7f2cda51fc930fe61f91c0a2ff2dac8bf51d19aaa3ff28e7c631235147367d08733031e331c78651cb96362ce421b4ea584a63a928e1c6e12351360e7ae8b5f105a2da46c151ab96323cf28d2cae9227d2b8e5d08ae29d8f31dc8de517f9a7a45fc76391a5235632e45d1878b16ca372a8d5d17f06463b1a8c7cbcb18fa407c738918ea36b299c4be8f64a34b469436284111b1e364c2ff8b6f185241ec6f88d9ca39336143cc4dd195ee2bec67d893518da39da763c6c50822363c6c985ff234a45d4896916f1bba3b1c89486c50822363c6c985ff234a45d4896917f22de37747918dd1058205d45e491c919722e643188d431baa220c70b8e77213e46d28e4cb6f185241ec6f88d9c9d8f1adc6a751b596de41dc6148cfb15f62bdc6364bc995d63c8c55a8a230ee61b142088cdf21ca37d45e4863123521b848da4bc98bfe2dbc614907b1be236728daccdf22de17fc5b786b5185238e483d913f238b357c6bd517fa34a45bc36284111b1e393c6e8917f16de30a457c8afd16522cb483d90730d8a10446c78ddd01c6353c5b28d7b1b2617fc6f891c51e462e7440e905f1e02005469d91b51c7231ec5748d9d15962f241f68d5ea36b37c47938d9ca0bf2e745b28d7b0bfe37c43f48a2319be037c71c8c7b15d2442482f89790332357c6ce8acb236a33cc20c8e8d1be942be58a8aed215d370623e8605091616ac8d081691d11360e6958631103a2e743028f9722763d946698039137e3a2c6c18b9510223a0a7fdc5df199a3b5a8bfc6c50822363c6c985ff22ea44b436284111b1e2dbc614884320e546967268f231bba46948af917f06462d948989146a29324048a4517f9a7a39347918e47225a37748d2915f225644a46e8917f1ae63fec6e08773156a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cb65a78d0d17d62fa431d88fb0e2a368c8148da91a32155c44a8b2d2122488465b8d551f82002a910cb4f1b4639742088d8f235230ea848d09122fd2cb631d87151b4639742088d8f11f62cb431d87151b462fa45f590291b52346460e88d5162a340c91087150c76368c27c8d0317d633cc0c8862d1a362ccc5f48c1d11aa2ca468191d51b9a34646f491290f7618ec58c921d23c218dc69e8aed1df9346e2088d1aa443371c69e4e5d9652487c72e5029a05245fa68dcda3183a37a48bf8b4f225a35e47f3909522a637747918e7711d21f346648ecf0a121db46fc9049171a2dc2596cb4f235230ea594c72716522cb468d8beb17de3c7a90fc7271bd2475468d8beb17de47b290ecdb316de346c8ea521b8e66063c6638f0ea07b2cac59a8ded983a2f048fa4c9999322efc3a281e71f3633046678dec9e7f40f479f5185a25a11b4908520f97ba30e49078ffd05b63b7c6ce90e919e62e948c252199afa3ffc6db8c39225a3ff45d587e31b3a43fe87f8d5896a732445a990769f6b35f47ff8db7187244b47da8ffc9c272d3c1338cc9183a421c61984111b1e364c2ff8df1241a484487583291c25485e6f88d1f1ffa35ec6ce8d5f026638f40038d8512aa41da90acffd2427347c89652119afa3ffc6db8c39225a3ff45b28dcb1b39483e5a7915f156a3fba906cc1d08be368a905cdb7225948268e28ffca40f2e946ac5205973e3c52901ccbd1976480661c8d9d1ff947fe62c8c531eed47f61338cc9197a0ca45e851fb983a2ef46d151f9a2fe2bfc61ace57186a368a8fad1f51bc547de5f48beb1aee378a8facbc31b4547ce6a48d62a3e32ca48718c1d186547be57b8afd0a6147b670d91eb96522cb478f51e98902296c7db51b38c0a46ca85ccbdd03022ea473c4bf392220b2c5f951e1a3c22f0c60c90b915fe305c8388c32983345fc5e18bbd1af2397468d8e5696c738f475d84cd194245ea82dcb9b178612048eb8bdd03023c52847ca5b062a3f0a863cac1218d42ce69e8cb92165344e6738d071a2546de5938b29236d39a65cd82731cd136fe6df8b29211d372e12e8b9d1b95371e5768d071b8d2d1e1398cbb168d420e8419078a24b321c0de9124a2672ba4899511d99722e8c88e50599646416281acc5d20692ae655c905aa0ab2c8c82a504f9572413a823cb67208d331e5b18cc699eb2bec5908cf49fd3478460c8fe89b4747846d18fe896df30643074e579b46183a7f9cff31cad34a65ce8d289a6f340469b50df8a12437a86ac2e921a933863cb8ce0a0072d948014e3f974638fa8b7cc9922dd474e66591d2970332445c04f6797c22dbc7b3519595664652783cb651e0d381e2ea8e06a2c72e9c8b1511195da4442628c0d318a135a66768d689aab2e9c6aa5173973245ca872cab321c942965cc90a49a7f2e8c69f4df795d237da8bac47322e943de87b8726a1a32e8486851679742459a87acb9b21e943ae3cb90ea9587339c56150679742419a8f3c5b91c79479686a8f16a25347548948e5c956f45fc5df8bc3156d3fb68ea860f1fda34746d14efba0c2425c0f190ac976f3bec5db51e3882239da8f0ce0922ff2d3c8bf51df8b5638aa8eeca871b223aea8edcc7d0336355a7fbcdb716d63fda7c0cb99195a3e0286fc8e921be3b3a86cc47321b1476617c8eb09b0331f480d4e2b946642028d5cc5b2355393e70e8ed2a0c713c47584c1383223a8256bcda910121e5c56b50d5925235946c885e921aa38f2670ccc917ba338270dcb6f15fe386c7f68c1320c53c465b78e1b20c638047888c1c98672dbc831516b96de45aa5d8cb6f176136665b786c51b3230cc7f34e5d96de39726d9cdb31c9d421e8438e4e9fef38ac7fb4c49989236025facb6f17e93cc65b78f309e6b2dbc79a4f3396de3cca7cdcb6f1f35475e5b78f66a3ab2dbc70d4de39bc6393a621c57d086d2dfe7278c1d16fe2f02849ce4f1bc643246d990f3182d43de87b8181015a424a8e6cb271656354284aca8b2129313e6278131060a3992627cc2f1a9e09fc7f750b79036394a72dcdd51cb5436e58990da9a8b32d46a251c399be385a706c273202d46ee410863b1c7945be669916ea1fb1f8c73c4e6f97563a0c5ca8e6ea2db1d8c6174d55835e39427d2cc8f162223246fec139207d41863a09096a0bf201c80b4c3f8782315c2788c8f1bfd383e7ac8e0e988b349c7414d298c0a20747628d291d05420665c8bbaa187315c00890c2a333038c6a750c3991223dc8614fe5997638ca5e4c6371dfb103c74b4fb59b3a2d465d18d589e0b3c145a88c4097a330dc5e88eba9fd706f48915073850239b26e8d01707b633ba8e9c55d197a3aea746c17721893e8e5ce825d0c62358a8d6c78b0c8a469a84bcb11190e425a857c909215d2dc665b86eb1ca144ae5ee8f1a9cb71d2c75d500b9736402a726cd1f235235ec7fe50639c36368c307506d9c3e3ff468f8aa120c641b255fcabf1ffa347c793906c9b4b3f9c5e18de8978b2bfc5a7919722fd393e7278bc522fe36947044e2b989238aa727ce4f1c9a3c8c72d9079a0f244aa73fcc091cfd2e16421912ca1732bfc85c51a99a96364c71c51979a1e3f9c894cbbd1bd145be6498f62a2cb2ba483d8d7b195a32ec6af907107da4592860cb1b218145f658d8b37209545062a591611c6a2fa48a04f259c6a) (ReplayFast.packedGroup 6 0x33ec27a85df0dde3f9c73b8e610aae18b488884f102263f7c8ec4fcb996e497475d80071bf248842088d8f1b2617fc6f88d9d1ffa347c421912d174e037c728525d983a4972630cc1d23f247dc92f8b151a2648842088d8f18c23f2c91d8c3b2352497467b4fcb98c232f466e8cc9183a47e48fb925f162a344c91084111b1e395c7e58cbd199230748fc91f724be2c5468992210822363c6c985ff1be21afc75d874b000e37546fc8da3214a367461d8da523513f2e7e5925f162a30748fc91f7244210446c78e571a9646a46ee8f231a9e1ebc6e38fdf05f22d9c67d832900e2053c7f38e611cee155c08990629f9735ec61d8ffd1a3e42fc6b98d4f0f5e371c33d89cb014e3f7c7c18f6b1f960be435b912d223a37543a592491d7533de91084111b1e364c2ff8df11b3a44c461d8d4b1bba3ff468f8cbd24be2c546a787af1b8e19ec4e580a71fbe3e0c7b58fcb0d6e0be48968ba71cf62a1c6258b5324be48842088d8f1a9e1ebc66e8b15183a395c924c329029e3f9c2ab8e26a17f2e848988e7b001637546ac513199ba306a713d22108223c8c7138e7696cf32f46648ebb000e37e45cd86b51cf5344e0958d129b4b33745cd8c1b1cf545fe6d2917ea33f2d3c8cf5197a32e45fa829cb4f229139365a78e4ca3532d3c8d451b5969e46d26e0cb4f1b81391e5a78e4695c72d3c571519b969e466a8d0cb4f2341457e5a7915e9a1f343c8bf4bed969e2fb27f3cfe722fd364e5a78d929e5b2d3c7964e2d969e38b27b2cb4f1ec93f065a78fc09af335e48bf4d6d969e35b291bcb4f15fa2bdc5708bec9bbb2d3c6ee4d73969e35ca630cb4f183a47e48fb840f24be2c5491084111b1e343491e8bfb1d2e029c3058fad1aae35cc8d48f23187633246608cd515523182713caa924be2ad454e84f10a62389c3fc8e9b1d62488c2d28e8498c348ec65e8c1d244210446ca8da320ba318464792371cee324c65489b909ae001c76b8edd099a2da2654cc9719522d9c82952619a962e166bd8daea4a345646af510f983a47e488791f4a4bf2d3c92f8ac9244210446c78fef1bba352c6bd8daea4bf2d3c91084111b1e497c7f78ddca4bf497c6a58b4b1af6387c9288abf170a1d346ea88830016210c5a7925f1966325c5cd8bad183a47e48fa915f1836324473d919112aa462c5e0904717ee3d8a5c2cb4f1696497c79392510c62454c5cd8de1170a457a92fcb4f22fe34b491084111b1e30748fc8e5723ea497c6ee8d7315d2498489890bf200a45046da8b4b1fce48ec65d909d1b662e646b583211fe2287427a9249248144c65538b4f24be391c8968ddd22622d2a622cc95022a400a898d17f183a48842088d8f16ca20745ce92611cae09748988b4f24be350c8af9221082231140908e431cee2d3c60e8b6b23f2497c6ee8d4b1af6387c6b98d2d1a86457c73188531f9a23b463d8c97197e47d42a58cf7192a498c5a78c1d16d647e492f8ddd1a9635ec70f8d731a5a350c8af8e630a0e056463d825d24422d9440e8b9d190231648fa854b19c632b48278d3f1eee375469d8c730e9600547418cf3204202ac71a923b248d40865a7925f1ae630748fc91f5200a2dac6ee8d4b1af6387c6968e631f5a02ec2838f7102b223b4563902116763a72931cd710aee3ad40558e35197642646668b7d0e9931165a7925f1ae630748fc91f5200a2dac6ee8d4b1af6387c6968d4322be398c7d680bb10a63f344768c7b04ba2d9440e8b9d1d6a15dc5698d711d6e32b46798c451a7d44c67f3846d1e023fc400a92331a763e8a5bed0471ec5491e67d8a5f1dba0c1c7305261a2fe2d3c60e91f924be37746968d7315d2391c72b91f5169649845a7925f1bba2d2c723924716fa2ddc35b912d2262038c8af5247969e497c6ee8d731a5a2ba45a58b990c6230748fc8d4b1af63ff48fa80e322be382c88990bf172a45046da92471b6549867f39005217e44b46a180e322bd497e91084111b1e3fba92ec63b1b45496e60e87bb1b4537ce60e91f923ea36d463e9235203637cc74b525991ee3aa2705cd1f225a207492a5021983a47e484390212152382a7ebc8531fae31f47718c871b29495e5a792210822363c6c985ff1be2367292acd1f18722e0489651139922452c5009112a4a73b844b08b68a4a348842088d8f1fdd428e5cc89552145349e6938fa2a49f14a46b1524d937e3a2a925cb4f244210446c78d930bfe31ec63a9209a41230e2924d17f183a395c8fc91f51a1a40146da8fe71b6628741558f16a48f457491d8b99197635646b58321183a3c542408da2a2bb30748fc915d23e949164178d94a487099c874524199c22f0291fc0ab12f6321c771523d983a47e48fa86830c2a2f0291dcc1d12fa368a710cb9b0556402c7108f149a9342946a48f14a47335ac7975237a442104460e91f923ea152c6438c8f1c6a053c73b523592323652821cfaf208548ce60e81a11b4548c61478da2a45f368c916c5b9178148ae16e9026a4533a845888d94a44f04e46ca515d8f2e4572912cd07183a47e48fa80ad16fd488e3ff8dae9dfb2f0c7f451299a3644a261acc3522fd346e8bf8b29186936568bf8c1d23f6395c6bc4b2f969e2cbc57f8df122523652910cc1d210e30ca6cacd950bfd34de5b282db1a6e3b3c65385e90eda41247208b8d1881378e39391f91bc5)) (q (ReplayFast.packedGroup 6 0x4902859d2210822363c6c985ff1be235f48378daf20fe44b46ce87e30c8a42ca72ccc1d23f22b1c550850715d247d492f8a9f210e4014915901f203a2b14634812b1cb149be8468507183a47e491084111b1e364c2ff8df11afa395c8fa926f24ee2b1c846926f183a17442838ae91a02392c480927524e6368a93bcfe7200a48ac8378daf20fe44b46a18d9ca4eb30748fc91f50a9638d48a08d80a4df337c91084111b1e364c2ff8df11afa12ac6d7907f1af636746af8cb9174a35646ea888324dd423660e8e570a0e44cc7f391f923ea37dc8a08c75234a48842088d8f1b2617fc6f88d7d211a480c6d19273181a36bc83f8d9d245a2e946ef8d58a4e7307491084111b1e364c2ff8df12406337c72b8fe724220ca491680071b0a2d4a846c507234a337c60e8e5722663f9c8fc91f51bee450491084111b1e364c2ff8df11afa398c3048d4d20de36748968cbb174a356412e87e3211948b61948c1d23f247d48fe922d1c794166194920d183a2eac3f190d51e2e28346d14fb19cd641647d8526b9b0a001a7edcd9d242948a65748c1d23f247d492f87af244e36d491450fd8f1620745b290df86463c025e6ccbb2149499665b900aa2f73d74695917aa29b307492f857d0a9647e48fa914d23ee34546428b1b248a3a546ca514d9a7a3f5e922925f183a3f5c6d98b151792272c8d88d949faf40f45ee8fd71b29499e71c91d09faf40f4922925f183a47e491084111b1e364c2ff8df11cae47d458c8c87037a412c28391db1fae33ec340843d096e00ac7f3910724ce49148a65267a4ce367461d92651ffa352c8d48aeb1a3e37743e68bcd225a3c8c88a87e31cee37e486f4e2799de2dfe6b5832124e12f265768bc8a4cf48842088d8f1b2617fc6f88c791b3a30ec7fe8d4b1abe30e46ee92671e453f5e60e91f923ee49147eb8b7f1c4e497c922877123623652713ce27167e321c6ca4e27974a497c2be8bdd248a30748fc91f7244210446c78d931cae47d46348c7118fe31e46ca8b19209641746d184c10b3628e427d828f19aa35646ea8d6b11060c849388d0d244a441c60a8d73235238e47f386b11e4635ec8e88d71089e3c247308e270dc2337c0c28bc6a4e30a3c5d284811e2946c658c91b096ff30748fc91f7248a3f5c91084111b1e364c2ff8df11b3a30ec8d48b7f24e2250c87e8fdb15ba49aa938cc1d23f248842088d8f1b2617fc6f891f7248a367461d8fd723522dfc60e91f923ee491459f8c871b292dfe60e91f917522fa468391f516fe3ff491084111b1e364c2ff8c7f18f230e46af91311cf62a1c625926f99aa32448c54fd79a1630748fc91f523b645047eb526d900e3c5259fcee3167e3aaa935cc1d1a2636cc5f491f9244210446c78d930bfe37c48fa8d9d18763ff46a591a91bba2dfc7918ba91a3e497c2be92210822335435b80e3225a30e45e6829d1cf6002c5438e411896469c67985ed19223a646fa8c2d04a628bc73050fda4be1dc48d88d94a4d3315c7395265983a344c6d9914d183a47e48fb9265244210446c7926924be476c28391b11b2949a68d48c3aa29b30748fc91f51cae1a047f39107096e10f467d8bdd23ee497c91084111b1e364c2ff8df11afa3ffc5d2914d187236dc8e88ffd1bba35ec7918e7711d22cec3b685d324d21f348d491db0a0e46c435b8d79225a0df487e5269983a47e48fa8e570d023f9c8838cfb1d9e1f8c35b912ca29b2e9465c8955140241dc4418dd52299499e65784111cee398459d8c9300be061c5008ed2a4af30e492b8ffca4cb30748fc91f51a2636cc72b86811fce441c25b843d17ba2ea45e687cd24421044728873d167639dc7918ddd16952cee66888e920912f3691084111b1e364c2ff8df1196a30e46ce8ffc9a2730748fc91f70a9647d46898e3524be2c5420786371d2e272c91e8d94a363321c7e5c1bd20953f3e7918dc51bba391c6b98d710d6e064c8878cb3225a355412e800b23b33754833523d990e3b861e0904a98c3497c58a8c1d23f247dc207854b23ea344c71a86371d2e272c6ca8c870782412a689cc1d23f247dc92f8b151a26103c91084111b1e364c72b8cc918c249247708d0d247a099c74b8d73235238e47f3867b1e4635ec61d91d101c6353c8ec8fce9dc330748fc91f724be2c54689924918c23b8460e91f923ee497c58a8d1318c24974664925f162a30748fc91f717d6395c7e58cbb1fca3aec27a91d91fce3c8c31691111bba391c6b9860b23a22e847d6919b1086002c89690d11a722d3c8d84fcb999230748fc91f7244210446c78d930bfe37c46ce8c3b1ffa352c8d48c391bba3c8c8ec8fca9dc340849314fcfa47636bc4f186731fca3a3c6848edc9e133adc3398dae96cf2a7c843811916cd4086664923b20423aec75e880b19f63c2460e91f923ee497c55a8b15244210446c78a9f1e46353c73087af0afa371c33d89cb014e3e0c7b58fcf1d32094c6d3860c9e1335cc5d08d590e9a37547ac8f5d1a56002c1c88b6921a21f345bb8b731e1243a47708bcd198940863a58dd5247648842088d8f1b2635645d08ba31c723934896884323a1498e91084111b1e364c2ff8df11b3a30ec7fe8d4b187237740718d4ea49348842088d8f196e32ec831d1a918752d9e0528f8a9fcb1d2c6ea8c1d1fca368a8ecd25f162a48842088c1d1cae) (ReplayFast.packedGroup 6 0x2a7c6d18d7918b6321c55a83c11aa6412c6818de511da210c8ff904f13fa15dc61380531d221e146d38ef50a6137965ee8c1d23f247d488392210822363c6c985ff1be2379460e91f923ea441c91084111b1e2e9444591f31a9e457c5bf8de09bcb36745a582db1ffa377461c8d4f140221240ba8a1d062a3b3c6f28ec4a11747dc6bb8f7921163c94642914d19fa2fbc63e9221082234dc91084111b1e3c8c6a78e770816287492d8c1d23f247d48838da3141a3c5c18a89291aca36e42f48ec51e262d546048fb69a6f34dc60e91f91bba352c6bd8ffd1c8e47d4883925b143a2e7c1558f17064235ac6978c4110862d2c7158c38988344b42368b650c0a310269bcdc51cee32546ee8d4b1af63ff465f8e4718b23ce4640922108222e7c69b8843169633545538c391eee280465c90ad18ba464c83b4d37a25a11b440e8c4504ba2d2a78ccf39153e421c5638f7496af3a2c5ab4f179e2e2e3478c5185a30a36346f55185974a0aac78b51f3974a287429491f31cf12b367b68f6f1bfe153c67a8f1ca4eb152c60e91f923ea38d463e8f3915d2497c54f908724ea476c80f89011ef23dd458d8c85159a3dca914cf3915d230748fc91f524be2a7c843854b162a48a43058fdf1f5a461469b92290c163eb46fb92210822363c6c985ff1be22a848468df319be367461d8fa91ffa357c7318d1f187232c43708f8b225a324476991af11053ea669b92210822363c6c985ff1be236746a651859c6a49d48ed89011ef232147a6864b15423dd28d7ce411cab2e7487e4df39e722a7c8438df29a6f48a43058fad1e722a7c8438aa11be648a4305908d15423eb479c8a9f210e337c69b923b19763d0c7318e55065248b40038d8516a5395691084111b1e364c2ff8df11afa3ffc6db912d16ca372a69bcac71ee937ce8138ac71ee942365748f3918b2497c58a8c81156a354c5508a9f210e0644846843309563dd2846cfad1f562ba474985c3203948a6914925f215e2c545748c1d23f248842088d8f1b2617fc6f891f50a96423481e812b081e37cc74b8ea31c6a340c67981911e8633246b78d9d18763ff46a58d1f1bba44b46a7860508da13d469b508d95523ce48438c1d23f23de4914925f215e2ba4846854b183a47e48fa92351c6a3d0c68190871ef235dc92f8ab5153e3da46d38b151ed648842088d8f1b2617fc6f88d951b462c242dc8f7308e6395492f8b15036a183272acea3032239548d78cbb214a37543a58ebd1c7a333427a90aaa35f36745a58ffd1bba347c7918d4f225a37d473b860508da46ba93bd24b221348842088c1d23f247d492f854b18e633346648e771a2a11cc7b94d6fa44210446c78cbb2496353c6e28e471bea44b417f825d08da2e8c6b78f02a49732ec7a184f51fca3aea7a3cf43244210446c78d930bfe37c46ce8c3b1ffa352c68f8ddd225a3c8c6a7860508da37d427a8137124a3b146f28ed4a35f0bfc622508da4be2c5479c8d951916412a79cd2210822363c60e8e5713963ce48468db3245246bc92f89cb183a47e48fa908d1b6636d48578b15158e2a842838ae9153e421c915862d22222b147508f471b2a2ad43aa86c316161ae46d38530a35f3f9c7a191af24ba48ec6a78ddd169546be2838c1d23f247d48468db31b6a37dc79c8ae9244210446c78d930bfe37c46be8fff1cae46bc73189012456409c255920920363f9c66f924b065248b40038d8516a5492e61c8db724963ff4896836d1b3a097440e8b651c7d46be2838c1d23f247d48468db31b6a497c91084111b1e364c2ff8df11afa2b1c5508ae9153e421c5628f3718b22ad48d789cb183a42346d99229244210446c791f91b5e35ec6a58ddd1a9e364c2ff8df124be47d46da90af1e4637d42838df71abe1b848e78d9ca35f41fc63d91af20353d0e60e91f923ea0ba41338bc0a45b30749168da2a11b3ce48ae920d21193ce660e91f9158e2a842838ae9190247d454f90870a9638d48a0927518fa476c6fb890123ee3ce468a8c59157232145538c6ea41348842088d8f1b2617fc65e8cb124113e2e1949256a16730748fc91f519c239e486a8bc0a11b423460e91f9244210446c78d930bfe37c45638aa10a0e2ba46408e5724be2a7c84390b318f6398c6d78ac51e723cdc7c58c59156a314c6bd8d9d1572038c6a58d5f195a2e946ac8f431bba37546398d4f0e9646bc884927502ee49da859cc1d23f22b1c5508ae9190247d492f8a9f210e152c8598ab3230a04ac48091f71e6e345462c8b1b026a3ea28c2d1852166307472b926f1cb23f9c529850715d248842088d8f1b2617fc6f8901924ea31c47098daf1b3a2e946ac8dd523ca368a93bcebb09ea3f9a8d7cae9190230748fc925f210e04ac09a91af1e8d47963a5922c9c270ca492f8ab3183a47e48fa8edf19e6384c1948b9f055628048f24e1397822e7c6705185a166307472b926f1cb23f9c529850715d247e491084111b1e364c2ff8df11afa47d483f8c3923a2240460686b71ffa377493a924b1a9e367490784f51fca2f040998e3ca167307472b926f1cb23f9c84692210822363c6c985ff1be235f42838ae91ffe42cc480901924ea31c49208db72309485e236912ca48328041948c1d23f248842088d8f1b2617fc8fa9241225a485c5e082db1c2549061948c1d23f247d45d587e320b2))) (q (q (ReplayFast.packedGroup 6 0x2a8454f908723023e1a7c2c54b23ea345466084f119fa3ce491084111b1e3e147918d4f1cee33447e94f8595da497c3169087183a47e435c8f79153e2a845028f75162a4444863860b1f5633f479c8ddd1ae6391c6a58d7b1ffa3eb48968ba71c153f4e91084111b1e364c2ff8df11afa3ffc7e9912d192a36dc7268cb5126a05d435a8e1721da061c5c7915916f93f4e91084111b1e3fe48d48d7b1ffa2e747054ff9974e181464a80df103a400a7d6d2231f0d431e55a925ea4eb497c55a8aa1210e2a7c93a8d9524be431c58a854b183a47e48fa8fad1a2a2bb46898c6920962a2c0de862d210e3de4888867b15423fe45b38fdf05f2029c7e98f85081e3dac7b48a9f13c62b443398f5513ce3bc42fa8c511b4e098293acac71ee9431e92f862d162a36547b58b0b086d3fe692f862d162a421c60e91f91f5a3de48888fdf05f22a8454f8e9b0ce62b1c7ba4fada4be2c547b98c8b1b29368692e923b1a9e30ec6ee8d4a95a33a745688eb0a00b2e9c72852299d76300476e4f39983a47e48fa925f210e2ba479c9229200a368419b8fad1ff23ce45508a9f210e431c7d69275183a47e48fa9229200a3ce492f90871cd648a416e80bb24ea30748fc91f5200a19cc74d8a9f1e723da4914925f0b6e369c93a8f6b1b2a2c6455a83c10f2539ae7bc8e6b19163652863cac71ee93fe67ef8db3162a18b48888ea11ef236545848ff89b4330748fc91f52452401479c8aa1153e421c9158ac71ee949d693a915d241a30748fc91f5245240146808f3919ce2a8492f8a9f210e152c67e86b910ea281468a8f791eea2f746648da121d604ac3398ac924560b7486384cf0ba616140ac8cfb1d7638f46508cbd1a123a3c6828f1517162eac75c9032a4eb30748fc91f52452401479c8aa124be2a7c843854b1c6a49d463e83371c8a3f845638f7505ba2a7455a8fcd21f221d48a691891d0943e69148c1d23f247d4802854b1c6a2a8493a8c7d05ba3f3492f8a9d1f5a02ec19b8fe11e7243e47eb867318463a1287ccc1d23f247d492f908721f13f367d680bb10a63f3460e91f924be314c0558eb5218e2b4c43a8eaea1f347dc87c8f78a4532b1c914514196761612914cc1d1cae3f9c79c8aa123f248842088d8f1b2617fc6f891f5153e421c7ba92291a1a45046da8db31be6483491084111b1e364c2ff8df11086480c87d8329245a001c6c291faa1f72a7c5508f39210e3dd491084111b1e364c2ff8df11086480c906915f18723c8c7fe8d9d174a35646ea874b24823aec35b90fa9be737cc90c90fb01c6480c82c9210a43330748fc91f5228236d46d9920d1a1a152c90c925f183a47e48fa91411b6a36cc5998b1b16722f046f9920d1e7248842088d8f1b2617fc6f891751976435465d925f156a48347b592210822363c791924124963dc46a78cf318854356723912d08da43528bad1751b3a3ff468f8c39225a398c86a8cb101c646fa90ccd1517ba332490c8f191cc6038c9068cb1197646fa78ccebb0b0a0b6c8745229953e2a8479c90871eea240460e8e571fce2ba48fc92210822363c6c985ff1be247d492f854b24523c646d9915d241a2ad471290b30956407419b8e452312210c67992031c2643ec8af920f1e462f0468a8f7116364422859ce25183a48a46d98a9f15423ce48438f75244237cc87d90b322ea485c65d8ba5241a48842088d8f183a47e48fa925f0a963c8c6a78a1d24ee338458d8d14a42f391c90b50b3a4422a7c5508f39210e3dd47128c1d245236cc6f990fb241a240457490b318e232c465d901b237e495a859cc1d245236cc906915d1e7248842088d8f1b2617fc6f890d5225a347c7238ffd1e46353c6ce8a1d174a42ca920cf6d1ede48842088c1d23f247d492f854b199a332473b8d152413004462b91b6a2eb48842088d8f1b2617fc6f88d9d08da485282cd2210822363c6c985ff1be235f47ff8db7242d46fe0ac8901244210446c78d930bfe37c44768d9d169630ec7fe8ddd1abe347c7918d4f0aee44b450e91bf16ca34a287dc4111b1e33ec27a875f10f6353c6e28e771cc2457c62a88c118f6398c47690faa1ab48348ae8c1d23f247d45d587e319c2368c5e08a0d21aa3c5a859d27715ce42ca6f9d20d22ba32f4194922d000e36148fd4e25983a48a46d9915d153e2a8479c90871eea47e48fa925f1c4a37cc82c920d22ba30748fc92210822363c6c985ff1be247d492f854b1f5a038c90192191a2a2c6c8ba91091cee1d7c75d874b000e37546c291fb1f6941660718f232432391c8af8bc1225a280482c4df3a4be2a7c5508f39210e3dd47128c1d245236cc906915d244210446c78d930bfe37c46fb8df31cc648249208cdf242147ee5008b52a43348842088d8f1b2617fc6f89203241a45745ee9219245a161416d90e89c4b24045748ab304fe12ac8c48e2520393dc6906915d183a3aec3a58d651e2e28346d1508b85b640da78cd25f1e322c646ca4f19a4ea0cdc7d6854b183a47e48fa8e351cae3f9c9148db31e72497c8438f1921162af479c8f71164a47ec8128c891202214c0ac8f7d1f5a31f479c8ae9190230748fc925f18b22ad462b8d5318de413c4fe830f041a3d5c5698c26a3f7307472b8fe7245247ec7eb903d12020cdc7f181591efa31f460e8db31cae3f9c79c8f6b1ed22ba464091f924be) (ReplayFast.packedGroup 6 0x34547de8c8d24be11cc58a9227133e36548208e951efe199c62b8dbe9f7b152c60e91f923ea34545e0927513962bb492f8b151cae2a7c7de8d0d07be2cdc59c87131fce38d46bb8d0d2442104460e8d03244e42ac8218f392492001c7b48df9201535de6bb87af1aea1d8c6ca81bd20ba28e427d8da715c135de93a89cb15da497c58a8f391aee35d46798191121236849248f471cea48842088d8f1e46353c73b8ccd249539d69318d729f7b152c60e91f923ea34547a8925f24ea272c857854b183a47e48fa8d1517822c5479c8e57153e3ef42a58c1d23f247d491a8e35249248842088e750a9630748fc91f5246a38d47a18d03244210449318f231cee33346c480071bf2402a73acd731ed23c8c6c48ccd1ced3ef67f3862d0d7236546458b0b1e9635747c184051b4e2b826bbd221082242ac79c8c1d1a0a1d8c6d185b91aee1d2c7de8e751b4249046c78f231a9e37d44928a57122e331c67852419ae632dc9314d779b4238f2821ce3d1f5f16e46d14f51990649d44e58aed24be2c547508e971b2a316c6458f891ea23d3c82e8737061e3eba7c4cc5b162a2bb47508f8907ae22e482152639bba498a93acc1d23f2395c8fa854b24ea3f9c6bb9241221e3dd46819227246a38d465b904b221e33da825cbc12096152c60e91f923ea48d471a8cb7221e497c58a8f23221236240038df92015412e6ee92629eeb3dd42a58c1d23f247d482590871ef23b8471a8e5724ea3f9c920910f1ea9498e5a58ba11ab2375400587cd21a13d568be8f549eeb421c60e91f920963de42a591f51a2a3b8471a8e5724ea3f9c920910f19da3dd48109262a097412c6458d94a097497c58a8d950782412a770cc1d1cae49d47f39241221e35dc576925f162a3ce4910841123f247d42a58ee1183a395c93a8fe724822bb479c91f9244210446c78d930bfe37c48fa90870a96344c92f8c85162a36541e0904a9a2734547bc8d131fae31a46388c7f18f21f3464d8beb19fa443c92f8b152442104460e8e5717424344005873d1f9e3eac8248b3b199e39dc6bc82d12095326e6ce8c3b1ffa352c6af8c391bba1b846a7884919353b867708d1517d6344c6348c7118ce31e47b987cd17424344005873d1f9e3eac59d8e7700222b327b9cc1d23f248842088d8f1b2617fc6f8908718d231fc63c8f730f9a367461d8f791ffa352c6af8fd7187237743708d4f1092326a770cc851ee53eae60e8e5724be2f7c6bc83c120953f3e8cd8fcea4833ce491084111b1e46a461d854b183a47e48fa92411c6a48d492f8aed162a3eac6388d131a2a32147708d949f573ce46b992210822363c7d58d4f0a9630748fc91f5248238d491a925f1b2638e472b92751fce2bb458a911d246614a463f8c7923a235c43708849032640346ea88831fc944766898d15183a395c92f8c85223a2ef47708d78a23b30746d14f8995da2c541878e969fcb32447684fab8a9630748fc91f5248238d491a925f23623652920cf391ae63c8c91084111b1e30748fc91a91cae49d47f391f51e8649047d58f391ae648842088d8f1fca3e247f28c1d1cae49d47f38f431e7248842088d8f1ae644747e58d4e9f572f047d58f39244210446c78d7318c23ce43a58dd5244210446c78e4d23521adc8969249187648ec5a84c619f96353a7d5d249187648ec75e85b91b453da66b992210822363c7c4d2271f113f967b58c1d1e7235cc79192411cae49d47f38f43244210446c78d89223a353c27a925d1d7536267a192210822363c68192271b123aea7b5cf39249135de60e8e5724ea3f9c79c92210822363c8fc91f50a9634346bb903d0c6e38d46648f6b1a06489c9248cf7235235cc61d8d4f09ea3f9475d4f6b8a9630748fc91f51aee18dc71a903d1a1a395c93a8fe71ed633b488e8f752042498a7b5cd770a9630748fc91f50c6e38d46868e5724ea3f9c79c92210822363c7aa917d1f1235ca67bcf392492332491084111b1e45f49168ebb09ea353c6ee8e4723a22d2c4218ba11ab244b46ea800b1aa9498e67b9262a04333b45768d1318e23ce491d922d20413dd681e8aed1a2631c47ba511d99da2bb46898c711e7248842088d8f2352393435b912d1876408491d911d1bbe48b27c4cfcb1a9d3d566d0903d15da344c6388cc91e7248b475d84f52042498a8bec0071bf22e6c3e68b709eeb001c6fc87cd173639426bbcd0d183a395c93a8fe71e7247e48fa925f210e152c6bb8f7916721c4c71a8f751b2a45f460e8da30b7236547b68f6f244210446c78d0316163d546a784f51fbe38f27aad249244210446ee8d731a962d2c6bd8ba1217e35648e88dd518a61d2c6df90ab1c7945f61e0917c9fbf001c7e590c79bf249927e5d2210822363c8d48fe51875368691084111b1e3682855c4f50ebe42aa7bacc1d23f2421c7bc925f244e36540de917ca4eb30748fc908724ea155c1ef8f78a4eb497c5768b15183a47e48fa854b24ea1ae468a8f75244e344c6348fcb1b293dd6576925f0c5a49d48438c1d23f21ae47bc8a9f154228147ba840f162a444433d90c70ce63f7c4f18f5505f23e242a591f51a2a3dac7b48fab02323adc0558a5f122a31846ca8d09161615dc8dc8da70c19342658f8d0911453eae576925f0c5a2a7c550908724ea28147ba8b15183a47e435c8f792222182c7d590c71f0a)) (q (ReplayFast.packedGroup 6 0x33cc21b4d239966402c69190a49faf30748fc92210822363c8fb8fd7228e353c60e8da31ed6451c791923514a6340c93a8db317ba3ce491084111b1e47e472b91f51eaa48842088f6b183a395c6d1923514a6340c93a8db317ba47e46c78d930bfe37c48fa92251e12307493a8db3244a2ea47b58d0319662dfc66a8bba9e1336747fe8d1f19aa3c248968843187232d48989227222a3f9c005884917ad3d568d48e4d1af630ec5d285291116358c6b58b7f0642441c7f38f5509023a1a784cba9091642e41908d2f01be469a5bfcbdd16fd451e79c8ddd1ae6451c7134d8381563aa291acf6b1a0630748fc91f71fae49d46d98beb1e7248842088d8f1cae497c7b792351fce25ec6c18e271e46353c7848c1d24ea36cc9128ba9244210447b58d831c4e3c8c72b92351fce3dbc6818bdd24be430c73b8cd11b46120478a85d301464122784d1a91c9a35ec61d90c31ffa2e946ac919b0a5239dc6b588831b460c546e0912d1e1233ec38780ab1cc245dc61c4d49890235226c1cc1d1cae48d47f38f6f1ed6340c93a8db317ba4884208925f1946360c5d49225196630ec6a58ddd21863c8c73b8da309023c542e980a32091360e60e91f923ee395c91a8fe712f63dbc7b58d031fae49d46d98f39244210446c7925f235239346b98d7b18763c8c6a790c31ffa32e473b8c3901563c24896848b1b053c2679c92210822363c8d48d7b1542497c54f9087230225c47d691711e11360e2948ba517ba2fac6c18529174a34bc8cf8b611b81360e3188d630e9a0eac6b583211b8239e45fd8b4f1b0548d67b58d03183a47e48fb8fd724ea36cc79c92210822363c91a91f3244210446c78d930bfe37c45d48cb3196a30ec6ce8d4b1ffa377468f8c391a9e287485c8cd510860c848968d2f165947ce8d48d7323e6353a91acc1d23f247d493a8db3220e3dac68191f71fae2f7491084111b1e389c6a78a1d21fe42e41908df924692cb60d791a69ed7497c7b58b191b2948fe3f191ac9ed73dac92f923d1b2947ce92d8bdd183a47e48fa9107187618c48f94f6b983a47e48fb8f39244210446c78d931cae1dc47b58fe7247e2cb493691a91c72474465c8c3a965b30748fc91f70ee2395c7b58fe7247e294c7eb9222a4db48842088d8f1b2617fc6f88cb3196a4802783c3151a51488e60e92751b663ce491084111b1e364c7138f231a9e488c9128bfb235238e47268d7b23a23d547d68f072259488e60e92751b66496c5ee8f39244210446c78d930bfe37c46be8fff2446347c7268db71ffa49b46ce5223983a49d46d9925b1c4e3c8c5ee8f39244210446c7925f2446307493a8db324b62f7491084111b1e364c2ff8df11752489c61c8ffd1b3a35645bf8da2a44746a487f8d7b24453eb692f8f39156a48842088d8f235235ec57589711f5a36ba7aacc1d24ea36cc91084112446497a913cc1d24ea36cc92d8e271e462f748fc92210822363c6c985ff1be247d492f926d1b3a44c488a800b1aca42e4911c48b010a44b46fa922321c949b65d48e2b1baa35ac005832124da405a85fcd4b169647446bd90bea47f31fc91f8d949c4f307493a8db317ba3ce46ee8d73175248947134f6b983a49d46d98bdd1e7247e48fa91071ed637746b98ba9244e389e5a58da311160a3c71352279bba352c79c8d73196630ea7b5c771183a47e48fb8fd7244210446c78f231a9e3dac60e92751b6647e48fb8fd7244210446c78d4f143a496c8fa910717ba43fc85c83211bf248d27b5cc1d24ea36cc50e925b23f247d48838bdd1e7248842088d8f1ed631c460e91f923ea441c5ee91f7244210446c78d930bfe37c485c8cb3196a174c6ce8b3b1ffa39dc61c82e719122cfa7b5d1a9187618c48f95235983a47e48fa87cd222943fe60e92751b663ce491084111b1e46a461d8ba521fd3ef660e91f923ea1f3488a4bd7943a35946d5920517ae3b1293acc1d23f247d492f854b162a49d44e58fbd23ee48d460e91f91f7a47dc207927513962bb492f8b15244210446c78e5719923dac9138dc71d2e18b43d78d0d1fce3d546a78b2d09ea3aec79c917d1f953d5660e8e5724be47e47de91f7162a49d44e592271b8e18b47f3840f15da3a5c68687af1e723d546b952359c6a48d45e452279f7a3dac6648c1d23f247dc79c8e571a06489c68685571fce3da46c4922d1bba35cc72391d116962e846ac8dd500163554421912ca44f489c6818fbd1ed6332460e91f923ee103c93a89cb15da497c58a8e57215e3a8c6c58cf303223f9c7b48d891bba35bc5a54f699e7245f47b44fbda4ea272c576925f162a30748fc8e5723ea2a7c2a58d151f7a11cc6468f830e2648d47a84f839c6a3e0c79c90411b4241047a18c1d23f247d45e0927513962bb492f8b151e7248842088d8f1e46353c27a925d1efe33cc52b8df50ec635d47d78007218e3da27bfd2210822363c8208d4f24ba13d47918f43183a47e48fa8bc124ea272c576925f162a3ce47bf92210822363c8208d4f24ba13d47a18c1d23f247d45e08dbf183a47e48fa8bc1124a13d47a18fc712823b545bb8f129b7f38f42dc8da29eff37d448487631aea3ebc0038f691bf249926d0cd73196e3d0c6d092629f073f9c3168c1f07be1d8c7a88f4b1aba36547c184051616369c5704faf9e8630747d78e3ca083152c60e91f923ea) (q (ReplayFast.packedGroup 6 0x38d465b8c1d24ea36cc8ae920d17d233246d19225183a368c71a92751b662f745d4915d241a2f5478a85d316ee43aa912cebd0e9616146b2905aa237307471a85b91b4548be60e92751b6638d48ae920d23f248bc8fa4fd7983a47e46ee8e351e7235cc65b92751b662ea4723920d23ea210c5a5912d1ab2375400580df222948be75d8e3d199248ba605ce35196e307493a8db31752457490691f923ea002c3a590171d7638f46648c0b178138d660e92751b663ce48fc8e5723ea497c2a58e351fae2f0468a8b1b190a446c260922522361edc3b88c590a9630748fc91f51c6a3f5c68a8c8524be2c6c6418aa1241231fc62992670d72298c0558f4f1e963aa47d88c6f16ce19dc75a5267a412038c88d8c1d24ea36cc2a591f923ea38d47eb8d15098248249338e571fce496c6298d8d10862d5c286925f156a321458d8bc1244210446c78d4f1dea178c7d6910708e637fc3338fdd0f2548966ee8d73175248945a58f6b1966356485f92631ad63f9c19086b914c63ef47a68cf31d2a36527d6d2210822363c6c985ff1be214a43028fda9b1b307493a8db30a9647e48fa8e351fae345488d84c12412499c5e082e7087a33548834b57983a49d46d9854b23f247d471a8fd71a2a446c260920924ce496c5e08b5705ce10f466a910696af30748fc91f524ea36cc2a58e351fae345488d84c12412499c5e0925f01c6335488384730a9630748fc91f51c6a48246298fd71a2a497c55a8c85163637fc3338fdd086d496e79192210822363c60e8e5724be33a42be80110782353c73b8d7924b6102c5ed8cd316ad441e91084111b1e353c92d8c1d23f247d48838f231cee102c6d18a0d062a3c5c6c68ec4a4cf48842088d8f183a395c6798fbd1fce28740718d4e9f7b321492f8b1b15421ae453180ab1e962d9c74e5209a4be2ad42a58c1d23f247d471a8fd71a2a321458d8e5724123c8c60e92751b663ce491084111b1e364c2ff8df11f7a367461d926724be00442a58c1d23f247d471a8fd71a2a11cc7de92751b66441c6428b1b17823ce491084111b1e364c2ff8df11cae367461d8ffd2352347c61c8ba90f9a39ec0058d651f5a30745068da29f5b3eb45de8d791ede3c5c681925b20ae353c4d992689f5b30746d152679ffa46a473b8d1f187208a47b781151a8948267f386b914c63d347ee920919e62aa421b5209983a47e48fa854b1c6a3f5c5e092751b663ce491084111b1e364c2ff8df124123ff46bd8d9d23522e947b59267244a35646ea8d6b00160c8480b8c0f1e2d482688d8a53183a49d46d98d1f24122eac5d48fad2259482661c8d1f2236294c60e92751b663ce455092210822363c6c985ff1be235f47ff9209244a46a47d68c3b1dee44b47b590811a76005419191a6a41330e468f854b183a47e48fa8e3524be3f5c68a86b9163632145318f4d2236294c5e092751b663ce455092210822363c6c985ff1be235f47ff92090d6a32d460e8e571cf6002c6b28e951af22f6c7115209a3523eb461d8ef7225a3dac933908121fe34ec5ca801506463c1274ad25f183a0f046d18e95141a340c78b4f6f983a49d46d992210822363c7b74fbd983a47e48fa92751b66152c71a8fd717823ce49338fbd141a368a7decc1d24ea36cc7b58ba523f247d48838f39244210446c78d591baa35ac00583211f7a3c5c7268f6ea4cf48842088d8f1b2632e465992669edf28743f18d4f0d6e44b27b5cc1d2461446e92f854b183a47e48fa8e351fae34545e092751b663ce491084111b1e364c2ff8df11cae446c7f391071ed63dbc92f854b183a47e48fa8e351fae34547b692751b66395c88d8fe7220e2f0491084111b1e038c904925f0a9630748fc91f51c6a3f5c68a8f6d24ea36cc72b911b1fce441c5e092210822363c6b48f231cee353c92d8a1d081646146d14d69983a47e48fa92751b66395c92f854b1c6a3f5c68a911b1fce441c79c8d73196648c493152099876352c6ee8f231a9e39dc50e840b24b630746d18a0d062a3c5c4948cd524113dbe61c91d11ffa38e46ce8c1d1b460a3c69152099b723b127b6cf6d1ede48227b5cc1d1cae497c2a591f923ea38d47eb8d1522363f9c93a8db31e7248842088d8f1ed6315c6b48f231cee08a488c8c1d1cae497c2a591f923ea38d47eb8d1522363f9c7b58c57244210446b48f231cee08a493a8db3174a255465c923d248a46c46bc837d21021d346ea8f5d1a56220c08a8dbaa23330ec8d486b5196a3ef45438c4b16a535a666e8c1d23f247d493a8db3220e3ce46ee8d73169632d491890be9ed7307472b925f0a9647e48fa8e351fae345488d8fe71eda3dbc93a8db32442104466a8aa9236e48f492291b10d6e35e47b58cb51f7a1f345438c4b1ad2450c88c4f6b983a49d46d98bdb23f247d48838f39244210446c791a91c9a30ec8968cb906fa1f8c87f4d69983a47e48fa91071bba498c1be8b4aa47b30748fc91f524ea36cc72b925f0a9638d47eb8d1522363f9c8838b1b17823ce491084111b1e42b491e9221082242b466e8c1d23f247d493a8db3220e3ce46b48ddd1ae632d45a5837d217d48f66d18d79247a340c7b58c1d23f247d488392210822363c65a8fbd0f9a498c5438f231a9e312c8c14f6ba35235cc61d8d4f143a46126b4cd8f1e46353c73b8a1d1ad1446e58d911aa28f) (ReplayFast.packedGroup 6 0x347c7fe8d7b165e35f48378cbd15fe44a42088d8f1b2617fc6ca8a2318b23ee466f86b51c9a481c640918d227231d46af8d5d1a3e3ff46bd8aff225210446c78d930bfe3ee435a8e4d18b23654640913918ea357c903918d1402465c66f8b2f1afa41bc6488cbf197a399c7918a23164633545e08e77199a34f46549027000e34345ad4d5d9a5a3e048138dd51ad634346ae4fdd94022f126aec74b16b53ee668f8ffd192232f45978d9d231a335476188831baa4272646c6e12179481e5978d9ca1fb32f458290fd240d3f5e66683651f8e061c5828ebb1dba48a418391d724bf2fec8bd524d999a0d947e38187160a48bc75d8edd2452475c5fc8bfb249a45ec2669028a45f1c5431d9028a44b0a748024b5b960a3aec71e8cc902663cca8cecdd50e961d348c68c97197a2c146668c931d763b7491491d719822fec5be830722f52ace55987ff233943f665e8b051bc62cac5938ca71992332c7618d1520520d9468c8fc71c6f16e41748e3ca40f3aec914826723ad46364be8a6720512f0657f8d9505822c8458e801109e23c72733cd3d1bba454c7338d7318b22bfc6ca8c81227231ec8e88c751ae22d2c4aa8bc11a9635ec5cc914f1baa34ec4418015231a33ec19486bf029e465c9038aff225210446ca82c10ee62c8458e8ab51c6e380c6d78e7721fa0b746e2912d089e3b7a903d15315fe44a42088d8f21fa44b435b8ff0a31b1b846488ed09ccf399c5ac8c5917824632733cddd1a9635ec7fe91531872399c6ee8f271695399e421912ca1eb1b841398e6721e92d665828de316562c9c34186151e3d42ee3708955032642ec833518d9bba46345d08b4aa31b37746a58d7b192244c4728800b150e37546258cd52319437e3c58c9116ca2e9c728800b150e39046258b5921bd2f0657f8d9518e232dc89c8c811ae544562ae845f205147de57f8fe916de2ef46bc515da412288c73150ff9bd24752924c0ad03023c7a5d7ccb102663af28e9d1d30d7e053c5d74f398a7e2e6c80a520d9ada38e271acbc324eb44a472ed21f1b454886910912915fe44948f08e5d1bd247d483891d4a4273ff42369212a0d736745f6906a983b18ec38a8e5d1b4541466f88d9ca34b482451191a49dd731d41038eea96db32d45cd8c9116da32fc64b863112aa452c8ac874d07563754828800b1ec639448c88bf71ecd48269048c1d24ea36cc71a920d1e7247e491084111b1e364c2ff8df11afa3ffc8fa924921fe457468f8e4d1b6e3ff45d48d9d23ee002c35a9114a2bb38d479c9249183a49d46d9915d244210446c78bc1240e307493a8db323f247d45ad800b2449481e8d4920718762dfc6d14bc19c6a3ce49248c1d23f247d45e0922f24be152c60e91f923ea345458d8fd719e6482471a8f39244210446c78d931cae33ec6468c1d23f247d47dc8bc0991b38e46b991d11e46353c55a857d0652053c7f38e770d72323462b8e151366199c6ae8fdd239548be917874b1baa3ee490350ff983a49d46d98e35241a47e48fa90ff1baa359490390b91f722f0287fce35183a49d46d9915d241a47e48fa800b21fe2f048438c1d23f247d400590ff178238d479c9249241249d46d9915d241a48842088d8f1b2617fc6f88ba9202e44546078c1b1e2e36741908d6b1ab1421e9038d6b0642421a8fbcdd51ab1421e1558f16a1ff38d479c9249183a49d46d9915d241a47e48fa8bdd21fe4896912911496b7307493a8db3175238d45ee915d241a359478a84811b45446e5ea8ebca40f38d479c9249183a49d46d9920d244210446c791a9240e30ea7dccc1d24ea36cc5d48e351e7249248ae920d05564994710853f00162a1c5c38fb91b46446c8f48a5b16b618427ebccf31c6a3ce49249209183a49d46d9915d23f248842088d8f1b2617fc6f88e5723ea122c50e912d1fce2e7c7eb8c1d24ea36cc5cf8ced1c6a3ce4924920922ba483455092210822363c6c991f9153e421c8fb8bdd1992389c9118f2314a639148c082f9217e38e481e8c0b1d7635940038f151bf2417a85fce351e7249249048c1d24ea36cc8ae920d23a242fc35f8fcb1d753f5e5e08bef1fae307493a8db31c6a457479c8fde9faf48bc35f8c3923a23ff471c8d9d24ca466c005503da442104492f8cfb0bbe374c2788e76a413307493a8db31c6a45749068f39244210446c78d93241238e481e8fd724922d2c6ac8b7f1b4540f679c9209183a48842088d8f1c9a49d46d98bab108644b27ebc54b183a47e48fa8d1517823ce49048c5324be2ad491084111b1e364c71c8fd71e4649d46d98e3522ba483472b903d223631545a58d591baa1d2c71e8ebd19f631cc6668ccb1cee368c6bc8473151637fc50686671e2e3f74679912098ab3ce49248e34a07b3ce471a9249064235ac79c9209183a48842088d8f1b2638e493a8db31c6a48346ac8b4aa413307493a8db31c6a45748fc91f5196e482471a8cb7183a49d46d98ba922ba48340058a871aca364481e8bdd19923c5475e8bd51b4540f671a8cb7150e36449178cfb001635941cd8c1d24ea36cc7eb8f2322ba48346858f39154248842088e5723f247d492f854b178240f468a8b1b22363af46398ccd199639dc6d18d7908e631545068a8b1e2e37fc679849713662ecc7d38d5d102e14fc75f8e8116ce33fc7595209a22a48949328bc0a44b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e46b886e1187625540c99207229637544418c2d1402465c7268323225a3b446b98f231b2a0b048618e77126a1adc6a7511f9a5a3b7c35b89e91a9e473c6fa525f95fe44a42088d8f1f7246a46c98e391ae6497c88f8aff24be340c89484111b1e3ee48d48d731bae2c146f190fd239a2c7c57f8d95075a2c747558cfb1f7244a42088d8f23521adc8d74dd79bae353a88fd1d101c6353c88a8c3a9baf30ec88ac1a1007240a292fcaff225210446c78fb9235239346c98e391ae6481c92f91d1222a353c6eb8fb91ae62bfc89484111b1e44546a78d931c72497c8e88b051bc646a46bd8d951b5e3c8c87e91cd075a198c58f8b21163a33ec755911f1cee08a40c291971cc2129c01b8cf89baf335435b8c3b225a32e48408dd72339445657f91290822363c6c98fb91c72497c8e8911523ee31646ca91391ae63c8c1608b21163a2b7c67d89351cee2aa47014adf95fe44a42088d8f1f72393456f91a91af636bc7198fb915fe44a42088d8f235232449038c3b02ea2c1465c8e2b233635ac44191a116be3b42719caff1b2a1dcc679848b143a44b48cb8d3d0ffe3b7a92fcaff225210446c78fb9235235cc0718d4f187644548fb8aff225210446c78b2b164e2c146f18fb9235235ec7268d951b5e364c71c920721fa47341d68243163e2c74676925f1d563aa47198d0d10863f54896896309163bbc73c811906423ad46b58577159635c2719cd03033d445657f91290822363c5828de31f7246a46ca8d931c7235cc87e91cd075a2c7c58e911515fe44a42088d8f160a378c7dc91a91ae643f48e68d95075a2c7c58e8e331d5633ec9178aff225210446c78b051bc63ee48d490fd239a2c7c6ca83ad163a38cc7558ec110f22f145008cfb240e30ec0ba8cb91cce38aa917cd4f0d6e46ba88ad1d11782353c61d925f1d560dec754525f960a378c87e91cd01562f1457f91290822363c7dc91a91af639342948843225a484c5b2905297832c146f190fd239a2bfc6ca83ad163e2c7421e89f51d5546be61d8cb9235d399e6eb90769c6732447dc8d731e462bfc89484111b1e2c146f191a9240e43f48e68d95075a2c7c58e837b13ea30ec7548d4f12aa32e467d919b110641dc7688a01145e465c3878e609cf339e478b8bdb090240a27dccc81160a378c87e91cd18fa2bfc6ca8c59154e44e27eec28f06fa40a2903d207160a378c87e91cd18fa320457f8d9518b22a9c89c520795fe44a42088d8f23522e6461d50378d6a39427ebc95511164032567cacf203d463665e814f1d7543f655390fc96b3120478a4acf959e406a8d7caff225210446c78e4d225a46748d78882a1fb2dac87e8b59231a32ec7eb518d96b2463462c8aff225210446c79037240e3f747268e331f71481e81b8b59231a43f461c8ffd213a481a719cd5917463cae421912ca06f40dc6868b5921fa2cbc6be8aff225210446c78d931b2a288c6ea8f2b232e38cc57f91290822399c7918b59206e37547959197178239dc64a8ccd0e961d348c68cbf1b1e2c140718fb91a9e325c2ef8b7d24523b74798830724bd38ce8e8907f1c7248ac69e4fb996b243f47eb4bc197822bfc89484111b1e3fba7dad22b20fd3cae58282e904ce3cc281bcb59231a32fc87e8e671e462bfc89484111b2a0b045908b1d206e3f5c64b8f2b21fa2d647eb918d1cce3c8c57f91290822363c5828de316562c9c6668cc9199639dc68a90291a32222c7da85b91cce2bfc89484111b1e37546b5874b1c7a33ec88f8d4f062a3ee27dacfb51c66353a795d09d0e9a37545be874b192a3aec73b909f19f6380a7dcc1b71e5d3f5e62c8aff225210446c792071ffa30e47ee91a918753ed65ac918d21fa3ed281bcb59231a40dc6ea90fd15fe44a42088d8f1a7a3e049038ffd1c3e30e48ae91a918753ed659780e30d6e3ed281bcb05052640dc64e8cc919963cc4814813301161bf473650378e962d648c68e671e462c1457f9129082236541608b21163a3aec75e8baf19f62084798902917be40dc67e80a31d5a39da8c6cc5921fa2bfc89484111b1e46349038ffd18723f748314b59997e32dc5ac8fd7192e46345d08fb90e9a3754005874b21a2405c5b98f2b00162d645828cc924ca3cc2795cebd1e56148c5be4fd7965e367470f90fd165e36747fe8c391a3e30ec57f91290822363c6c985ff1fae2bfc6ca86d116462c7c2bb8c771ca6206c69e4fd79abe3354421912d22df2d9406f90eea00b037c8024fb9996e46345d08d589c1b2e6c7064fdd95fe36546408c7b2271447e57f8d9505822c8458e911ea1fb399c7918aff225210446c78d9505822c8458e90fd19f61afc0a78d4f1cee0e8470150fda1fa2bfc89484111b1e3fbc733519d99221e2c1918ec2a1fb2dac59790fd231a42747338cd5192232f47918aff225210446ea919d110639dc7618bc11fb943f687e8fb919aa2ad46488cbd15fe36543b9916f1cce3ee466a8ab5197a2bfc89484111b1e36542498fd7222a48bc8fb8d4f162a1ebc35b857d225a2d9419190ed19fa10da8b7cec319be28041919197225a25c476f8d3ca1fb367470f4fd7830e399c66a8c91197e32f47918aff225210447eb83651f8e061c50090fc9faf465c5e08e771fae45bc5de83651f8e061c6958f5d11063eec666924d1dba331426691c0a2df411c8b790289f73) (ReplayFast.packedGroup 6 0x3ce47988bdf2115466e5cd8cb323362bfe00587cd21a5408e68c8d14a11310446c791a898df31bc21b4fed962a242421b4ab9a412288c6d48c1723b63462637c5e30f25490e6cc907124862caa71dcbab19b2382a826cbe917de3472790d20911aa3c828fcd1f922ba31ec640904d1e7e38ec63782071571492692491f4a3d747ac8fa51eda3da47d2704d1f91c123fb424991ee9c131b14704854b2112373256bd1f915ad45868b091f4a12747e48495165a3ea31c48b250f1a3ea02b40c090f0a31f463c8fa5103a20647d26add1f523f2356a6fdd1f523f237ea834d1f920d12f2e5e591f4957b47e455e9022a1c347e487050a7a14e47d2879d1f921e52d168fc8b44a197432c8fa502ba05647d2866d0cd23e9432686491f4a1bb47e486e4d1da3f234726f7cdef23e9345668a91f49fb347e47ec4b01a3f22c02598d1f9166136a68fc8da89e8b47e47a24d519aa247d260bd1f9182d473630a8b9b202d43f66558e0ca4b3322492c4de398fa2bbc80f50a98ce642a443a8eb6a00f32148035229a4ca32dc5438d9124512b8e68b8d7d20dd47868fc802f03362cc2838d1f520e247846f491d49e573ff468f8f2b18713ca664b8ba11e5147de6cc8eed23c52cae8fc8fec9f732e6456551f5a3f21c9c8fa4deda3f237b2582c175231547e68fc8b051f722cac8fb90f717522b8c6f190fd239a2bfc89484111b1e364c2ff8b2f1afa36541218b231af636746598e2b165647dc7ee8fb919662ea46ea8d589c57002c8028e51225a337c3e68e2b20de465c63f8c5301563ad42bb915f1abd2c8e5b591f9160a3ee459591f721ee2ea45718aff225210446c78d930bfe36543688b23163e3ff470f8d1f225a037c8148b211872360c7fe8b211872038c5718d1f225a3ee457f91290822363c6b28e791a9e37747938b4a9b07002c80290d1202a32ac61d8ce51abe15dc7294b219f722b8c7fe8d1f225a037c8fc8b05165647dc87b8cb521bd40a67dc8ae31ffa347c89680df23f22c1459591f721ee378c87e91cd18e231fc86f8c389cf347e45828fb9165647dc87b8ba9091639e43dd889720512cae66a8b2b16422d947dc8ba71b062f1458e8b2696572c845b28d83178a2cac7dc8ba7163a2c1454781e71a623944650904505b63ce48eb4b27903a3c02595cfb9160a378c5958b27087e3c7a590cd83178a2c745908ae3165e44b468f8d9d1ff92c763e68fb896432c146f18ae31f7241b46bd8d4b1bba2e846598d83178a43f48e68aff225210446c78b2100162c746c18bc5222a3ee45d0914e963b2c7463f8bc12336353a590cfb9174232cc5828de316562c9c8688e311e3f14d478f5115875637540058fb9174232cc58290d11c6214d47cd4d83960a378c87e8b2f214e360c88a90fd160a378c8538b211f72473457f91290822363c6ca88d505822fc45d38fc91876352c3c58ddd1e4634f47f78aed162a430c7508e7713ea468c6a7511598723ff46ce8b1d95c62cbc6be8fff1b6e44b47938fb89f933ee45718fc917e221c47dc90fd160a378c8538d831c56473457f91290822363c6c985ff1b2a0eb458f8b1d1a96377488a8ea918f241946af4fc99af641b655f906c97e343f45828de3214e360c7158ae31f72473457f91290822363c6c985ff165e36541d68b1f163a44b468f91531ffa37746bd8d9d222a3aa460a8c7913ea357c6a78a3320c944567dc8ba11e4632d45828de321fa473457f91290822363c34088f71a9e445473b4b2195c62bfc89484111b1e18b45908fb921fa2c146f190a71b0618b42a38bf1196a2e6c34e8cf31c5634046838aff225210446c78e431fe237d41a780c11e06079c6988fc91c62394474f8bfb17012c8689691531fde37725f8caff225210446c791d11fde3772715cae31f722cbc6be8fff1c5636dc06f912c9b072c146f190fd239a2bfc6ca83ad163e2c7463f8d829c571ad47dc5115a22a28cc5f88e2aa2bf3ee48fc8b0521ee3832571caff15c6457c89484111b1e3fbc5978b211f72210c5718aff1afa41fc3e6919719be2ac46ca877312e23b7c69e4b2195c6457c5588fb916562c9c5828de3165e35f457f91290822363c6ca877310861adc61c907f1a9e3ff46ce8cb31742466c88a800b1ab24344718874d2492475c8fb8535232e1ffc3838edf1a79457e421915e95c73ee45828de321fa473457f8d950da22c8c58f8cb50d6a324466a8aa715521adc5718c911f721ad465a8bad160a378c87e91cd15fe36541608b21163a380c47b8f1d19f62f1467e907721da061c1b28b8b171e34c48ac90371c622df429a8f6695c72b8c35b8cd51f722bfc89484111b1e39dc85b8ddd1a9e2e6c8d150b799223ee435a8cb5160a378c87e91cd15fe36543688b23163e352c5a58d7b217636bc6b890bd18f234f466d90b695c73c8c6e28ddd16962e8485d8ae3233635c4672888318f2394c66d8c2ca34732447dc86b5196a2eb45828b2f1c2e220c0c3836522b2468c8cd8d3123ae36746d28bf701462df45c790449f732a9c5828de315fe44a42088d8f1b263ee471c90fd239a497c63c8d7118fe47448d48c3b18e239346bd8d731e46481c6ca87731b5e25543708193229632446ea8883185a337c1918a01225a465c558911f15fe44a42088d8f1b263ee471c8b051bc643f48e6925f18fe47448d48c711922)) (q (ReplayFast.packedGroup 6 0x44b45ce8ddb1bbe3fc26edce350822363c5a58fef1bb92b9674c8ff31c6a10446c78beb17de37b446a86bf0652353c8bf8ddd219a2d2c5728af31bb61c1c7024ae59fe638d42088d8f0d7e0ca48bf8ff1189a3ff468f912d17463a6431690b515c93a667f98beb17de37b41608e3508222adc48c8bcb1d3233ec35f814f065237148bf8e77187e376a74ccbeb17de2adc48c8bcb1d3232f46818c4d1ffa347c71a84111b1e37b4511877317ce2f8c5f08edd000e16146c28b6b1c3e32fc6488b5323f646747b18cdf226245fc8968c970e0e2ac461d8e9323522b546a04ddb9fe638d42088d8f0d7e3fc274ccaed1a792b966268ff31c6a10446c78ddf1a9e41b46b94c4d989a34f26a3c919156d31367f98e350822363c6bd8d4b1bba353c6c985ff17de2fac5f08c4d192e32e45198d471abe3b6c6ef8bcb19d646a45d6908b1dfa16ac5dd874d19222df2626ce350822363c6c985ff1be23672845d08b16222ada845d17915da2fac5f78ded11aa2adc62d8919212e3a5c5e4830f1a3234546418aab1e7933ae5f58bef1bda288c89b8df69db738d42088d8f17d62fbc6f68a2317422e948d48efd22c237da6a3cb991fe638d42088d8f1a9637746a78acb9972064c5658d471dd1496663c87c724b1377e5198cb917c62f8435f88fb1dba377c5dd515f8d6a41da7f9cff322be38d42088d8f1fde37745a54ff38c6233547f98edb175a2e6465c8c9717ce2f84807874d19223d8a7f9cbeb17de37b45118ff322be34b46fb8e350822363c675908b050232e47744ceb9ae23fbc6ee4c8d99223232845c2931baa454276dd15f1c6a10446c78fef1ae53ba65f38be30dc23ba27f9cbef17d62f8c5f08d0d1fe63bf4866917922fe2f2c1948cbd186e1d2c6ea91511fe63bf48b08be117d62fbc8bc8bcb197a34345f190cd22fe0ca461b80071bf23b6c5cd908aa2c32fbc5f5889522c13fce8af8e350822363c7f78ff2a11738d42088d8f1ca2422c8984edb9c6a10446c791a918753fce6868bef17d62f8c5f08ddd169632e48a88dd51fe6457c76d8e350822390c73b8ceb1c6a104476d915f1c8639dc5f78beb06522f2c6268c9115c933ae6758d031d3133ae6868e991bba2fbc5f58be317c231345e58b4b197a30dc6ef909c9fe71d2c8bf8b2f179607fc75e4e99992237746868bef17d62f8c5f08ae5179632f461b874b1baa45445a54ae598ae0e845f58bef1bda0eb41608c89217612dc59f8dff1a322ce468a4edba2be38d42088d8f17de2fac76d8bcb189a2b94597917f04523fbc74c4ae597d62fbc76d8bcb15ca33ec340917f1d32457c71a84111b1e3fba8bccbef17d618dc3899022989b20bc55b4e999bba324c58f8cb916952b965f58bef1db62f2c649915f1c6a10446c78ded075a44047718fef21753bce58b903ea203321c55b50bb9bba352c6bd8c7118fa31e46b98d71169644c485d4b2f97de2fac59750739c6a10446c78d930bfe2f9c5f18d5f1ac241ca76dcbe1197a053c5f18ced19263b6c61b8beb17de47ac76e8d0322be34b40598efd1ab62c7c8bf4edb97c22f945df874b0b0a3eec6958cc51db5457e5f58bef22be45fc8808bcb197a3bcc71a84111b1e2f8c5f08d930bfe37c45728e9917d62fbc8808bcb15ca3bcc6768e350822340c61d8d4b1bba31347914e999d3230ec6ce8d0d205643346a591a91dfa37745d491311ca23c8c5438e771b22053c61b4e9997d62fbc8808bcb15ca3a6461d8d4b1bba3c8c66a8cfb17d62fbc8af917f22022f2c65e8ef319da38d42088be117ca2efc73b91791926220c7f981869d332fac5f7915f22fe44045e58ae50afa32f4779844f1bda26bc0818e3508223a6466a8ceb1876352c6ee8f231cee324c0a78ddb17c62f945178ecd23923b426edce61156e2c6481f8c8b1a2a34640898eb71d62337c67e8dda989b39dc6498cbd17c62f845f28bbf029e3b743a585851fe73eec6958cc51db544065f58bef1bda449455b4ae5a2be45fc5728d0317d62fbc0ff8efd23d6356c69e4ddb992644046ed4ae5a2be45fc572895519723bcc2278cdd17d62fbc6f689af1c6a10445f18be1177637543a58edd1d7a33ec038814f1a1a3fcc73b8f231bba352c6bd8c4d1fba3bf41af8d731b5e129c16e8eb6989b38d42088e771e4637746a58d7b1ffa391c2be844f17d62fbc6f689af02063a6435b8253156e44b46268b19207e0bfc6458d151a32044c7588cfd24a92b962278beb17de37b446a8ae5174a3bf458a90cd1fba3a82779d15f22fe2adc2d28beb17de37b41608c3e971337545c44fbf9baa34345c4c74b1d79457e648915ea1af2f8c5f090d6a2bf2fac5f78ded0d6e33548af8e350822363c6c985ff14462e245008cd522be33b45f38be317c22f0c5df8cbd1d86220c0c383651f7e3f1c76e8c3701663bcc64b8cbf1ec52e265c48cb5195e32e461d91a91abe44dc6fb8d3c971337c45008be717c23b0c44181871c822e2465f8f629713325c5c48b8f1b3a2c9c90a4b1f822a376c26b8d8523f5457e5f58bef1bda0ca45e59125156d435e5b886eb21ae2a1a7eec139156d42d65f58bef1bda235458a8af1216a3a845a0916183f6408a89bcbeb17de2f2c89b91609c5704dc591c653243536567fe8d1f1872210c8964b2f92f6298c811508b9b2617fc8284ca3977e002c57f8ca30f9a) (ReplayFast.packedGroup 6 0x2fbc5f58dd522d6002c5b98d1099c738d42088d8f1b2617fc6f88c4d108630e47fe8d9d1af63fcc6ee86b71a9e35f483f8193195a338c71a84111b1e364c5f58bef1bda288c5f38be317c23ee41d58dd51c321d2c736907319ca38e457784ab231e407447d8d0d1d793fce626884323a131366488beb17de31345e58ff31a9632f45728efd197e30ec64b8ba503fe455c6ea909a9fe72fac5f78c4d179632f45728efd1fe638d42088d8f17c62f845f28bbf1bba353c35f817507c63b743a580070b0a3eec6d58d851a5632447688ec316be3b2c5bb8ffb198531366268ff31c6a10446c78d930bfe2fac5f78ded075a3b346488b17192232fc60a8d0315ca3bf464b8cb9174a25548568bba962f2d2c61d8ddd1e46353c58b8849126a291441f913122fe39dc7308b2f24b2494258bcc4d1b5e3b345728efd1fe638d42088d8f1b262fac5f78ded075a0b045118f231a9e212449a8a4522fe39dc7308b2f218649646968b9f245638e458b4ecd9d9a31347fe8d1f15ca3bf47f98e350822363c5f58bef1bda1dcc69e8b9f169637748808d4f1fde44c40ba8ec11c0e220c1b28e1f1c8234c472a8e7b225a290409f8aeb156645fa766cc151a062b9477e8c9719722e944aa8bbb17de2fac65f8c9122d530566268ae51dfa3fcc71a841117ce2f8460a8cfb1d9a325c65c8ba512aa3f145d691311d82220c0c383651baa3d8c69891df192639ec6e28e77148223dc8bf4fc59f8a3b344aa8ae51dfa2e9465c8c97182a3fcc71a84111b1e2f9c5f08f231a9e477c3a68f590c62373c6498cbf1ec5373e2d58cfb1c6a10445df8e77198623dc6e78a1d22fd3f1660a8cfb1f8a313469e91371ae544067e28c4d1c6a10446c78d93220238e2766cc1519f63f147f98e350822363c7668d4f1bba2d2a7e2cc7118fa31e47e24ecd9d9a305467d81751d8232d46738fc5169631e46ee8f231b3e321c55b4ecd9c6a10446c78d93169638e46269100a26f342c89b8beb17de37b45118ecca203342c89b8beb17de37b45118d3d1d9b2ba45678dae9d8332d48af4d9f989a44c45728efd1752305467d8beb17de37b41d68e3517c62f941b289671a62367c73d8d0d1d821a847308a2f105a3b3260acc4d1c6a10446c78d930bfe2fac5f78ded075a2f8c60a917f165e44047558ee318e231e47348fc51fe638d42088d8f17d62fbc6f682c11dd23c8c6a789351cee430c7f74ee992aa37746b98d711dd2064c8ec82929cd32d2c61d8e391abe44c4370836d1cd13f167e28c4d1fe638d42088d8f21763f145728efd1c6a10446c78d9302ea43d45d28acb1ae2457c71c50f5989a38d42088d8f1b2617fc5a58c3b1c72357c89886e1178d42ee6a78ddd1ae635c45a591310dc225545e34fc5989a2b9477e8ff31c6a10446c78d930bfe220c1b28dd51f8a34c47748ddd1c72353c5d491311a22477c6b08c3a9dd335c45a581931dd142b66ea9156982b2adc6438eab182a42b45728efd189a38d42088175192242ec79190f515ca3bf460a8a1d190e42b471a84111b1e364c5f58bef1bda0eb41608a2318ae42540f18d2d1bfe40fc5cf8cfd167a351468a8d1923b62cfc71c8c79162d43d673b90f51c6a10446c7906319722c7a85dd0ad182a32446438d0b17d62fbc6f683ad1bba42ec7278d4b1dc62d7489b8d731bb230ea87accb5175244c45208e7b1c3a450a755cd0b17d62fbc6f683ad18fa44dc7714b179ae22b2c5a54c15990e42b46858c4d1fe638d42088d8f17d62fbc6f683ad1b8a353c6ee8c151fe638d42088d8f1a9e321c8568a2f1922393a60ace61182a321c5f58bef1bda1ac468c8d15162e2aa481f4c15982a3aac89b8c7118f235cc6b8913121e9393e6858ae51dfa31345f58bef1bda0eb485d8ee31a1a44dc6b98cb5175244c47278e7aa15b3fcc71a84111b1e2fac5f78ded109242b431183611b8a353c6448e6121161ac455b8d1903c63bcc68a508b9bba342c5728efd17d62fbc6f683ad182a3aac686913718e231e485d8d731ae22d2c25e8ba91cf6064c0058dd5201d2b965f58bef1bda38d42088ae51796422c77d8beb17de2b945e58e99189a3ff468f8cdd23d637b48668d2d1bf644b45ce8f5317d62fbc6f688d517922c4455b4f539a32345486d8cfd1c153bee8bf8efb156d422e5f58bef15ca2f2c8bc8c4d1ffa347c66e8e350822363c6c98ded14462dac70f8c91211644b43c583231ea634f46268b6b1ffa347c845912d06461e2c70f8beb17de2b945e591791a0e3fcc71a84111b1e37b45118bc3177e2bb46a18b9d103a39546228a8f002a3d646258db91f66330c8ce8bc71df231c465a8b5f159e3b2c6ed4f53a2fe43346968b9d1caa382c915801519fa312c86d919d2316345465a8d191c7219cc2078f531ae143365f58bef1bda2adc1e090969bb7353c6b9508b97d62fbc5728bcb22f23a646f688d51826422c6965225996a4892609caf3162a304a572cae5197a2f9c5f08ddb22fe433464b8cbf192228047b18955030e41da866ce3508222d2c6ee8f2315ca376c8bf90cd197a3a645f58bef1bda324458f8e77212a2ada866ce350822363c8668ff31c6a10446c78b991bbe3fc2866cb4b1fde37726edce99189a3ff468f8ff31c6a10446c78beb17de47ac6ed8beb17de433474c8ded11aa2c543168ea115da34f26edcd2d1bf6))) (q (q (ReplayFast.packedGroup 6 0x30cc8e88bcb0822038c6298d55215635cc6478ae923f2498263bcdad18ae31da5e5d15323a2210c8964aa5a41245fc7918d4f1f4a308473b916b9866104263bcb891b1e36b42088c8f23aa2bdc6ff50cb875a482277ec8d5241143264d7920897130b0490452018fd248228bfc4932411435e511920897cf1b449044e4d848648228c7c7732413482469e4c4d9ffa484c68f8f05225937b66fc8cb5206d493e318924e9c6b32dc30a8e5097df18c45f78be11966325c3a68dd500162f8c8e691d697df33548334beba3da44a28e6cdd5001632fc30a91cd16e6434a5f1c683201547366ea800b0e9a33248e6827316f92f865f08be317d62fbc71a8ded0822090c4d78d8f1b2617fc6f88d7d1ffe31348c78e4d17ce342c65b90d722fe48048968aa71a3e391c6db8ffd1e462e240718d7b1b3a43246a78ba11dfa23ec84d8dd50e963b7467d86ef1cc241bc08c90cb118234b463b8eb4a40348045f38b6522d548065b5920115522a947268be71a162f2c8648efd21ae45fc6268e350822363c6c985ff1be22fac5f78ded092636745a58ffd1c3e377461c8f231a9e2afc0908e771ff233f47f7862d1c5d2afe86b917f189a3ff461c8119154e39345f58bef1bda090c7638abe97972f2c5c280e31c9a2e9c5f38cb71c6a10446c78be317c239440058a871baa364475e8c3709f2353c6ee909916952f2e06f8e4c970b39345d38be7196e313471a84111b1e2f8c5f091d1170a3774728800b150e37546c88ebd186e13e46a790992401435e7268be7196e463c6268e350822363c6c985ff1be235f47ff86eb21ae39345f386eb196e33545c48ba7035e35540058e4116ca2c9a86bcdb723a22e148968ddd174e355486b800b09ea37546a7909924012e267268be7196e463c71a84111b1e364c2ff8df117c62f8489680e31a3e391c7fe8d4f1b3a23ec5d08b8921352f9e5f38ffd1a3e463c896881d16d638d42088d8f1b2617fc5f58bef17963ed45bc8c3b1c9a2adc6558d5f19422f9c7fe8d1f16963774791918f225a2e9c5538aa919aa37b41218bc31b46387c06f90030aee33f463f917f188a39dc173913c98ff31fc05581191d692ade5f58bef17963ed45f380e31c6a10446c78ffd1a3e2de45a58ddd1a9e463c8968aa718fe39346f68243156e2f9c7fe8d1f231e44b440e8beb17de2f2c7da80e31c6a10446c78b79169637746a78f231c9a2e9c66a81af01fa469c0f38d3120563bf462291791ced2ade8bf80ab156e3bf42458d391c3e2afc08c91bc9a7339348c78ffd1a3e44b45d38cd5028a34e469291a6956f2aa45f58bef179637b484b8ab6a05729046aa4b799c9a463c8368be79af6352c6ee8f231c9a38d42088d8f1b2617fc6f88d9d174232cc64b8bad19aa2f9c5f090310e9a3d8c69e8fef192a2de473b4fb5989a463c71a84111b1e364c2ff8df11afa3ffc6db912d18723ff47268f271b392e168c78c4d1c6a10446c78d930bfe37c46be8fff1b6e44b406f8e4c9a4f2e8c69391b2a2d732ec64b8cbf17de2fac8b59098a403313471a84111b1e364c2ff8df101c64802726cc4d1c6a10446c78d930bfe37c469e8e4d170a3fbc7da8e4d1a7a463c6268e350822363c6c985ff1be235f47ff902b20e645fc5cc8e4d1a7a20746758d3b002a44dc8e28aa518b22ba46408cd517d62fbc6f688d51446458458a8f3d061e04d4751901d19e6337c78151c58fc63bf289bc015103a2e6466a8f0316ea3a0a675ce350822363c6c985ff17de2fac84c8d3f179633ac6388cad238a44da815d12d1b6e45748374fb59f6a30e46ce8ffc9f6b38d42088d8f1b2617fc6f8915d1b3a36ba5c2cc4d1bba2e148e850739c9a34f46268e350822363c6c985ff1be235f45f58bef1bda288c839902b1f69393669e8cd5231e313471a84111b1e364c5f58bef1bda235471c91a91c9a35cc8e88d7b225a3c8c7f780e3155220745ce8d4f187636bc5648b651ac21d341d58d3b1eb634d47c98015198e3a0c245841901fa3bf4808917f185247d26b0cbeb17de37b484c8bcb1f4616ac77e9097156d31de71a84111b1e31dc6b08ce31a9d45ae6e58b7322d541ce5f58bef1bda288c8158e8c970b37746b98d4b22ba2e126b0ccb3173638d42088d8f1b2617fc5f58bef23d631fc63b8bcb1ac2357c8398b471c323bf41cd8fdd1c52356c8bf4abfa31e38d42088d8f1b2617fc7fe8abf1a3e30ec8968d5f0c0a45ba671ccb31c6a10446c78d930bfe357c83982810526459e6ea9166a31f463c626884318723ff471a84111b1e364c2ff8df119c633546ce8c95192e2e648188cbf2159463e626884323a238d42088d8f1b2617fc6f88d7d17d62fbc6f68a23231e31344218c391ffa38d42088d8f1b2617fc6f88cb31b39463e71c8aef2406463c255907e99c731346718f231bba210c8e8517997d62fbc6f683ad22f2351c6184ce39c6a104473b8ce31a793bae5778eea99c7338c71a84111b1e364c2ff8df1189a210c61c8ffd1b3a33546268c391ffa35ec71a84111b1e364c2ff8d5f1db62fac5f78ded1fe637c46be8a2320fe2efc71c8cb31c6a10446c78d931fe62fac5f78ded14462efc71c8c971bba40c45bc8fee977f31d46064b7997c232fc5f3874d1ec62de45b98dd500162fac5f78ded05822efc6888e510a9a3d8477f90c91482430c8bf4d11997e) (ReplayFast.packedGroup 6 0x2f545f48e431b5234645ee921d1a7a2ff45fc8bff172a2b9c60e84f517a241e465b8c2524c24144795526181fa3c1a5dbcbe11cba1d2c8fe8bd51c862ca45ee9129243a2ffc5ca8e47176235b42ff8df11b3a3ff461c8843242640ba5eacbfd17f22ffc5ee8be9172a2e344b98cbb12fa39243a683ab1baa35ac69d8bb91f2617a43a583b717a2330427a8b731b962dac5f78bd504f62eda83ccefd21ae103c576812b112a3a8c80e8cf319be3b3a8ddd0d717a246ec65b8c47184a22546fb4e439cba44a45fe8bf9171a2b9c6198e4320d741ec835916ba2fe2bf457b916a9c8f37749048fef1c8e3992721c973197625f47248dd50e96390c27a8bd09cbb39748944e5b92fa2f3465d875f1cb5329e441874b1d86329c5e84e479f4a36b2832d0d71a7a2ba46c08135241234f45748c81156a46ac894504797c22f6c7b24f3597c20aac79a4ea59b1e30bc20885b71b313dee9048ddd1fce36648cb9127082244947bd50e784ba469a5a0cefd1d422d046ba4f1d971245fc62b8ab5153e323c5458b1909e230fc3c98f1d18de25dc6d390e719e943165c48c6918ce37fa672ce3916952ace8c78ab29e473c8c6ee4d4d97c241a44068db29ae732e44aa81870e9a30b45ae9066a14348246408af1214137766ee8d3d1ae635346728ddd1a862d2a6a6d1d122ba35346a58d7a9b372f846cd8e56a27f1e2c72a8c91227e005289ad0d7226935ce8628d72a2c71e2c8b150c599ca37747938b4a99cb34f46728ddd218a2d2c65c915112aa3a946ea8883208e43146ee8b4b22a237544418ea512aa32e48af50479ae646946b886e119223b42752cea519ca37748628623208e35c48d28b6d1ae53a96752906521ae463c5c4920917c24314752814f0d7e342c8a8874d19f6391c8968aeb19ca2ac46ee8cdd20f246946b8904724c2406480e8c6918ce352c6bd8daf1dbe2ddc53a8aa91b8a47dc5f08b8920d20a546198dff23c547de7f391f71cae2af459c81911a3a43ac5b7506597de35ca752ce47225a2bac6728ddd1d4a2f8486291511baa002c3a68d3b12aa2e6465c8c97175a1ad4648903720ca46445fb8b7c9d4b35cc773926192024982773d0d72032407463e91271fce0de42d38d50a08f43148a88dd511062554648918a99cb2f847238ddd218a337c6728d73175a2e6c65a8b4b192e45444aa874d1baa34ec832800b208e32448c890371ec62fde5fb8f3499cb44b42558daf1a9635ea862cddd17952b8e8938fe6a28f32f465d8c4920fd442e9008d8f185e10448ea8af915fa442a893cbe1182e395a656cac120dd47865f0917f18662e9460c828f23c232b48f08c331a16449c8f08ff7225a2f848bf91e1051e30646198ba5228e47845f68be11a160a3c4458c33174a47c466a8b2b209a358c5bf90f715c62ae469e5147a0e22b5c84d8dd51ad6451a893cd9917da0a3c4458bbd174a48846b68cd51ac635ac19084811dc932b68388ad7213632b46ea8d6b228e3662772cbe121ba287478b4cad97c230cc86e828f174a426c6ea8d6b0e960c845f68b7f1e62120471b8f1509ea2ec46b6514786422fb455a8b1907822dfc7988b2b141a1ae48a38f169fef2e245f090711b260a3c4458bbd174a09746b18d6b17da430c9108dad1ada0c546e051e197c2435c147888b18662e946d78d7b1a9617fc6f88d7d20de44b412e8d63075635ac70c91e11a1a2b5c87b8ff71c72300c6038c011a7a37dc7978d5f16be32b477251e191160a3c5d285ff1be235f4837912d04ba358c6b583211baa1d2c00583ab1c3230cc6d78d7b1a9647846599004a3c338e48f08d3d1976449c5f090d715d237c46be8daf1af6337c23691a51b32357c8348821203a431471e8ebd19ca41fc01d8c9d1dcd449e24091271b95478686b907111160a3c5d285ff1be235f4837912d04ba358c6b58321153e2a8479b8c331b5e35ec6a58ff71c72283469e91e118fa37dc5748f15203e357c5ca8cdf195a372a7fbcbe11b5e35ec6a58e39157234f2733c9551972399c81850ffa41243fc84b8c18a107435c2958de2954b2464894503b9c3644a26cdcda923f3413468c51efa2fe47ba721cbe1186a395c3a58e43186a395c67d875f065247e46cd8ddd1695390e71b8e4319763fc47984e6d904239b26fed20916221d046fe4ff19992099c75d4e4397c21d2c71b8e4304ce3cc2721ce430e9638dc7f884111b1e353c5f08d930bfe1d2c7988cc91d76038c6f892029fe345fc8ea8af715fa41ec6ce8df10bfe2fb458c916b956a0f043c94e439bba2d2a6cdcd9b0782390c63b8c391b263ff42ff8df11b39366e6cd8c771fdd42ae0718db69c870f040718c771a9d47e665d90a51ad60c845cc875f186a395c0058d3d23f2390c3a081e31b3642ac83c916a9c87482465d90a51a7600546b5832106521d7c67d8c771fde41e46ee8c331796104412e881d1c863fc473b8fa51b661f8c7374cc197c232ec64b8ebd0b7220848eb8cc116f92f565f0874b066a2f548eb8cc91d792f565f0882117aa09048098611170e40ec8eb51f9a41245fc900832910f61d7c4c78cfb186a395c55a83c118ee364c8fc8f23154a353c6d980e30902474478b8cf30fc625b43b7908316e230cc71c84111cc232045748df523561adc1878829225a3fdc04f8ea4a3f32ad458c8a9f0652263c62d90791bba)) (q (ReplayFast.packedGroup 6 0x466a637d17f18dd3fb68bf8fec95732f8455c50c9a19242a2568d0c915a1378e86b8de2959f435c5674f899dfa3e228c4d18f2311360686b8d80a00f401c9044bc99dfa2f226fbd0d71bed491e9238f229cc339847914b8997c2487286dd0db2411476e86b91daa457435c91551aba356482256bcbe115ad43068609208a36f2e248db4c3f971230fa861cb892185448e8919208a12b42549045061a0c24822892d1252411425e84b92089b173bf46c54fa59f4a48228cfcbe1233d3a3686b8e8c969f2f845a79148a1b32e2486c509397c2424a829cbe120a53fae7f59208a1ef2f8487b51b597c246d2857cefd215d44ce86b91329b832f846e04c0da1ae30328cad18f232943968c790e4a0d32f848345117a402445a632cc65241144868bf9120a21b45fc88651119dfa4442870cbe121c143ce5f090f2968b2f845a24eed97123bb2813d0d7204d3e768c78edea1c7438c90450dd97c24372586d0c916193b8e5f08d1ca07f40fc9044e73971239ca6e1cdc31e4539de73b8f229aaf435c6ab4e71a1ae39c27f7cfef1bb939967328ddc97eb2f845fa4f3197c23cc2799cbe11e653e6e5f08f9aa3af2f848eb507597c241d2796cbe11e5938b65f08e2c9ecb2f847b24fc197c23f0279dcf3b241137d66fa8f229a9f353c6ee4da997c236a283ed17f20f948de8bf92369e833d049044f499e92482279ecf3d2411309e5f08c16a13f427c6ee4af5a1ae2bd260fcefd183d371e77e8dc6984345fc6104e15971238525f3cbe7184d374e8648dd2a03f435c80f501da1ae4072865d0cb1dc5406e86b901aa033435c80c4e43a2fe0982570d17f15c137368bf8530987b45fc3c94e5397ce394a6ffcb891bfd3ade8648eb69d6b393475a4eb3a1923aca758d0c91d613ab65c48eac98db2e246364ea9a1963aa2751cefd1d453a8677e8ea09d3b432474e4e9ba1923a6a5c6d17f086d3a5e77e8e969aeb3bf46ba4e93a31e3a4a73ecb891b2635b46d68e7d18ae0e845958b391c293f6e77e90d7241234b45748c8118b63a5c0cc830f20363cf46348aab207d34166ee8a1d0fc6399435b912ca47316e491c8e48970f2fb42ff8b871a0a3f6c83d4d0597da17fc5c38d051be2347c6ce8ffc9a0b2e4c81d8d050e0e44b46ee881d1fde2e545c68cf30a8e1a747328c2f236622ec09b8d2f243534166ee8efd17262cac1ef903b23aa3fbc6968aed1a0e2b9c60f8ea11a0a1d8c68191291bd230bc5818c3d14b637327edcdf11b392e1e6ee8be117da17fc6f88d7d1ffe3fbc6968d0717262e545c68b870c623f6c67985470e0e1a747328e43185e14a48cf903b117609ec09b8e83243644b46b58f9d1a3e454c8a59067185636dc71c915d1b613f6e6ee8efd0c623fbc5f68d2d15da341c5c98ae71fb63bfc58191289dff3bf4558863117da17fc6f88d7d1a5a2bb46838c5917262e345738beb1dfe1d348a58b9116563c441878c1e9fb7390c8ea903b16560f7c60f8ea11a0a1d8c68191291bd230bc5818c3d1b9b032c77f90710b7220cc09d4e438bfe37c46be8d2d20f632b46bd912d1a96350c8428bfd1e4e38e25fed0d71a9a3a325c8c84321092e4e5f08ddd172a2e4c5c88ae717d22ccc5ee8bf917fa34f4894921d1cba390c6cc8a5b1b9a2f8477e8ddd1c86366472e8d3d17ba44a490e8aed172a2e34573840f2222155c679862d0a8e1c1c34e8e9717da3fbc7328c2f1a0624642ff83150ae609ec8388df1243635ac6978bcd23663f6a6e6cd191b36373483d916b20d635ec5f68fef1a9617fc6f88d7d195a36f46ee8cf30a8e1c1c6938e649b7b36f486b85ff14b62e3440e825d22ca432457b8af9172a2e346ea8d3b0e9600547808cdf161a3a6c67d90a719762f428b2d03120ce459471c4dbda25a442c065827b1086421465c915121461d343708c9116f9349e89681a11a4d33a677e917f1a7a18b48888d191b9a2bdc57e8ae09c873bf45f092091bba44a45998be917ba487469e8e4320e224645738bc91a32373484b8ce91cba2e348b5906b20c2078c7f78e651b5a102c0d083150a52493c6de8eca9c872f8472e8bdd225248747218b2917aa3714720907917be0ca43af8e47176235b42ff8df11b3a36525efcbe11b8a39745ea8d3d17ba48745f48e431b5234645fe8bf917fe2f7c6f88d9d1c82365465e91fd24d647ea6cacb95171a3cac2368cd5164d41e65f08e5d17aa2fa47218da91a322f7490e8d3d17fa2fe45ff8b95183a13d49308bdf1be236747fe907919ba365283cc4f5240630e45e880071b0a47ea5efd0d717be2e4c5c88b8d15ce001c2c28fc71bf2250483c8c25196e38347288b7316f92f7e5e88c71196e309444a8d569b8b2f8472e874b23fa2f547218b2917ba44a490e8bfd17f22e545c68dc517be2a3c5db8ca117a21d7c7238b73176235b466a85ff164e37c46ce8f2a976f2f846ee8bdf151e37143a585e912220b2c72e8bd517d2390c6d48d191a7a2f7490e8aed17fa2fe45ff8b95171a2b9c5db875f16c63b5c5e890791a062da465b8c25168241446798f13189a10046274bdf9b8a24445fe8bff17be3d648fb8be121ae39743a591fd17aa390c5948bdd2252487469e8bfd17f232845e88aff09ea1d7c7238bb11ada17fc6f88b4b1b3a38e47fe8daf1cc630e28fbccc5176e1d7c76c4dc597c239743a591fd0bd2) (q (ReplayFast.packedGroup 6 0x44a471092011b3a37c45f685fe9c432be458192211e662c6455a8e5d0e82349c5d4916b09022ec478a8e210642174c4948beb1bf2364466490e91ca23aec67e80bf22fe2e3261fcd99187e36b28bfc44f1b312be65c48af9196e45fc8944af995f247546198b891c8e34b48518d99168a35643e690d29ab3391c9008d590016375439e8b89173635548bf91289ab336746f88bed0bfd391e5c48af922f62ad43d791d50afa371a8bfd06120e147ae29a843f23d52be657c917f195a35f46f88bed0bfd45fe8bf86b7225935568da918695f330845c4517f974e2e24676917f1a5a2be461991d51aaa32dc87990a31b3206bc5b88a871b2244a490f8e4717a333343af8bd0985736742ff8df0a14745ec2a390a3162244a2851caed22223a84561c3df1b353556838906122512be657c907120c244a257cd20115f2002c6ea8bed0bfe37c484c8d9c95f3335c65b8af715f22e9c66c8e511aaa337c5618d99139e151c7594cd78d0618548f54e93a12a36b28bfcb8922f61ebc55a857d184247546e3cb151a7a2bb46e38ea12397366c8bf91ca98370a7465a907121e6437a87fcc3321ee43fc5c45201a0f630cc7fe920120e2038c61c8cb5183643dc5c490612251306e0718ffd1a3e30e460d90df0d6e44b2900d07b186643cc65b8ffd1a3e1adc071912d18720a7486f517b827244a28a3cc5708e63852799c45f1cb93fc66ea874b1ad63fc47998e371cb9311e65b8cbb197a311c4219146988f345c6ce8ffd108630e28a3cc71181a32c48a39203234a311a8a3c609228d2b063cb880917d536c65608db0a13b41ec6d78db1986641a49154ed7a3a241f45c48ed71b323fbc5f685ff1be236c4679888913d239946178c1d026e09ec5918d6b213a45ec6ce907b186641a49158daea2f73b5c8e88d991b6222247328c1d1fde27a4617827b20fa2e246798137164635ac84e8bed0bfe37c45cf88431b3a2d2c7fe8e3922f630e26d8d1d117da17fc6f88d7d20fa2e245cf8d99156245244218daf20fe35ec6d88d4b240235ec6f88fef15622bac899852b1abe3a4c1b686e10d6e335c41b8d9d2146399409b8c2ea40338e49008c2aa3a336645588aeb12e247442958aa91d2625e480e906918662bdc57e8ae0a3a336644b888431562452483e8b891dae47446ac8b911eba349c5cf8ded064244a472e8b19078245ac240845f171a3c5435c8b9316553d76624907e9ab336644b8884323a22ac48a48daf1af641f45c48b9f1dae345c8d48d7d20fe36748a98d590e9a37547ae8d2b0e9644a458c83c11e3a45ac72e8b8d1b5a30cc67e8ccd029e2b5c5b14bdb800e084c665855d17b6474c8045229999a053c5e88e5ca0fb3664683907d1a9a0f7c2ab8d9b24521c1c55891491b5e35ec6a58e3923aa47745f652299b322bac3838ab118b248a46819129162235d41878f3d155231ac81f52299b3241f41ef85571b36475438388431a0e35348e88ed7245231cc66491291cba47ac6fe8a5b17c616e40db800b211e3f0c8858d4ea453366483e83df0aae366c8ea87071086341c6a691d11a1a3b5c6cc8707245233ec5868cdf173639440058dd5213644a4588906aa3bb2c548f783c12251442e065910aa4532e6c75d92290b0a07147cd8b931c6a2ddc874507da2522ac46cc870722922bac76b8b111d422c2c75191111b5e35ec6a58c590aa60c3c7498f3d0a56320c6cd91d520fa2fb48358bef1c7148a634192289c6b18548ee8e34965338c471a8f9a9daf41c476b90711b3233645948cf3111225c44f48b9f22be25c425d897b14c6366c8ea8ac117da3bfa8afd08317da39947f785ff22ca30bc6f8813704f62c8c6b5924f1696367471c917b1e552ca68388d991562452459484bb12f6298c77f8d9b23aa2aa491b4b29956236648a4907121063bfc5948ab11b3245246d790712106457c68b8d9d1dfe210c8e88d7d20fe39744459153174a42046ea888307561d344aa831519252ca635b8d6c9daf2e248948aa9212d45ee6938dec9d5b315c6448eac992730646958d9317da3c7424090e316320f048b58dad1f322e345958c93126a33f4668917b1da2155476b515f9086420c8e88ab122923bfc5d48b911892349c421907f1b262fb486186b71b5a35b449a8175206e38748af51658f763972693d0f7030202b48f58c329b7b0f048914b9197523974445828f1dd61d346ea8d6b1e46002c190900b20b54746558914923a232cc65a8c4920fd47466d78d171afa41fc6d8ccb91b393bfe42185ff1be23bfc6d88e3923a232e45a54eff8bfe37c46be88431b5e41fc6bd8d4b1c722ea490090811b3936c66598cb5187236747fe508192aa4202615ccd51b3a42068409153851e3972900cba90e9a375400590371e47060405691d6a2931ffc7ce50678c622e646b19067201e454463891d12292363c20892751ada17fc71c8df1181a3c8a8a4d1d118e2364c2ff8e39181a41fc6f88d7c9e4735f483f5275834249d272dcccd1cb542a68388efd957200bc8264eeb851e33ba726c1fb112a366a8d0d06f22593b7e68b8df7188d2aae5888d2d15da316484b891915563a5c1878f3c9bbb261c0d78f2aa33346646ee518fa31e2f842948dd5110635ac65c8d43192241dc8968ed119be2ac45af8edf19e6468263fce4d18fd435e86b8eea98273bf4609519b97c2) (ReplayFast.packedGroup 6 0x10448ea8ffd156a0f0458c881d173a395470580151a5e33f46258ec3224e425c5b7848b164631bc617513f9a5a20745ce8e551c1644fc3a2801503ce33f47ca913b1896361c5178ec3224e384424591e89c232dbc58890db123238428f4c31522ca12048f48f17180240b27cecab119e634f47ce8dae9d87324465e86bf1d8546ce5b291b29c232f246cd4c0da0f6434c6c7841123aa2ef46f450d39ffa347c8698c0d17323fbc7088d4f0a52463c61c8843225a207484c90bd00723e8c6ea8e2d1ffa347c896907b23aa104466f92131fce36bc5b28b7716e63a0c67984191bea0b646698e7702423aca716cb651e0142f68698c0d1fde38446a78ffd1a3e34f48c78c39108644b484c881d18a614a455a8b9920f647542088d931af20f0458c90bd19be484c7f38f1d1b5e39dc8ae8b6516ee2dcc71c8e8319e610645c68df50d720b640698e2d1a0609ac0d0912318e63f045f94e2d9f460eac6ea874b1c5a44ec66d8c7f1e76278c430881b026a35446b88c65197633349238eb4a17b2d947804eb389e23aca669ccd3137e2fca84cc5290c622e648cf51a7990e36f28c7cd3d1ffa347c8c78fe71e42350c8964e119ffa347c0718c390d6e350c8964c0d981a434c7fe8d1f173218c4708912d242609748d38ffd1a3e38446a1912ca34f30e48cc80fd233e469a708cffd108630e48c786b71a9d463e8a88dd51106255465c8849231e147c708518fa2a234f47fe8d1f231e387a606d0d31ffa347c6068d3d1fde2e6431890990a523c8489690bd16ca33cc8cf91b2a17b3ff468f8c0d1a7a3fbc790912d21a642642948ab50c622e645b2919f2366122c5b78aa922972c5469e9111171a1ae46cd4f21956a25c479050999fde2ad469e8ffd1a3e353c8cc844f1872350c8968f21a29236ba79acf351e2930368698d93181a38e45b58f212132353c7fe8d1f225a2ac470f8d99082234f47f78b990c622bac795914b1922463c52286bf1cc2449c8e58c8d217a35c466d881b18f21f1c7298be718be08348d5d1ab232d472e66f803b21ca473c6fa50999ffa347c79086b722593c8670f8ffd1a8630e48cc881d0c622d945d1825d1b3210448cf8e831e0234f47f78cf30832122c66f8df516de034c57690af1e4242641d591cb16863fd488b4b43968648228e5d197156a0f048e5503195da3c82606d0d316d63ff468f8e1f181a40c47fe90d715663dec5b18d2ca1af210c61c5031a25a350c81a8d3c981b3ff468f8c0d1a8644b45cc8cb912aa40c47fe8d1f1c3e1adc6a7918f1a79303669e90359ffa30e45b5915d1c3d2d8e57489010d6e2d8c7734ab3895636ba7bdccfb1b3210447bd8e770022451c7fe8d1f1b5e350c8968aef0d6e353c6cd86bf098a3b9a7bdc935029e3dea77ecefd224d429e31690a7162a3a825b1c6bf1a9d434e5b590d29dc733346648e77213e44847714f5f9abe30ea869cd930bfe3ff468f8e1f21a63d7c8968b631a7a3fbc09f86b71566353c81a81751ffa347c896813f15661adc5588cdd0bfe41ec5008849169638e42558c0d21ae462481390e518d231c46338ce518762aa46798d0d20ee357c4418d850dc20db48ad85091d9e33f408a8eed1b8540d676b8fe7082240d40ba8d3d156212ac86b918921ca30ec67981911bea357c5b7827b026e194c370836d1f42486a81ace3916952d8e5778b62969b12ac6f18e71177300bc6cd4f8f8dc21afc7684f5f9fde434c72a80151b22312c5478f5f0e8a3e3c5dc8b4d1c820c8c89f903519ba2e7466c8ffd1c1620743c58c91197e39cc65e8c2d233a2d740a78329176a2fa46648bfb202632647b19075170618445e7911a9ce734f48698e5519ba2e7466c8ffd1c1633f4697881d06461e2c6c98e731f222c6c2088b5f1b2634f4869878b06462e7440e8cdd19b23ff47058e731f222c6c2088ab51caa33f46978bc7224a2c641e08d4f18de122c7158df4978f465c86190e31cee028c7718c3496bf449c6138fe7186a2ad458c83c1171a31bc679844f1bea38ac6a750a3a3aa2e248518d989637366484e8e3916953e4672a87451f22331c0f38d87002a312c69a8cdd173a33647fe8e0b19fa34bc40e83230f1641ec08a82db0fc62c6c3298b231cbe2d7c0238bc696372c6c2088c33207643741558f171e3645945d88d4e96372ad484f8df518de2c6458d8ee3186939ce55a8cfd20f639cc6aa8aed15c63fb47908411022a427a6aacab519fa41ec5b78db323aa10446aa811505b6427c7718b1b18dd39ce55a8cfd19b241ec739907b15c6104458a8ab519fa2a7c721912721b6474c6cd4e439c86369c19784fb1fa23f6483d8ae30822045416d8e77213e315c8db8def23a62cc27eccfe70c5a2e341e08fd89c872c5455a8e43187a18b484f8c451fcd39ce5b78db323aa309c2088d551a02045416d8e77213e3b8c62b8e731eda143477a91209aab36cc6138b6f1fce355486180a31ced474e8ed8e3916952b8e5768cfd23aa41c486d8b2b1b360b6c31b840f1b163662790c9091e4242bc1bd90a715c52d8e8d48c3a9ebb35345c8cfe71c9a2dba6aacb6f1b663f9c61390e31dc5434e70f8ffd187230ec8d4915d1a79339663e8ce495f32be471091531a4e39746accbcd1a461d34723cd6b0642416a8bfc68d1b7938869008d9d1be217fc5f68e21196e41c489291289c43))))) (q (q (q (ReplayFast.packedGroup 6 0x2d144248e7b1c3a3b0281accf319fa2e32622d0972251434e8698d3c9587155c56150d39552434c6c784111cba41ec8698d8f082247546229035181a33146b68e3916962f2c5d18cd522fe449c65d8d2b1b323ff461c8843242625f44458d630e9a34ec7f8801519f61d7c8738b271b5a1a645ca8e65228e490a8bfd07b21a6363c20891d5188a40d46068cc51ada38e46958d991ffa30e46198aa910862f2c9098b4b174644a472e909716de43743f1828f21ce37248bf4cc5988a3ff40718c389a5734ac7fe8c45187230340718e649a57311481a8ffd187230340718d6d1c722d2c83d90d31b1e10448ea8ffd188a30e46d781192192449c68f8c0d1a023b5c8968c3319aa44a45d18d8f0822487c445897d1ac61d346ea8f591a562c0c65d8b651e3a33146e58dad16ee2dcc6668ed912220b2c6669252988b30348698d8f082231146b68b4d1b322eac69e909d1c72350c5a54baba1a6363c2088b4d1ffa347c8968ed71a793f1e40e8b9d1e01444658a862d22212d365a6907b21a6363c20891d51f8e2eac65e9127234e44a25d5cfc721a6363c208907b186647545a68ffd1a3e2eac89690e11bd244a41e09123212a321c6458dad224e2cac5e88b9322813f1e83d90d31b1e10448ea8fc7224e3ff468f8bab225a30346228d6d194e31c465c8aee994f34f47fe8d1f175644b483d90d31b1e10448ea8fc7224e37a45de8ca716de30cc5a690e1181a31146b68b9f1b5e339465f8c911402325c8a88c8d1cce1d345bf82291d4e2df2577cb4b1c722bbc5598de31ce22ee27e3d0d31b1e10441948d0320f647545a68ffd1a3e2eac8968ca71bd23f1c1b29129163232f47f88fd71a1630346228d6d0bfe2ad462c8a9f1b2e3f545a58c3b1c7232045778ab31e7e46946af8c9114021b847694ca79a06434c6c7841120f6475455291271bd232f419490d31b1e10447f88ffd1a3e2eac8968b4d03222bcc83d91d5181a31146b68ca71fae2d2c7268e38994f363c2088b15156a41ec6198da918b23a8c69e840f1a320c3c78850e19a1a438486e912716de2a946094bab969a41ec8698d8f082247545d58b6f22522c54236878b19b22ad466e907b23aa30cc7fe921f0782425c8938cbd065243846538e41235a33cc5c68cfd173a382a8d6cb9d23592eae5a6907b21a6363c20891d518662eac86e87e3247e079c6c38b59243e48a48bf4b59a1a6363c8948410a4530f04681845f2246321c893517f89023c5a622cb4d21a6363c2088ffd1a3e1adc89691290afa2ad483d8d8f082247546228d8f08222c0c910907b1866487c5d8857d19ba3ff456b917f1e662eac65e92290e9635945ac517f9b5a315c647917f1bfe33f471d4c4596de1ebc8bd8dc6969b30347fe8d1f1cca2d3435b912c969b303473290d3169a33649098b9d103a1e2c66e907b1b1e10448ea8ffd1caa382c622801519fa0b6c6d68c4b1656315c1d08e1519f612dc8ce8cbd224d2d368698c0d1cca2d345f68d2d1b1e10446cc8b6b1c3e36c471c8b4a969b3ff468f86b71a8644b2672caeb20f6434c6c7841123aa33945a68b4a981b434c6c784111ffa347c6069053225a3e746968ed71e5605d44248a01220a434c60690531ffa347c8968f9d1e56220c6ea915117da311a882d07719722fb4623cffd1a3e414c89690d31b1e1044606907b23aa3e746968f2b188e449c5a58e5d062a296c76b81751092441470f8aeb19ca2d365a68e38a20b147c495844915464412623cd8f08223e746968ed7188e13d472e863b062a05d489f4f9d9b1e10447ce8ffd1b1e10448948843187241ec8ea8e5d1b7a449c35f8cbd0c7605d418a913e9f3b3b5c69e513f9f8e0d941fb80ef227e3b2c7ce91c319853f1e7e38e3723fa2fd26decdbd1ffa210c61c8d8f0822307c6c88db902ea0c5483d91d510923c1c893863b23fa38dc70d4c1f9dae34f26dec929078241ec6c7841123aa30cc64390971b7a2dbc6818c1f09023b9260fcd8f08223b5c69e513f8c761afc7624f078782321c84b8dbd16de340c50e8ec4a0a7434c6c784111cba44a483d91d516ca36bc8298cdf08da2ddc6cc8f071a5a44fc6798419091630bc5b7876316222bb48888c1ea27f434c6c784112252397489f8b651b5e414c66f8b7708da36647838d2d206a296c5ce86052366467c5a58bed1c71307e60f8d9a9e0f3ff489f8c390c0a0c5483d8d8f0822475455a83c12192449c31d8c3f1e0e34345918ec501de36ac7e38e3d0b722fd45c98aac9e0f41ec6c7841123aa3ff489f8c392192449c61f863b16320f047a48e0119d23c1c2458b6e964733cc245914b16dd3d2658c8c8b0d723d22864d1f10156366c4bd90c8a0a736bc7fe90d31b1e10448948e5d227e30e4302831520f64754619905307822c8c8298b6521a6363c2088e5d062a44a483d91d50c7630fc69490d31b1e10448949053187e397431d83c116ca41ec8ea8ab524c23c1c6cc8cf3229534a65b7848b1a512c8e893909716de122c5d591b3103a296c3a28b2319b63e5a61fcd8f082233ec27a85df187d414e5b2860521a6363c20890532252397489f8d2d206a2d2c5f68e3896472d945ce8f0103ce361c6298d8f082231fc6cc8c451b5a078c84b8b6f22ca1204772513f8c0a336483d8d8f082247547fe8cdd064644fc1918cdd0c0a336418a907b1b1e) (ReplayFast.packedGroup 6 0x2c4472e8beb165616e46108ebd1a1a3f6a583cd7b1cba44a46c98d4f0bfe2be46f891a9160e3ff46f88e5d1726332479090490e9a40344be8d9ca01b37c48064b0797d616e461c8b071f7e3ff45838d930bfe37c48948e5d17d636743a08c390b722b045068ba5174e40327dfcb89162237f46398c8b165630848068fbf1fb52e9e6ea8d6b0e960c8475e8f1518e62b9c81f4b079ffa364c2ff8df1225239745f58d9d187245ec5838b89158228345d2900d1ad60c8478a8fef1cab45ac5d84c399ffa25f46ce500d9ffa36744458cd520193c868948d0d1582099c5c48d9915e22c448bd85471d4133666d6900f98ae078c6478dfe97a72eec5e9900ea1a713d471b5169973632cc4b991689a3f2be49104d7b9af63ff67fe8d1f21a644b466c8d011a7a3b5c79084111b1e3fba869d0d31caa30e2869cc3921a62e9c8988745151e079c6989225232232445b2904517f63e6a66ccc3919b2434c83d8cb51fce2dbc86f81e7180a34c491250dfa0f6395461c4cb59872434c8988cb51b5e437a83dd0d3187244c465a8cd920f643fc2088c3323aa48046cc8b89168a2ea473d8e1d150e353c62591fb19f608a46d6905b1c02451c732505ba1a6480483d8c33187244c466c8b89175238746a78b451cf632d45438c4b23f608a46d68ded06421cf473291291cba4254681905aa1ff363c7f78d8f1ffa347c89690ff21a630e465a8b9b1ae62bac1b290051a6236bc81b4aeb9ae63ff468f912d1a7a2bac8698c3916d632440ba913122b22e6c6c78d930bfe387c5588cb519b22eb47608e17185a3b0c67d8a45109239dc84f8cdb1dae3f9c62b8e6116de449c6448dff19fa41145c78b7d1ece002c6ea91511876357c63c881b0f8e2f9c729820d18be46aa7b3d0d3187244c465a9037232206047b350ff8d6e353a8a3c011228d35ce8698c39192205d489891591736363c6c985ff196a336483d81870e7a35cc7608e17206e33ec52288491cee427c686909321fe451c7308fe719122dbc61d92491abe1ac463c8ea8a00b434c66c8fe716de2ea461c8cb506ca34c47919036980b2a3c79190d29b5f336469790d298733ff461c8cd921a6347c83d8daf180a3ff44218c38980b44b406f8b651a7a30148028f0519b2434c5b790f71cad3c168ea84111b1e364c2ff8f0518a633547fe8d1f225a434c63f857720da43bc7af4f059a5e3f9a802cdaf180a038c83d90051e0a122c3f18d4f1cca363c20891d521923662782cb6521a6037c5d38f05151e079c6988d87202a3ce4403912b23ad40166d780e316ca434c06f8ba718a6336483d8b6f23aa10446c78d930bfe40146508cab1966353c3028c3b1abe15dc63f8fe7164e2a3c0f38cdd2089401666c8b6f16ca434c06f90051e56002c3028e411f8d34be5208b451b65432608c90c8980b2d9486980df19b2424c6028cd921a6424c5b280df174e328465b9071184e10446d98d8f1a5e2d9486980df151e2ffc8224d2f9e0a122c8cc4c05a00a002c7208c049e5741ec8ea84111b1e4662602ccd51f8d33667fe8d1f19b244b460290d317363cac2088d8f1ffa347c66c912d0d6e353c6978175193e2cd45928b131a1a2ce473d8a8718963b0476188491c152c4e5898ab118b22bcc6418f3d1b1e34f47f7830f17e92cd664f8f2b0822363c7fe8d1f19b244b459a8c9f1e5610446c78ffd1a3e336489686b71a9e05d48698b9b1a5e343473d8a8718963b0476188491fce449c31b8d9a966b2cd479584111b1e3ff468f8cd9225a1adc6a7817521a6212469e8fef1d8242bc60988831bea340c6d58a57026e3b1259acfe7166a366a602c84318712cd65798d3d1fde103c58a8bf583223a8a64fcdaf1ffa347c66c912d15621c1c8a48d3c9a5f3ff468f8cd9225a434c89888431871336686980df19b140be29a843f23ad336666a8daf16ca3ff466c8c3921a62e9c79584111f8e1d1454781e71c8234c48178b651f8e34bc5b28fc703ce34c4547881d21a62e9c5d68cdd193e33cc67e87451a6a079c79584111b1e434c5fd8bf5166a301460186831c161a746fa8f0b0a8e04dc6a74d2f99fa34bc0f38daf1ffa336461c881d1e5610446c790d319ba2ffc6868bfb17ea2cd460186831c1604645688e9b139e0b646a78df5026e106490d502fa05e32846528c95200a38c473b8d0d23ae2ca45fc85351a6634b40089197023213c4090862d1d39465e7f39127212e465a5ffc1e71a622a3c5b290d3174e2eb464fce51202a3ce469e8c9f0a9a475c5ff8b969c173f9c89390db1b35337669882db17ea10fc79c4cd9903a434c5d38cd91ffa337465a90df16ca39547059163151e2fec60391d69e57434c83d8c331ffa3cac61c8b0f18362e9c66c9131196a437c7058cfd17f6436c5954b0fa1a62e6c7fe8d1f225a2c3c8698ffd1e5630e466a9131155241ec8ea8c33168a39ec5438c4b1d820ca46229126961f3b5c69e4f2ba0f6475461990d31e5643cc58791269e573ff468f8d3d1e563b5c8968d9920f647545c38ab50c5a2aa48a54b8796ca434c06f881d173634f49008bad1cca2e1c3028f01151e079c6989015200a15348e34b0f95523112795ccdd1e562c3c8698d3d1bba41ec6198b45173636a45b891d4961f434c6ee8b6519aa3f1a5b8c1e71a623ce45b891291a32449c84b8b0f16162f2270ec17521a6)) (q (ReplayFast.packedGroup 6 0x44a46318d9922062e246868b150c5a2c2c7508aed1a79318e631826705d22faa879cc6321e6335c6194b0ba2062e245858aed1a792c2e6868b0b1e9234348818b890c5a2c547518ae123aa366c2078d3c95c3440c5c4862d15ee2bf45704c639a7a41c46319103171247ac8ea8c8722062e245528d0d179244a46cd8c83155547ae5889128990f440c5c48aa51a1a2c545e491291b36321c6418f8921b5318e6bd9103171241c46868d4b18c636648f58ed717da38e46408aab22513b5e8818b89154a469c8944c639a7a41c46318d0d22062e245528aed1dae37c42ff915317d93b5e7fe8d0122062e248388aa51a1a35f46568ed7225a36745d19129190e432c67d80ab1a4e42128a9cb150c5a3a82693c3231ccd318e8948d0d22062e245528d3d1622318c5768ea10c5a2aaa881d1031be217fc6938bed22522c648b54ead91ee3ab2881cd3d1ffa349c6be8cad22063b5c8968d9d19aa349c8a9881d1f4635ac69d8321002a44a47438e5d1cde33cc2458e65156a2c648864d279af6440c6cc8d271a1a352c6198ad723e234b457a8bed1c712bd68388c33190231f455c922b22662bd48268c8515422a7c62c8f3720aa2a9c7a051f19af630cc56b907123aa440c6cc8d271a9647c45958d9b20ca3fdc69e91db1a2e38e46be8e871ada34f48a98b9f20e2366492785290c622ad43a683ab1baa220c72e90c91ffe0c5465c8c929fef30cc56b9071220636648f891d51b36349c69e91d19ffa476c68b8d9c9fff3ffc6cc8db723a23fdc89650c9a3aa36648648ac723a24782832cb9315ae440c6cc8d271a1a33cc2db90651d4a41c2832d06515b23ff4743915322ca35b42ff8f8ca0cb35ec8388c2f20ca46a2752cd7b0ba63d6c6798e871a9634f466391db235238e47528d6d0ca604dc787c2211a6a09ec7875103a20643746194e879d0e45ec5c48dc7089e36648309103200141868bd8b8920c23ccc5a05061a0c237c42ff8d931d0e371c1058c2f19e645ec5c491ef22f62e246b28e2117ba397c7984e219aca174c7108e871b8e113c6cc8b3b1cbe3cc28f7cf1701e2397272fd0611be217fc6c98e871b8e082c617844f1b3224948bd8b890fb2088469a85d31eb633cc663827b1cbd38867438dc720c237c42ff8d931b5a44a417990949b8f41846e38e211a2e37c42ff8d931d0e47bc8ea8ced1cfa366c5c690c523de2d0473e8b2b19922e34676917b17123ccc8008e87176241846e38e211a2e31242c280a3209131268c68c491a7943166d6899f0b4a13c48628c6d1ba63ac45688abb04be2d24089901b19ea2b7456d85831b9a2abc5624c49a4563a34624907e9cfb33b47438e7d20c237c42ff8d9319da3a1c8608dad23de2ccc81d917b17122d04799900117621d7c72e8a0d1c6e359c9024e7d9b323d248944ceda3de30cc8308dc71c42345c8348b8d166640ec61990611b8e388468b90691b3245ec5c48b411e6640047438bb123aa37c42ff8ced1bd2283490289291b2238dc67d8e7c971b45ec5c491ef16823ccc68590011d0e2ec48ea91291bd22c640de8481240a174c9218cfd156a2e325a0ce8720e244948945001986645ec5c48e8715ae41c48929128a3df3a1c55a857d23de2c64894517b9ffa41846e38e211a2e3a1c8bd8b150f5e40045a08ea103f6366c61091d49b8f41846f885ff1b263a1c6e391291cba347c58c8d171f4a3a1c6e39221197639744be9129037a41846f885ff1582480c6e38e8724422e9465d8e5d1ad633545e952038642480c5bf8beb141a35245d88f1719e648da7d2cb8922f61ebc7d28af11b5a3a846838d0d1a9a048c6cc8e5b20e1480e4be8bcc9b8f2c0c89450619d0e2ad42be9061171245ec61087af1b8e47525ddcff1177541867fe906101c6480c6ce8c191cb93d963a68dd50e963d948238ccb1d16383c79a80931d7530667438c191a922c6472a4d49974a454c72e8ac11a9141867439071224a44a2743d1291d0e2e248308c9d160d41868309070993b37c45f685fe9cdb2bb463e81232036066474b4e879d0e37c45f685fe9cfb1d7c73e4baf8e122ebc65886fd193a39b2743ce87160e41c2743d129190e20bc7438ae70e8240fa743ce5d1d0e0a3c5f6900e9d0f3a1c5f6900f9ffa17fc6f88d9c9d0f2e7c72e89731d0e34ec66a8d629d0f35ec8948e5d105e321c2408b9f1a9624a478a8e871a1a349c1d28d990d02432c63e8bed1c71426e65d8afb15ee31b484d8cfb1fe1355e44a8d569e6b2e7c3a68d6b1a7643ac1908f34960f3ff46be8d9d160e3fbc67e8e5d12fa2f3465d9129201e3fc47ed8cfb19b1403e67e91291b32403c6bd8d991cba25f45e68dd50e9632ec6968af91a9633345f685ff1c7244cc6af88211d7a3b746868ac1029e3a3484290a2960f3ff46ce8cbb19da2c1c5f68d7b15f2352c2ff8e391be230e2807cdad0b4a403a7edc75f1fe130e67fe91291cba35f461c8d9d1ffe3f6c8bd8b0917122e946fe8ac122521d0472e874d1baa35ac875874b06422fac2dc8a0d1d7a38f478b8ccd19f636b463b8c571bfe380486c88471b320ca48558d049bfb33545e94fdb9ffa44a46ce8e5d18721d047ed8ffd1b3a397461c90a5225237f46398dd51ad61d2c6458b931e4240e27edcb8915822e947ed874d21d62fac2dc8a0d174d3f6e66a8bd2991744a46fe8c8b18e6) (ReplayFast.packedGroup 6 0x3ff46688b891a7a352c7438e3918b230945529071225231646128cd11712318c726916b23a9318e7438c590bfe35b460e8e5d1b26318c6688b891a7a42bc6178e490ae6245c76f88210e1232c47cc8f2f1f86071475e8f9f19922ebc7984e399cca3fbc5f685ff1c7237c45528d7d1b3a41c45cc9275197632b47fe8d7b154a41c46f88d9d197649d46be8cd1171234f47268df71abe3e047f88d9924563a346f586bf20fd37ae69e8cd117122a9483892751f020eac1408e4d15da37ac6f48cf310423a8c736916c9bd749d47c08d6b08fa37ac6f44cada3aa32b49278ff11b3241f45fe912d210a0c8c35f8e669cdb15cc48b8f989fe313d47f84aa599a22e2469e8aa51cd939267fe8d9d24ea2e646318e5d12e6245c2b991a720e2392491c874d1baa2fac3a58b93199243a45bd8cc0a34f33445c48aa5234d31667fe8d7b1be236745cc8d3d19a22e245768d4b1d0e335455a8c59061e2aa461e8c3323aa32146c590711b322eec6a78d6d1c7239346fb8e97215e357c6818c2f050237e4894921f104215cc0658f2e9b172b0c6c54c599ffa2ad46f88d9d1af633545cc8d3d19a22e245768d4b1d0e31645548f3d214230f46418e3923aa3c446b68c8519d241c45dd8d98990b33445c48d3d154a2f246428d9a977749d465d84f5177537e66318df91ad634f45cc8bcd196637425e6cd7b0bfe3e046af8cd1171234f46a58e391bee048c72e8bcd20e1436e6688b89154a469c8944c8599a22e245528d3d1906321486d87131f1244a2668ccd1160644a2668ce5d19a248142408b9f22063a1c8e88d991e2e35ec8e88d991cba33444b992052252316c2408f33173e440c6a58e8716322ad48b58c33190233546b18d6b16fe0c845f58ee51a46483278bce65143a3c5c1908d6b249d4746668912918b63974799907122063a1c8e88d7d1be217fc6b68bed16322ad4871916b165630cc5bf8d16a3a333448e892051cba3ccc8388b9f1d0e2fa46bd8d0119a2474490291291cba3ccc8388b9f220634f46a58b1920d2438c8b590c916563ffc5bf91871c712fa67328fef17d22bec57b9085195a3ab44218315249e36b48968d6b1b812fa66bd8bed19a2481472e8f3320e2440c69e8d4b18662fa45f58b2b1a46298c57a8e389a2f32048b48d1697d335ec5f68e871cca33449028e5d09023ccc5cf91031a7a352c5f48b9315723c5471c83211ad645a2668cffd240a397424091291e6641c45cf91031d0e36746f885ff1b2635b45f68b1919a23ff472e8481240a440c7438d9d1be217fc6b68a1d1e2e0c846fc912917da2c6462d8f33156a45ac6198c811a2e36e43e68f389b733ff48948d9d1be217fc72e8481240a440c7438d6d143a3c5c4948db90ba63d648f68b931676330c66a83151d1133466cc90e31e3a2ad41e0916b1b5a2cac6688b931e2a174c7ad9049198e33f481a8c6f185e245c7874c81a0e234f46408ae921523cf409a8d80a3a33ff48e88bed0bfe37c46ce8d7b23a22fb42ff8df11afa44849028e931b3239742408f3320e22e7c8818d3d1a96477c6b583211e2a3c5c5ee848b17d6348c71c8db10976420c8d051d1a40a3a4c6cc8e5d090244a47999071173e440c69e90e3163247448948b19240a3a4c6cc8f3320e2438c8908e5d173e440c8ef8b7f22d62caa8e8d16b23aa2cac6cd8b9323a23c546f68320a2433ff49028e931b3244a472e8f3320e2440c7438d6d1cca17fc8718b191be236748908b7f22d62caa902d1291cba3ccc8388e871a061eec8d38e649d273a4c72e84812206481450e8f171aca17a45008229022a3b3a902cffd1d2639747438d6d0bfe37c46ce91211baa220c65c8a0119aa450a749cffd225239748818e871d2648144248d6d0bfe37c46ce91211ad62dfc1908ae717d548167438e5d22523a4c2409103240a39747438e0915cd48168f68b931c124812749cd030f76353c7498e649c130c842e989291ad63d646dc8cc3224238246f885ff1ada287466a8ec89c1336747fe512199724292573ce5d090244a45cf91031d0e3c5478b8ae719e628746a78e651b5a2a2c55a8be922423822834cb191a7a45ac8348c329a43348475e4f339af63ff479991031a7a352c74390951b3239748948d07185644a46ac8df10bfe364c5f68c3f211d35667fe8e5d1e66440c6ce8bcd1ab20eac6ea8b7f1a9238643a58baf17d5341e6a78d6d1cca17fc58c8df11afa3c748b58dad1866341c6bd8ccd22523ccc5cf91031a9632f48c6814f000e3aec6f6904d1c72169c7a44d07a0d238e46ac8d9ca0d336c48348e8d20fd35266bd8d491af630ac89490951b3234f474391331abe17fc6c98d6d17da30fc8474d49985644a46a58e3923522fb461f908e98572c0c8945095a12a2c0c89450959ffa3ccc8819095211e3524615508f9d0e35b48478beca12b3ff474384f51ada17fc6f890951976367284acffd1d0e13d46b685ff1be239948948d4f0ebe36b484a8a8b1cba3ccc6858b9f2206341c6ce8d97214a426c5328b7f1eda2caa75dcb9f220639745f584811726332478a8d671d75423e60e8c631cba12048478e5d09022e7c60e8c6317263c542e989291eb243ac6dc8d911c7a2f6476580a319853b2e66a8ecaa11f2fac2dc8e3d211e1d2a6a4ce5d197635248528bdd1baa2fac3a591e6987b2bdc57e8c3c98c7))) (q (q (ReplayFast.packedGroup 5 0x339c8d4d1a91a7a2bb47f78b6d1b2617fc6f84b6d9afa2db48b9874d1eb6331c6ea800b075614a455a86311e4e2fbc6c985ff182232cc0d0902f16d637d48188ba121a2348c86185b71cee452489691450b6e0b6487180ab0232314c75b8db312f647e28a2cdb70d6a4512691cd2f1a454346837912d21ca337c42190d120fe3c8c5b78dd8996745cc6ea874d0a522ad43188f2717de32cc6c985ff182237a48cd8dd91f263fa46858dd51966328c57f8b191af1342e7f390e31a1644445804fe99fd2411c6f38df51cda16dc6299149241539b66978aff1fcd3e4e3188de917de466c6ec8f2720de44b4421907e96db353c89786b71e4e364c2ff8c11225a36dc35a8b6c96d72dac7c98d3504f615cc8aa8e6d1afe1c4473f4c539b2617fc62980ab023231fc87e90f1241143f62bb90fd1abd376635a8c911bb2451468d8fe69743309c8498ba0a337309c6d1502fa2e61d34817919a95db364c2ff8df11b39328e3a68dd5205e328a84bc02f033647e258ccd0d224a353c58c8919212e2bb45e48d0b1d2e3a8484888b9200e408a685cd0b1232429a5d0cba11b6534be6978fe71cae43dc5b75091a122395c4b981a122d236a468c83aaa3f347e46d44d23a1223f9c5b78ba199662e841478d231dd6391c6e84eeb92e63baa6e8ccb317421d3439e8dd0a1fb43f414091670015346e8618e76a04714d421f902296032c0468d8f449aa3355c6a84bbd977a37a26a8c1fb1aa132f665e86bf11f642c2853caed214d44be6c79198a353363c8d48d7a9ffb44bc7fe4e779d0e39da7f7cd8f1fdd364e6c78d929b3b36747fe4df59d0e37d26a7cd8f1a9d357e6af8d7a9a333a1c20787631a3237d46008e6c9caf395c7f3518d999a46326c7cd8f1d0f104474390db1cca41c47fe8d4b1d0e436c6b685ff1be236746598c9721e62e6c72e897312fa33bc691874d239a475a838d071234e44a286dcd4b21e6436c8388c1d196e2c5464b8e5d22d2348c3a691cd23ad2c568948ffd162a30cc6d48d9d1be217fc5f68d4b21b641c465b8c1d21e62e6c6688b891a7a2c0c90f8d211ffa2c548ea8d9d1be217fc5f68d9321b641c460e8d4b21e633445c48cc9199a40ec5958dad24ca43045438ac31b22434c6cc4d219a4240ec68c8b33172644446cc84f5237638d43a585851f7636ac9218b3b19aa330c3d48ec89a4332dc93285b91a412c567fe8cd1171236746f885ff17da2c548b59128a1b73ff486d92751a9632cc8528d4b196643cc5cd8bad1a7a375469d800b202e3944805854d1e622e4c5ba8f28a14b429472e50db9b3a37c42ff90db17d9352e6688b891a962c448944d4b9af6) (ReplayFast.packedGroup 4 0x449461a4def9bde333c7964b91a35224046ea874b110635ac3a68cd515d22e447f391a912022ba491582dd0b4e34341bc8ee71b3646d45ed918d1af23c7473b4fe79cae3f9c6138e571fce37543a5874d1972353c55a8c91236a2b5c5de918d1eca343c73b8cc1191e3fac1798e871dc5309e6138efd1b0135468d481231aa1406660881751fde364c2ff8df11afa36748a88cb91baa220c3a59019235245446ea8883197205d46c985ff160a46a46c985ff226614ac6af90e50dc2473c6fa4b05960a357c6fb91a519be3b0c83b8849212e395a80cd12d20de406450090cea03346a45748cb91202406472b91a9120205d45748d930bfe44cc91582dd1abe343477386e1197940668d481751922364c2ff9018a12f425c6134b05a2a237544418cb902ea32443708b051da23a1c8e54f5d9eba46a25c8d1a912022ba46488d930bfe2e4463a8d5f2316337c7ae9026972346a456791351721406680c8c7d18ea309c7c78d5ea03346a45679019212e337c7618c269b6f46a472b8db3101a48aa608cd3d1b2617fc6088fef19aa36dc8d48d930bfe4574421912d20de37c46be4db79b6e44b435b8df12352353c55a8ae91afa367483f863120ce24048c484ab027e46543a683ab19e637d47ad8d3522aa09ec09b8cc719b63c3467f8f3a99cf)) (q (ReplayFast.packedGroup 3 0x364c2ff8df11202395c8d48ce715d209745ce8b6508da2c9c6e58a8f002a32846388cbb208a34ec56782db1f4635449188d7b17c236cc68e8c17243a00bc8444e579cae36dc89982dd226a48ac6af8ee71ffa34346ea8da29b1f41fc897919f1b1e3a0c236848b17fa395a6c7cd8f233218147e34dd59baa1d2c1d58e1903fe2dfc5d78f9a997f34f465f91a91fde40646a7857d182232446c985ff1be235f46ce8cd5192e2e64318915119721d346ea8d6b11061adc896906f172228048a19077231639dc67d83291abe2df462b914718ea37dc6398d0d1bfe33f48898b951aa249c48268ab8a4e30c846d992711bde) (q (ReplayFast.packedGroup 2 0x2e745b28d3d15d241fc8d48ae904ba18c46c985ff103a2d944808c711a7e38fc3a68cdf16ee11b477391a5203a46d46af8d0d1eba3cd46ea9046a0ff41fc63d912f233e2d3c7418cdf08da122c7ae901e98e346a46388cbb212e2b3a6c7d1a91b2617fc6f88d7d04ba18c440e8b9d16ca34f46c791a915d2) (ReplayFast.packedGroup 1 0x32fc6c985ff2352364c2ff8cbf1a8637c46ce51a9a35237c46ce51a9a352363c6c985ff1be235f412e8631103a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040080042000008000000440000000040400010400000220 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040080042000008000000440000000040400010400000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
    exact eq.mpr (j12.mpr trivial)
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  exact peel_all [5,9,34,40,58,66,102,106,135,157,162,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b20,b29,b33,b51,b53,b67,b78,b81,b87,b93,b102,b117]) rfl
