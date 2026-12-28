import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 881482221023039860632889884708)) (leaf 4407703)) (.fork (leaf 67626206978075) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53332287234073)) (leaf 1049843277800734667185996464168)) (.fork (leaf 130303739076653) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4358445)) (leaf 40134925950983)) (.fork (leaf 140203907735727) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4407775) (leaf 53975463)) (leaf 1178595087991454503742496538716)) (.fork (leaf 48934106505241) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4489633)) (leaf 139103322218701)) (.fork (leaf 92918464454791) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 737863646672391243276268879882)) (leaf 1084509830362490931463398277174)) (.fork (leaf 53959077) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 30239724216359)) (leaf 461765157637)) (.fork (leaf 4325729) (leaf 136905775554793))) (.fork (.fork (leaf 138003407790235) (leaf 38655893521)) (.fork (leaf 4424161) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 40266702889)) (leaf 129208120270947)) (.fork (leaf 4276601) (leaf 56711925))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 643)) (leaf 56138415)) (.fork (leaf 138004481728715) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 123709622460577)) (leaf 51944013910)) (.fork (leaf 50601672770) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4424185) (leaf 4555257)) (leaf 476799378221)) (.fork (leaf 4391263) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 123705863954585)) (leaf 4538785)) (.fork (leaf 44535388905489) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 56515293)) (leaf 125909315919971)) (.fork (leaf 4424105) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 137996964618331)) (leaf 53942691)) (.fork (leaf 4588017) (leaf 26941055115281))) (.fork (.fork (leaf 4440533) (leaf 69825498701855)) (.fork (leaf 141304358772929) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 139105067032699)) (leaf 68725718556749)) (.fork (leaf 4374801) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 46173003905)) (leaf 4571537)) (.fork (leaf 437334549187) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 141304224686305)) (leaf 4260161)) (.fork (leaf 1247920940039705221736103870584) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4440523) (leaf 47832447000599)) (leaf 812149115899509319876720771140)) (.fork (leaf 141302345244833) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53286355050)) (leaf 4260193)) (.fork (leaf 4210971) (leaf 4227345))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 437468783299)) (leaf 40133315338247)) (.fork (leaf 30238247673863) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 34636696870927)) (leaf 105015105904687)) (.fork (leaf 96214716899371) (leaf 41743278143))) (.fork (.fork (leaf 44964896879) (leaf 4309291)) (.fork (leaf 139103053652125) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1163730740281207899548793618518)) (leaf 4440531)) (.fork (leaf 47834058006599) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4465183)) (leaf 4456865)) (.fork (leaf 53332287348809) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 96211495673871)) (leaf 822024830477183337389646970892)) (.fork (leaf 57105189) (leaf 136904298930389))) (.fork (.fork (leaf 4292987) (leaf 43488321625)) (.fork (leaf 80823433846787) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 46574649350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53795217) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1262776220732490710621275799678)) (leaf 72018749874179)) (.fork (leaf 4555201) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 5021876)) (leaf 4571547)) (.fork (leaf 120406926319643) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 140202833862871) (leaf 141304358969537)) (.fork (leaf 99517413531813) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1049828770395719859609753681960)) (leaf 4506061)) (.fork (leaf 703197093815532109814848192524) (leaf 4235779))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 68726792429613)) (leaf 95115071070253)) (.fork (leaf 4424133) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53221707)) (leaf 955748349207967563039883952259)) (.fork (leaf 48051224604) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 103916265447477)) (leaf 57269049)) (.fork (leaf 101716973658265) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1257824460501553204927940493436)) (leaf 105015105675311)) (.fork (leaf 1064685864255900868649226977326) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4325757) (leaf 141304224768237)) (leaf 1138976170883411369896696709196)) (.fork (leaf 101716972740661) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 577)) (leaf 931005867666333555936184696888)) (.fork (leaf 136905775308983) (leaf 4440549))) (.fork (.fork (leaf 70926889525313) (leaf 132507191861423)) (.fork (leaf 940910596906454227163330347068) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 911196409186092210183895384112)) (leaf 1247920940039705215139034103928)) (.fork (leaf 1252872095844639916863203786938) (leaf 4358465))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 123705863938201)) (leaf 671)) (.fork (leaf 931005867408065628105368862776) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1242968575382764907675556167798)) (leaf 629)) (.fork (leaf 139103322218653) (leaf 470624609051))) (.fork (.fork (leaf 4571561) (leaf 70927023808625)) (.fork (leaf 68727329169461) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 107212249784323)) (leaf 4587989)) (.fork (leaf 96214716899367) (leaf 4407751))) (.fork (.fork (.fork (leaf 56367819) (leaf 931005867666333557036501762104)) (leaf 54680061)) (.fork (leaf 841863304062539150880236142612) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 68727732084829)) (leaf 579)) (.fork (leaf 4522497) (leaf 5014111))) (.fork (.fork (leaf 55614063) (leaf 88521357615255)) (.fork (leaf 5014110) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 50064736314)) (leaf 132507192058031)) (.fork (leaf 4489697) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4268551)) (leaf 911196409186092209084383756336)) (.fork (leaf 141303956250817) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 53332287299657)) (leaf 4522491)) (.fork (leaf 140204578660475) (leaf 4522489))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4456849)) (leaf 54335955)) (.fork (leaf 69827243729007) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140202833862863)) (leaf 443509318355)) (.fork (leaf 42686259806) (leaf 54483429))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 99517815234611)) (leaf 139104127393965)) (.fork (leaf 55073325) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 56875785)) (leaf 55958169)) (.fork (leaf 1005271995260933923337441165334) (leaf 4334095))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 742796666782183246296282071052)) (.fork (leaf 4309361) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 35738356146207)) (leaf 55253571)) (.fork (leaf 4571573) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4563499) (leaf 47380054034)) (leaf 4473301)) (.fork (leaf 132506789388457) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 136904835915945)) (leaf 752720740753933180650568089616)) (.fork (leaf 4407767) (leaf 4342033))) (.fork (.fork (leaf 4506083) (leaf 123705863905425)) (.fork (leaf 56531679) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 141303956299993)) (leaf 439079592649)) (.fork (leaf 106113677861009) (leaf 442032743119))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 106115288703129)) (leaf 4506085)) (.fork (leaf 4325725) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 112707257475149)) (leaf 55056939)) (.fork (leaf 4358441) (leaf 141304358985967))) (.fork (.fork (leaf 88521357598865) (leaf 62129722466349)) (.fork (leaf 141304358985975) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 451026428647)) (leaf 53778831)) (.fork (leaf 4325683) (leaf 475322802985))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 62125695688749)) (leaf 841863303177095435342177665044)) (.fork (leaf 1158785629363652716749034520660) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 625)) (leaf 53332555767885)) (.fork (leaf 464852542219) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 53926305) (leaf 473711993635)) (leaf 121510062301261)) (.fork (leaf 70926889525345) (leaf 70925010329689))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 76424849481731)) (leaf 911196408632676376074215096368)) (.fork (leaf 53330676293661) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4374829) (leaf 836910939368709853920291733522)) (leaf 31339772813337)) (.fork (leaf 99517816021045) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 123708011454617)) (leaf 4358463)) (.fork (leaf 443643552467) (leaf 4243757))) (.fork (.fork (leaf 57056031) (leaf 4538755)) (.fork (leaf 103915460059181) (leaf 4260145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 52642485)) (leaf 4210987)) (.fork (leaf 58384665) (leaf 4276579))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53762445)) (leaf 136901614280857)) (.fork (leaf 35738356228129) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4538831)) (leaf 454248047345)) (.fork (leaf 1079557465668652625655670014100) (leaf 64328208916533))) (.fork (.fork (leaf 58384741) (leaf 96218744414255)) (.fork (leaf 35737953558581) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 97318390276241)) (leaf 4555181)) (.fork (leaf 58203051) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4325659) (leaf 1105924)) (leaf 792339655980340863884071403552)) (.fork (leaf 130) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 58384737)) (leaf 134705544077493)) (.fork (leaf 132503030833297) (leaf 120406925860891))) (.fork (.fork (leaf 53017886822) (leaf 139103053717709)) (.fork (leaf 68726792233005) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4358523)) (leaf 99509627953173)) (.fork (leaf 7194383321030331514884) (leaf 53746059))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53331750412305)) (leaf 599)) (.fork (leaf 1228113899115946189564484649072) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136903762043093)) (leaf 58384685)) (.fork (leaf 58384725) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4538779) (leaf 4276581)) (leaf 56351433)) (.fork (leaf 1059748007188411278803332268172) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1084509830141125496230477217846)) (leaf 69823350956063)) (.fork (leaf 106115691372719) (leaf 133))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1228113899115955198962762645616)) (leaf 67626341195803)) (.fork (leaf 48856629288) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 112706183602251)) (leaf 85214231765019)) (.fork (leaf 66527500738601) (leaf 53188935))) (.fork (.fork (leaf 44535523156041) (leaf 58384727)) (.fork (leaf 35736342732817) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(endC h 41 true (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 56154801)) (leaf 124808194449539)) (.fork (leaf 453979579121) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 120406926254107)) (leaf 74225826193411)) (.fork (leaf 85214097530891) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1124114240803434059977488121926)) (leaf 4456879)) (.fork (leaf 141304358969569) (leaf 62129856700463))) (.fork (.fork (leaf 4391269) (leaf 440690401997)) (.fork (leaf 132507057627309) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4325753)) (leaf 35737953542169)) (.fork (leaf 4587981) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 85218258296859)) (leaf 4309293)) (.fork (leaf 4506001) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 35736342732825)) (leaf 30238650343447)) (.fork (leaf 4325697) (leaf 476665144109))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4456919)) (.fork (leaf 4301323) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 26)) (leaf 57645927)) (.fork (leaf 120407060602907) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 106115557138605)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 67627817787491)) (leaf 45631544647683)) (.fork (leaf 4292907) (leaf 4456897))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 138003542139035)) (leaf 141304224751809)) (.fork (leaf 665) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 69827243663455)) (leaf 70926620958785)) (.fork (leaf 62125695672361) (leaf 4571545))) (.fork (.fork (.fork (leaf 4588005) (leaf 70927023824991)) (leaf 106113677910169)) (.fork (leaf 88521223397517) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 141303956119769)) (leaf 4407799)) (.fork (leaf 4235779) (leaf 55417431))) (.fork (.fork (leaf 136901614280873) (leaf 48185458718)) (.fork (leaf 615) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57072417)) (leaf 98)) (.fork (leaf 4243837) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555702301)) (leaf 53331750412365)) (.fork (leaf 100617059360903) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58219437)) (leaf 53330676293649)) (.fork (leaf 53330676293663) (leaf 97318524526737))) (.fork (.fork (leaf 95111044505613) (leaf 15976151900248694787)) (.fork (leaf 57449295) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 87421577420827)) (leaf 62129454227497)) (.fork (leaf 132506789404841) (leaf 55990941))) (.fork (.fork (.fork (leaf 54352341) (leaf 7129)) (leaf 4301323)) (.fork (leaf 4243835) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 23641312026627)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 4456911))) (.fork (.fork (leaf 42682916941) (leaf 8246941245443)) (.fork (leaf 4407759) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(limitC h true)⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 85222151577731)) (leaf 464718308107)) (.fork (leaf 732911281978543932467369525284) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 66528037642313)) (leaf 70926889394241)) (.fork (leaf 18143888236565) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 673482905652448238364382052364)) (leaf 4358525)) (.fork (leaf 4522451) (leaf 58384765))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 140204577906811)) (leaf 62128917192781)) (.fork (leaf 807196751205662006868798095366) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1138976170440675999679115264076)) (leaf 53331750412361)) (.fork (leaf 444985893593) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 57285435) (leaf 132507057823917)) (leaf 463241732871)) (.fork (leaf 935920755438411884356153589818) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 55040553)) (leaf 653)) (.fork (leaf 31339638497305) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 452771472107)) (.fork (leaf 39033266823171) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1143928535577249675704961974350)) (leaf 53332690001951)) (.fork (leaf 623) (leaf 53401953))) (.fork (.fork (.fork (leaf 4260137) (leaf 125909316690019)) (leaf 135805190037671)) (.fork (leaf 655) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 649)) (leaf 66527500640329)) (.fork (leaf 57729796874249) (leaf 4456929))) (.fork (.fork (leaf 134702591025205) (leaf 40134926016521)) (.fork (leaf 80814775779332) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 72019286745091)) (leaf 4530727)) (.fork (leaf 40133852274697) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 657)) (leaf 41877512257)) (.fork (leaf 138003407855771) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 12644987756547)) (leaf 4391251)) (.fork (leaf 137997098901619) (leaf 66527500509225))) (.fork (.fork (leaf 22541129293831) (leaf 4342113)) (.fork (leaf 54494462076) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 55531042054213)) (leaf 645)) (.fork (leaf 1267728283084220674326203465856) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4522401) (leaf 141304358904033)) (leaf 250)) (.fork (leaf 4588027) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 454113813233)) (leaf 106114751766673)) (.fork (leaf 4440475) (leaf 39192829977))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1030033818471898054197563752480)) (leaf 435857973953)) (.fork (leaf 4432411) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 57990033)) (leaf 35736342749201)) (.fork (leaf 53205321) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4489723) (leaf 137997098901595)) (leaf 5218380)) (.fork (leaf 1030033819615609698666218127392) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 139104664461493)) (leaf 140200686117039)) (.fork (leaf 45636067449) (leaf 58384657))) (.fork (.fork (leaf 112706183635021) (leaf 99513654550581)) (.fork (leaf 54532587) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 139103322218709)) (leaf 54876693)) (.fork (leaf 136905775554777) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4506097) (leaf 66524279119897)) (leaf 26939175854089)) (.fork (leaf 105015642808479) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 445120127705)) (leaf 131407277777123)) (.fork (leaf 14844279480323) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4473257)) (leaf 4342019)) (.fork (leaf 635) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 22541666164743)) (leaf 58006419)) (.fork (leaf 100617059377319) (leaf 478410187567))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4260113)) (leaf 46440415236)) (.fork (leaf 58384761) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1247920940039705221737177874552)) (leaf 53332689952847)) (.fork (leaf 88521223381137) (leaf 4587991))) (.fork (.fork (leaf 69827243728991) (leaf 5021748)) (.fork (leaf 35737416605737) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 95110776004621)) (leaf 569)) (.fork (leaf 876496006111077417330701516834) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 443777786579)) (leaf 452368769771)) (.fork (leaf 68727597867061) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 62126769446957)) (leaf 4276521)) (.fork (leaf 1049843277800734667185862017064) (leaf 4424081))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4489665)) (leaf 123709622067353)) (.fork (leaf 473846227747) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 55630449)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 42145980485) (leaf 66528305913909)) (leaf 106114751766697)) (.fork (leaf 4424129) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4407755)) (leaf 70927023743073)) (.fork (leaf 693292364427837485998026178580) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 35738356211743) (leaf 1247920940039705221737177612408)) (.fork (leaf 434515632827) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 70926621089889)) (leaf 70926889607285)) (.fork (leaf 4473317) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4292893) (leaf 140203907735783)) (leaf 473980461859)) (.fork (leaf 70927023611969) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 70927023808609)) (leaf 469282267927)) (.fork (leaf 66526426865689) (leaf 51129237069837))) (.fork (.fork (leaf 4571585) (leaf 85221614641283)) (.fork (leaf 69826572574767) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4227369)) (leaf 639)) (.fork (leaf 55528894341157) (leaf 44025258081))) (.fork (.fork (.fork (leaf 476933612333) (leaf 70926889590881)) (leaf 4407803)) (.fork (leaf 4473315) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 53025075)) (leaf 56892171)) (.fork (leaf 464449839883) (leaf 125906229502117))) (.fork (.fork (leaf 53565813) (leaf 26941189365777)) (.fork (leaf 58186665) (leaf 861672761804897222335639683100))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 58384753)) (leaf 123705863938193)) (.fork (leaf 130307497500845) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4538837) (leaf 26940249612297)) (leaf 4325755)) (.fork (leaf 52212482138) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 130306155323469)) (leaf 120407194820635)) (.fork (leaf 127008828317795) (leaf 466194883345))) (.fork (.fork (.fork (leaf 38790127635) (leaf 585)) (leaf 1064700371882249584611865968782)) (.fork (leaf 871577492225609516479488393248) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4522453)) (leaf 4588031)) (.fork (leaf 141304224751841) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1158785629363652716749034913876)) (leaf 4456945)) (.fork (leaf 4522457) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 99509359386645)) (leaf 62128917192777)) (.fork (leaf 58022805) (leaf 4440469))) (.fork (.fork (leaf 136905372803241) (leaf 4489627)) (.fork (leaf 4424165) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 112705378295821)) (leaf 58384717)) (.fork (leaf 4292909) (leaf 4374825))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 57629541)) (leaf 69823350956087)) (.fork (leaf 62127843385361) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 127005338443943)) (leaf 436126442177)) (.fork (leaf 53008689) (leaf 13745036271623))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4325657)) (.fork (leaf 1228113899115955198964373258352) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4243741)) (leaf 69827243532351)) (.fork (leaf 4276505) (leaf 88520954929289))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4555255)) (leaf 132505178595473)) (.fork (leaf 140204713140347) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 117110136348821)) (leaf 99513654485013)) (.fork (leaf 136904298930329) (leaf 54319569))) (.fork (.fork (leaf 17043571204103) (leaf 467805692693)) (.fork (leaf 54303183) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4588003)) (leaf 1015176725534081272640691126410)) (.fork (leaf 54663675) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4555261)) (leaf 53332287332425)) (.fork (leaf 123709622509721) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 461630923525)) (leaf 1158785629363639204299945443412)) (.fork (leaf 95115071037453) (leaf 4456873))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 95115071037483)) (leaf 4506063)) (.fork (leaf 52883652708) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 438945358537)) (leaf 1143928535060736335292688089166)) (.fork (leaf 70927023349823) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 51129505521691)) (leaf 87421577486363)) (.fork (leaf 141303419248849) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46734412161093)) (leaf 101717107974313)) (.fork (leaf 641) (leaf 57252663))) (.fork (.fork (leaf 4424109) (leaf 117110136316053)) (.fork (leaf 122606352326811) (leaf 131403384971407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 443375084243)) (leaf 134702322458677)) (.fork (leaf 866625127531762202371785605150) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 54696447) (leaf 4374849)) (leaf 69827243728959)) (.fork (leaf 136901614297269) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4571575)) (leaf 4342043)) (.fork (leaf 68727060930605) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4538769) (leaf 472369652513)) (.fork (leaf 4309265) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 58384671)) (leaf 1138976170883411369896697167948)) (.fork (leaf 57662313) (leaf 4260175))) (.fork (.fork (.fork (leaf 4571543) (leaf 871577492225609516479219892256)) (leaf 55433817)) (.fork (leaf 593) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 88521357615247)) (leaf 95111044505643)) (.fork (leaf 123709085556881) (leaf 4260121))) (.fork (.fork (leaf 57465681) (leaf 460288582399)) (.fork (leaf 62129453998121) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4473337)) (leaf 29140078370853)) (.fork (leaf 107211712913411) (leaf 4522493))) (.fork (.fork (.fork (leaf 4424189) (leaf 86322064891931)) (leaf 139105067163771)) (.fork (leaf 70927023825015) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 92919001325703)) (leaf 4456961)) (.fork (leaf 99515801968661) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 44535120011273)) (leaf 4391281)) (.fork (leaf 85214231748619) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4489645)) (leaf 57088803)) (.fork (leaf 469013799703) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 58384705)) (leaf 53582199)) (.fork (leaf 583) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 40134926082057)) (leaf 445254361817)) (.fork (leaf 1143928535577249675705230868558) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4456959) (leaf 52228882915351)) (.fork (leaf 138004481663099) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 35736342749209)) (leaf 137997233119347)) (.fork (leaf 130303739125805) (leaf 47245819920))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4440525)) (leaf 871577492225609516479488393296)) (.fork (leaf 132505178595533) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53331750395921)) (leaf 663578176264681548157429039108)) (.fork (leaf 53332689936415) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 122) (leaf 141304358985919)) (.fork (leaf 437603017411) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 67626072694811)) (leaf 4440573)) (.fork (leaf 141304358985951) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 54499815)) (leaf 4522465)) (.fork (leaf 4555177) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 97318389293101)) (leaf 1030033819615609697566438064160)) (.fork (leaf 53332555767837) (leaf 56335047))) (.fork (.fork (leaf 135805190037703) (leaf 4227441)) (.fork (leaf 139100905971885) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 124807791796355)) (leaf 52229017165851)) (.fork (leaf 792339658304644129070137147440) (leaf 4424141))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 58039191)) (leaf 123709890928845)) (.fork (leaf 4506031) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 16084304263614980227)) (leaf 130304007577645)) (.fork (leaf 44) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55531042086981)) (leaf 5218911)) (.fork (leaf 4424149) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 66524279136309)) (leaf 123710025179297)) (.fork (leaf 124802288099427) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 141303419248833)) (leaf 4227357)) (.fork (leaf 123709085196433) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4522395)) (leaf 136905372803301)) (.fork (leaf 53823291506) (leaf 53328528777233))) (.fork (.fork (leaf 4424097) (leaf 172)) (.fork (leaf 114912724033613) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 45099130993)) (leaf 98416693764227)) (.fork (leaf 42334217707533) (leaf 4440517))) (.fork (.fork (.fork (leaf 4227393) (leaf 464584073995)) (leaf 4440493)) (.fork (leaf 16079734143533146123) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 15971647750865510403)) (leaf 141304224555201)) (.fork (leaf 35737416622125) (leaf 463107498759))) (.fork (.fork (leaf 49796268086) (leaf 136905641074869)) (.fork (leaf 86322065793051) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 70926084087889)) (leaf 140202833862815)) (.fork (leaf 136905641205941) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 136904835899561)) (leaf 4268551)) (.fork (leaf 101716973494325) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4260209)) (leaf 1109271653573455062324326301760)) (.fork (leaf 129207986053219) (leaf 96218744414351))) (.fork (.fork (leaf 4424177) (leaf 698225385127853240133640929290)) (.fork (leaf 105015105904807) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 841863304062557166928214507588)) (leaf 4407731)) (.fork (leaf 56548065) (leaf 55777923))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4366867)) (leaf 4555235)) (.fork (leaf 631) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 469148033815)) (leaf 46843117578)) (.fork (leaf 137997233119323) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571523) (leaf 56924943)) (leaf 35737416605713)) (.fork (leaf 35738356211759) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 66528037642341)) (leaf 56171187)) (.fork (leaf 123709622509781) (leaf 56498907))) (.fork (.fork (.fork (leaf 55450203) (leaf 135805726941411)) (leaf 470758843163)) (.fork (leaf 56908557) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4563499)) (leaf 58383297)) (.fork (leaf 4489725) (leaf 24740957921293))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 55024167)) (.fork (leaf 767577834835439090877182820374) (leaf 2698708711537573147103288501221146424141955106))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4522495)) (leaf 95111849811981)) (.fork (leaf 51407077454) (leaf 58384695))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 99509896421429)) (leaf 140204444672231)) (.fork (leaf 58399683) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53332287348821)) (leaf 67627683438675)) (.fork (leaf 911196409186092210184164016208) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 55827081)) (.fork (leaf 106114751783085) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 14844950634499)) (leaf 43432789811215)) (.fork (leaf 647) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4587983) (leaf 53332287348761)) (leaf 58384669)) (.fork (leaf 47830836371463) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4440501)) (leaf 52231030431771)) (.fork (leaf 4374813) (leaf 62127843418185))) (.fork (.fork (leaf 31339772813353) (leaf 66526963769417)) (.fork (leaf 53331750395977) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 134702859460661)) (leaf 4391267)) (.fork (leaf 123709085573265) (leaf 4440451))) (.fork (.fork (.fork (leaf 53598585) (leaf 4260167)) (leaf 85218258313243)) (.fork (leaf 4260169) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 2163392811492445440261135065858036871672676356)) (leaf 121510330736837)) (.fork (leaf 70926889607261) (leaf 437737251523))) (.fork (.fork (.fork (leaf 4374827) (leaf 841863304062557166928214392852)) (leaf 96218610196615)) (.fork (leaf 4342029) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4489713)) (leaf 136905775440087)) (.fork (leaf 4489679) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4407727) (leaf 87421711769627)) (leaf 14844816416771)) (.fork (leaf 4497955) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4358443)) (leaf 111610833232003)) (.fork (leaf 439213826761) (leaf 141304224751857))) (.fork (.fork (leaf 96210421899303) (leaf 14844413698051)) (.fork (leaf 66526426767385) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 140204444672215)) (leaf 40669405231)) (.fork (leaf 767577834835412069279418597398) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 58384681) (leaf 54843921)) (leaf 455590388467)) (.fork (leaf 112711552868493) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 85221748859011)) (leaf 138004616012003)) (.fork (leaf 56187573) (leaf 4260217))) (.fork (.fork (leaf 40132468775) (leaf 68725718491165)) (.fork (leaf 792339658304644129070137081888) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4440571)) (leaf 123705863954577)) (.fork (leaf 1168683104938148213610415063128) (leaf 57826173))) (.fork (.fork (.fork (leaf 43756789853) (leaf 33538661785629)) (leaf 767577834835439091427274276886)) (.fork (leaf 105015105871919) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1064700371882249584611597336622)) (leaf 4456953)) (.fork (leaf 58384693) (leaf 54628696190))) (.fork (.fork (leaf 132503030849709) (leaf 681)) (.fork (leaf 136905372803303) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 12 3 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dac0f24b99896607925c8c82d15fe2e425cbc26f0e0a2ba45768830972b091c0f24b93905a2e4644781e4971b2d0c4b68a5914aa09940b9866316992e3e5b989df13ba275c5c789dd13ae2dfc1448aa1154a2e342e64b8f92722a8c55482890b9a19e40584b8d934a19e41218b8b924a2e262a38950970f2d04412896513c2277c02e83bd10e2123c49c874b074e2e1644483d2970726044ee89d7080a16d40168b7a970326d410e4b7f96e60d0405887090cf2151c2e689511556090c4d24b5d8b12153c2068a3707260b5a4d2c8f316822094073874b00ea21c44d2848e96fb2de45b98b7d09c224942a387ed01622d4c4a8824300ea2d7424789d1154a0a225aec61509c224942a380b10fda2d725becb7316f21fb427080b113aa276c5bdc289154217325bcc61516e707cc5bbc7bb048623cc5ba8b77134a2dca5bbcb7705561b543dd8311048624e403a8a83091d2dde073882516812dd64d38b7392ca2d044388b718e9620925b7c9ff12812db6165839308192dae259875296cf10145568aa716cd2da64168589111e1d4c5af4b67930200b42da8b658b9a27441444b6387a6123a5b0c15d088e17ac2598b5f87362bdc0f24b5d8b9a2d4c5558951091e090c03a4b5b848a017a5acc8f116a92d5e2f18b558dd20fa25a9cb5313a227641448aa312712d4e2e68aa115520a244e9893896a30ff452886fe969f294c52b8b4d87fa2c9437f4b4b85ae294c4288b2707f92d260f28afd10a12d1e48b8b45915a2d0e4b6832e968319542b14b3f8b4e140a59ec2670a052cee37c850296730fe42814b37806a140a59ac9490a052cce3188502966308a42814b2f8a060f1c0d34b2d8a060a640d34b2b8a061cd40d34b298a0620440d34b278a06141c0d34b258a060dac0d34b238ab2175a590c20b0bad2c7e1da85d6963b01542eb4b1b92ba175a58cc7310c96140a58bc7310642140a58ac7310f96140a589c731097e140a588c53d0e612c3e0f38730961b253c3984b0b8c721cc2584c7b30e612c1e2518730960b1cf43984b038d221cc2580c731033610b257fc731051610b257ec731084210b257dc731127a10b257cc73105ee10b257bc7310f4210b257ac5030382034a579c50306fa034a578c5030032034a577c503131a034a576c7310e720d92575c731086a0d92574c73101b60d92573c731102e0d92572c90d0bad2b8e17285d695c31e4c2eb4adf8906175a56ec12b0bad2b6e43285d695b3154c2eb4ad783fe175a56ac6ad0bad2b4e1d785d695a3012c2eb4acf872a175a566c5d700660a5a565c5d706020a5a564c5d7092e0a5a563c5d702820a5a562c5d7044e0a5a561c5d7078a0a5a560c3db01a52afe03e80d2957b23ec0694abb8bd2034a55cc68901a52ade1a680d2956b1ff40694ab38836034a558c0d3126a2032557c0d305e22032556c0d309162032555c0d310da2032554c0d30ab62032553c0d3041a2032552c0d3076e2032551c0d300ae2032550c0d312be203254fc0d30e7e0d9254ec0d3086e0d9254dc0d301ba0d9254cc0d3103a0d9254bc6770bad2a5619f85d695271fac2eb4a9186ca137c0694a8f86ca060c0694a8d86ca22fc0694a8b86ca16cc0694a898d0e0d92543c36510d20002542c365040e0002541c36507620002540c36500a2000253fc3650c8e000253ec46b034d29ee08681a694f321340d34a778a76069a53ac1e3034d29ce1cc81a694e300dc0d34a6f929a069a536c635034d29ae18381a694d301a40d34a6791d2069a532c29f034d298e21981a694c3069c4ce850294bf069c34b850294bb0d740d34a5b834e23842814a59834e0a3c2814a57834e109c2814a55834e250c2814a53834e0bf42814a51834e1ea42814a4f834e1ef42164a4d834e12bc2164a4b834e056c2164a49834e22342164a4787ca0a5a522c089052d290e4848296948317e414b4a3f85760a5a51ec761052d28ee21685610e6128e6109842c946f10b412b8730946b069c096880c9467069c433880c9463069c2aa880c945f069c100880c945b25fc14b4a2b82c60a5a514c893052d289e2c78296944b093414b4a238dc20a5a510c3e3052d287e4828296943b17cc14b4a1b856e0a5a50cc759052d285e14b80670bad285614b88e70bad284e2ec829694230a5c14d85d6941f0a5c21785d6941b0a5c06b85d694170a5c40985d694130a5c28485d6940f0a5c0d685d6940b0a5c00385d694070a5c4cd85d694030a5c27d85d693ff0a5c06685d693fb101c14b49fb89de20324fcc8d1101927de2e3880c93eb105c40649f3818220324f8c6b3101927be4ad880c93db192440649eb863a20324f4c80d0dca034a4f3c80d010e034a4f2c80d120e034a4f1c5f710192786406875f01a5277e40680f501a52776406851f01a5276e406838701a52766406802101a5275e406897501a52756406833501a5274e40687e101a5274640684d501a5273e406848d0001273640681350001272e406886f00012726406855f0001271e14b830d0bad27160a88296938708dc14b49c18d9e0a5a4dfc00100e220324dec00111da20324ddc0010bbe20324dcc001054620324dbc3dd000126d603f8000936723f400049b18bda00024d7c001108a0d924d6c0010a6a0d924d5c1d9000126a600087ab06c9269e000887d06c92696000857106c9) (q (ReplayFast.packedGroup 6 0x2d7c52b8c6d09e624dc1858b29165a2cbc1fe86ff10a21f643548b498dea24ac42187f096bf071436d824701da2d7a636cb4f08c619fc20684cf146e2da4636854f16912d3e26783f30b421f645a74d2188c62d361f985a10fb22d3268fcc6d05ad347638a877e9a3703ac3bf4d19858a19e2670cce105ad345e260844e9a2b319c2a785a1081a118c33f4d138d521b6a688c40d0a9d32ae65588dc9a1f30644244b7597da2dd2686cc850d35342e1c182b89a130b1409d80630b31341e09d806311452d5e61c8b569a0b31340824b59926e25825abc3cf0da62d5c0978b589a0731340ee4d01931e33fe1588cfd82ba2d2e5a58b4704f533ee2ca8115089e33e6336870099ef10141a082c519cf339c2cc4cf58cda0ee4679c595089d2d161c98b45014933c6467878e99df13b43264ced92962ffc3194ceb8e561e8a674c92509c211644518ce780c6206409d874109f2108a672c4230276018a671c38302bd33865948b2f07fa2db64288b4316da153a656ccad04b9337e60c8ae504052a7e54f8aed15e606ba66ec0ed11b1336e46e8cd98dd6032c2b4896699af1d4c2794b4b83f6049c5a5840c99ab03b41cd4cd398b61112668c5cf127e086c32c83eb16f12d265a5840d03f62d2416b84b30ea628dc1cd8af910a1333e63284590dd6259c2b480cb11ba037c36681e90a7e15ec21c874106b213e439584230f4604ec1e1806302da166448982c5005a19e42028925023e151c5a9888916c624e44a88243193e0a82666c8350fc9332e5208542999313b40d44cc786be217a662c47d0245328654a8ca09987325c2a54cc197da068a65fc255197b20640db8741100932ee52f83c8997320a450482ae996f2fbc57d83530d1a0bb449887970a6e2f945458a8f159d2dfe5b98b7f0cf224e455485cc951314045448292996b2d0441280e716fa116437589670ad2032c46e80df103132ce63c893899631bac40c896701be15a446e80ca995f151c3848288995b259c2b480cb11ba32ae06f88189953326442f4ca7919e1c2a5bacc1110112d8e4d48b6316e932965ea82ad0eba0efa5a9c3410c7a0e9c2a389250e1219e45a94ca38b3e2022650c62d0339327e5408a851349327654a8b2308820bec3c64c9b988e03fc4aa85c9045d32661af89a2992f1de44934c95824611f42b34c938d2632461c183ec991f150c5aa4c8d919e0dc2645c4ed0a213226316878c990f1d1c5aa4c858ef20782641c9a319030d7c4c94b85950e2a1449c89a913b22dd42478b8507a62d4c444867918fa18f263fc95112712e2e4e889d30b9a24e433c8b8a98fb24942a34c7b96e6138422c819698f325441214b79832e20ec0c28b7898ef2bec57f8c758736079444780ec969721445938b2b1696319c37f8a5114ae31ca5a5c67f08c609942d082cb07262d2a639c3fd05ae2d0c638c2cb072531be63386fe96d72bec57f8b6a98db09941658393081a0eb42a7892b10a226145938c6b88c616841fe4c6983d202ac3f288350dce258449b84f30b122e44223834f083a0ee42ca844f0cda1c0408a82a098cf25b43314b43968605ca5a2cb45013931963f68b7896e702c45b94b7790b62dda631c655113d2d5612c8b5498c302544884c5f8bfe0b0a62ec76908a5316e07c883698b314a40e84c57871a00a262ac97d0ce5314e19e87e898a313740bf4c4f917a16c2626c26f0e09312e20180ae989324843084c4785b61e1a622c4730231310e1d1804298830c3c3da4c3f8952054a61ec8850af930ee11e86d098730f340394c3781c6208261ac515037d30ce1bd80149863262c3414c2f868e1fd2616c4e9031530ae46485c09853104c05d4c2789ca2d62612c18716b1308e4618b58984316dc5ac4c1f84ee2d6260ec71116b1306e32a86c698332d641f385d6982f2d6404885d695cb2b945ac4c158a4a2d62609c1cd16b130461c48b58981f00945ac4c0d92f22d62605c66f16b1302619d8b58980f1f9c5ac4c0589b62d62601c17d16b130061528b5897ff2d643a18b5697fb2d6421d8b5697f72d6440f8b5697f32d640de8b5697ef2d641bb8b5697eb2d644c48b5697e72d643408b5697e32d641a28b5697df2d6437985d697db2d641f885d697d719540374be991d62d625f3c5db16b12f9632a848906c92f8e3528b5697c30ea45ab4bdf808e2d5a5eec95316ad2f6e31f8b5697b30c4c5ab4bd796ae00ac14b4a2d945a2d5a5eacb570cea0a5a5e9c92316ad2f463098b56979f0b745ab4bcd8f122d5a5e5c47516ad2f2608d8b56978f215c5ab4bc58a8a2d5a5e1c1ef16ad2f061d28b56977f2d643428b56977b2d641a48b5697771fdc5ab4bb996ae13ac5ac4bb796ae06345ac4bb596ae232c5ac4bb396ae170c5ac4bb196ae1c745ac4baf96b210545ab4bad96ae02f45ac4bab96ae24bc5ac4ba996ae25645ac4ba796ae09cc14b49fd93fa2d5a5d2cb57050e2d625d1c0c716ad2e863118b56973f1e745ab4b9d8f020a825a3cb47168625b4018853305960b5c13281730cc62d3a5ccc75d16ae28b45148b5a970b0d045438a8515022dfc38489390a8e26a45ba863d170a123a5cdcb0110a218842798b9115fe2bec2a7840d17362d0c4b68b4715fe09940b98b8d0cc60c2c5a7841d05ae0d3c299844704f6049c5cc4b9b859600c41c9827b05ae049c51b8b6b8736) (ReplayFast.packedGroup 6 0x53c2ee83590e561e8c1e1816d12262d7c6da8b8308c6047c63b8d2b09e626b45c34b5f9ad602ac3f288350dce25846368b5f14c2350c5a5881915ae2cb4185893718d213cc2bd8b931a561d0438a846309f21dfc5a684230276018c4b281970b320b145bf8c690af633dc08f8b5311122f5c51e893709e62e445d38ad315a236ac6d68b7d0e7611640e488a306aa11b45b789a700ba2d8a5b7cbc915a228545b78b8100ba0ef46314b6f95a62854439813d092627b4166891907ea1094362879f14262dbc084821698db296c6364b5f9ad602ac3f288350dce25845968a611a862d7c185893716d213ca5bfc9a9135e27544ed896516f626945bf854704862a8c63f4b7f93aa276c5bf8288971f24643628a1293db21cc24982cd07ea09443cf821700be27cc4f689e2999715b42494b5f9ad602ac3f288350dce25843cd88d91656214416b8db508c6261449586a916bd2dbe3a38b6f16aa332c5094d6b903207a42bd874109f2108c09d80630b32065c1628ad315a22b5c56a8a15165a2cac5308d6b171e1cec2318b4f1b6a2d34185885112ca35dc6ba81e90af633dc08f8b5311122d8c49c8cad06aa2f244fe8bd5196a269436682431b6200fc29f89510c4e183c15085471b46136457f8521011e193c17988d9172a1aa438a877f039228fc02f849112321b146d9848f12ca269467b811f1b62189c5a0882507a61d2c0fe8870971f20640f4857b0e8213e4211813b00c6166459682c512ca32d45c786cd061600fc29f860f05421364290808f0c9e0bcc63b88d89b7b1e6c4b04dbb8dce20d26dcc9fd0439368e22183d516f52d165a282d6999b02ac3738ccc935b18841dc8595089e19b43808b2d135a0a8408a81970af632d4366853f01561f9441a86e712c224dc1858b8f1b4620626dbcc4515d22bac1634db594aa29645a64d95986e3652644cb1f191136ce4dc89bd1425358652982d714be294437f8b3118ce15cc13282ed0596076c1c98acf0e2a35826d8c045095605545b183a71271329e567878d194e11926d7c589088e0d3c062820f02d20afc01185af10a61e0438082a10cda2e4422784f30b2a18841dc4dad98d2220c65a81969b57039c4128b409b5328dc68fcd1f1b4f2db46374b4f969e2d2a6d2c53f04692e362318a2f1466295452c8b8d169a181414a80a517ba06aa6d1c741058a34c627c8ce599ca16625a4c3fd0dfe1f645a44b7b86822494384867916f52dae5b58d311721368651f838501d5367e2bd81e901561f9441a86e712c224dc1858c7194b62e3463882d69b3b07a42bd4b89996a065a5c5cab1155e2ab4553834116a62e2c444828916c61c245c489389b3701945d887d296a32cb45948b4384ca2d0c6338b5099b7037c66d4d9988fa0dd26cbcb7309c211640cb4d958f722dd25adca2d187a286c5e6844d16b52fe62148bf911c5364e61e8bd513ea27ec2b24d8d987a2f546c64d9198b62c7c140808512a9363e62d8b1f0502240c4aa4d8d904e2f2c2b24d8b986226cc1694d8991061cea6c3c2650c0936162238d3f15fa07926c1c16d1225360661e8ae5072213da67ac35f100d2e761858d01041e05a415f80230b5e214c5ce8701173633d25b6cb2516560ff45b682d69aff0eec36c82f4998f331c4034b6b96d60b5a6becc3d15ca130c042828109ee25546bdccc500192d7622c8c650b992d8651b8b609a672d746994d15965e21442a78d15081931b65298c6c9a0f108c68383549af30e0c0564d15965a34545288a530dfe0b5c6338ce1872609941654d159a2a3382695c82d111e1b6c0f28afd10a20b5c69586a8972b2e540e24d71899e35c26baca851ae935de5438d759a7632d26b9c46307e635c62d087d916a131de580885115fe071433f840d0a9e31da66ac88f19a931de63b82d7130a07944958d6f8d52091a6b6c6e701ed35ae0f48883196935a65b484f29acf0b340048a5c9acb20b42794c878a86321a6b1cb151632162a6aac5c9064e35526b0cb1f0efd350e5a5840d075a153c49588511a860b5a6afcc4b06d1357651b8b61069e188420e84f3061634545b44d299896267a5c9c82d17261b6c57e8d289ab728e452e86250ada06c26acc4ed0365355e252873a9aab2b9c5748aeb159a351c22d4d53972213ca67dccfb0541354662e86f09a9f16543b2822e9a2334444284d4d90321d0427c4d4b814a0ff45a186049a930e440304d479922185a6a2c53906be02ca6a1c9851656350623186ff0fb20fca5a5c4cf04ca0b2c1c982d69a67111c67e858907362be46994d2d9a3e1624223834f0c421074279830b105a34b436d4acd88f62b340904cd18a26334267fccff00352d1e5a385ba96f309745bc4b6196962d82680cd01050933f667e85ea9a7f2d2c2594d3d85ae1dfc1c98714969b133c5a64c77946e31da5b5cb4b146e2daa674c92b130a0b5a656c1e90af610e41ac872b0f460f0c2638cad19d20b1436685470a7e0a8464f8c79170934ee1508d398a7e1b3269bc35f0a7134d623e800294df31543388a6f039d34ce16b88511a630e4c6884d2f876603aa696cb29165e0ff416b88510b421aa42318d2b930a24aa67dc3b919f534a635488509a4f13043b24d2582720d9a54fcc49153d32b66568b789a4710fc2cb81ec9a2b295c5948b2d165e0ff437f8d1510a131b63cd88d9146e))) (q (q (ReplayFast.packedGroup 6 0x2e762908b4189b2183c5a04daf829e2e565ca8daf1a3e2e7269ecd1f06152e5668a8dae968300fc3668b88996b32d4366853f150e0a825becb7d032d32d665a8196969f19fc5a784629a73327c1504c7998f234e45a04c79950a0a825becdab08b22df25a0ccb5032d2dc65b88b409abb294c52d8d5c96d72dac63c89af16852dae4d48d7112712d0e4b289a49ae335c45a180d3112e0d925a1cb43101a1f8c0694b43800222dc1b24d719ae22d0c00085ad06c92d0e406833701a535c6069816706c931de01687089a67317c1484b63993e090c5438a850c7a25444448b6312712dfe5bf871316fe2e24366803f0c1e1364290808f0c9e2a9c699830b05e6236463b84631ae21a741b1880b128e1b0c580885116860b2c5b584f3126e258437388350fca02ac0f488830af603dc129860515fe2e543548b310ae60bb40fb83970c2e2a8464f8243150e2a1439d8d3d171207a4441873b0af631dc2318b0110a22bfc5ca86a91542327c1218a87150a319c2d083fd14a60b5c40c83930e82103427c854f084604ec0cb806319ee333c2cc811f0b9a0b146d88b8512a211e45a68c6918c2326a634c74918ee118c63385a107fa2bfc57d8aed15ce31a45238b5314ce10440a58b9119da02946278bcd099207943be8cd4969b319c2d083fd14a60b5c1c9871517aa2bb4573877f039228fc5148b4d1b5a299c5aa841102962e4467680a5189e2f3448e84c896ab1dfc5758ae70a862b345aa8c470fa21d1c68d86b5045d34f637f8a5705ae20641c987410e2a13e4211813b032e018c67b8ccf0b32047c2e682c51b622e144a884791a7a2e24441873b18c21f7c64d877e9a7b34f45e589290e5134f622a8bd518661aea5c9cdab16fa11640cb4c9b8e9231a462d8c331252102c3948627144e270c6c689f915ae227458f8c9a969b31440728cbb17c2052a5bfcab916fd35c66b883f2991f0ab451383bf107227ec3a38b4d191d2dfe5c486cd007e183c26c8521011e193c5538d3306160bcc580885116860b2c5b587ff0076236463b846315fe2e543548b7f17262dfc5c486cd007e183c26c8521011e193c5538d3306160bcc580885116860b2c5b587ff007613cc49b89610dce20d43f280ab03d2220c2bd825311b231dc3028463166215cc17683970c2e327c1218a87150a31a469e8b8903d2220c2bd8c7708c62a8464f8243150e2a1463385a107fa147440c873b0e8213e421180b50c3604ec0cb806319ee333c2cc811f0b9a0b146d889d913b62e14313895108f21ca435582149a7b1bfc52888b306660ff440c80a50e7616843a08b91099e13e424288e5084630cc05a861b0276065c0318cf70b32047c1628db1170a189c4a888a708f229bc077872897272e4c52b84d31a792e4e37f8c670b420ff452983851a792dfe5c486cd007e183c26c8521011e193c5538d3306160bcc580885116860b2c5b587ff007613cc49b89610dce20d43f280ab04a6236463b8463166215cc17683970c2e2dfc6348b93158a07a42bd8c7708c62a8464f8a87150a29441fe88190b42133c472819719ee333c08f85cd1b6217845a6862715263222562c6ff18ce2d4c2d08a4707f92dfe5c486cd007e183c26c8521011e193c5538d3306160bcc580885116860b2c5b587ff007613cc49b89610dce20d43f280ab04a6236463b846315fe2e543548b310ae60bb41cb861715d62b9c5bf8b890d9a00fc30784d90a42023c3278aa71a660c2c1798b0110a22d0c1658b6b0ffe00ec279893712c2094c46c8c770c0a118c1f98aff15f62e543548b310ae60bb41cb8617182e2bac5738b930a862b345aa8a97188e1d1c0fa8a17158a2b245658d2f0b420ff45288a530f2a358437f82d71722287c3ec8393014a202c2068d430a9e31d25bfcdad0dfe29445bf83fd0a862b342d08b55152e311c3a381f5142e34ba644caeb15ce32226d6cc6716a616841fe8a53147e34f2697c4cf18ce202c37f8a5705ae0e4c38a8d2e97232bb4573814b17d2308424d4d2f8efe287c6974b5387e62bb45738c670fb2168434e83fd17ae32ec5df8be102962fa424d4b7f98ee118c580885115fe2e543548aa1150e2a145288a5707fa0b5c40c85a10726133c38a88e50efe16740cb8ccf0b9a17846198026969b1d34453802697272e24366803f0c1e1364290808f0c9e2a9c699830b05e62c044288b4305962dac3ff803b09e624dc4b086e7106a1f94055825311b231dc2318b310ae60bb41cb8aa115da2b9c5438a850c3a1efc24283fd0296168467684cf18ce313c47286ff1032065c66785cd0bc230cc4bd4c6995d62b9c54b8b4b963e07d2699caa114aa0ff45c486cd007e183c26c8521011e193c52c88190dfe34cc63388d90b42118c63b4d33954e2a94551879b05e6258418586e713ba065c41a85cd0fca02ac6674d8598962bb4573813118421eba5b0c44716c236146998850935b17741ac4d1f94b6296452a8d1e96e72dcc1444b65951a2a3c2c54c6597aa03ec50d82169b2f365c0cb845909c2319449285cd16ee2744394861b051131ee0cb8aad154e116463d8c6516c934ae62f8bb9175e25a25c1ca95163e2b8c316819d062a33c40dd4db593ca08225afcaef15ea1e326a1ca3f0cce213c28c4c6d92a2160a6b5ca61103235ac05587e5106a1b9c4b0879b11b231b46a18daf032e) (ReplayFast.packedGroup 6 0x27f461b8b80994b28a461e8ca49db328bc62887f29daf31041ce4ed59876025a769cc5115de1602768cbd5187a1aea767cbd5187a017a766cbd5187a0efa765cbd5187a085a764cbd5187a159262ecc5d11513b1e61e8ae509ed3b165f68c371011330661b8cc0951330dc5f68a889d8730dc5f682929d8330dc5f6850099432b8c6158ca098872bac6218af50e41312662489cf12893afe02e848f10e218f47034beb974a1de43658bea983730fc5738c1a96e3259443888f316e1346e51d847d0af2346a75eca3b06be08cc68d4ebb94761de43648d1a9d7328ec1e58d1a9d6f28ec0a68d1a9b5f20640db8daf0bba1a524d6c8191b5e26b2675c35519d60f0c2634b7986aa2de406585689a33065c68c85cc96bb2d740cb4d839b06065a75ac197058a0d02759c19708b21382758c2890e5216d423c4b7785121ca43848b769b4b0a242da811e99c3338416b4cfd873600ec3a987fe98f70e6c1858cfd18f52d061cd803b19fa1a2a66bccd70735337666e839a98cf0c2c2508c67126e016267fc30b007633fc20e4b618616111c63d4b5996b20c2a67bccf705e60c2a693c14b045e2d846934b9d973a094c0a54d1782962d8468b4b5196a217ec1174d6d845e35b45a04cd185421cec6d28cd099f30a8467c81149d5f00b42e64d879b0e0292680cd010aba1282756c6b7094135be4288d6f03c92d1e428877f168e153a689cd1310a13aae44781e49a7f34fc0f24ea98076111c3454d57807620b43ff4b95972a355a509c6d90aea284a753c6d907b13a9636c87a49d4715b41104ea18ada09aa598c1390f5a2cc2581c1390a1e2c0a567c13908ca2b3a74fc13913413a7609c896a9d3711f40dc8b0297cb11f438f8be49d3311f401c4e9788fa0c5a74ac47d08113a4e1af837316053a461af80bf17c93a3e1af87369d1b03240a28a1293c703243e489e29b6b03241778db49d17032449d4e89819218aa743c0c904212976487881514b93a164878881142532ee487849d19753a0e48786289d03243c17c4c018a1a08e46004e7f8a1a1ddc5674ab38a1a13c45594e7d8a1a063c5f24e7b8a1a1dd273cc50d02f539de28688ba99ab0e0c00e8cd49ceb0e0c2b98b309ce70e0c3928ab29ce30e0c2664e6f87060602736c38311a539ae1c186689cd30e0c2004e678c1209444f14e658aee0db452e4bbb8aee005c5dd4e638aee08b465d4e618aee21ac6da4e5f8aee1cca72ec72904e20b7a72dc729080a11e272cc729124a2dda636c9390c4e0e9c0aa4dab9272189c6368daa9caf1de443f8b309cab1de40088b029ca71de44778c009ca31de429b8ace9c9f1de41418ab29c9b1de430f8be49c971de43db4e498ef210c2723c779032139163bc86369c871ec465d4e41829232ea71fc69d197538f606c8a5c9c77142c52e4a39883e28e271cc2ff177537ae3e28dea9c6f08ac5094e35892a284a549c87b152538ce0998db49c631e646da4e2f8aae36d2716c56f1b6938ae0b289e29c5312ec4f14e27838e3352712c44b19a9388e4178cd49c43050c5984e1f86062cc270ec4991661386e05381109c33206c5814e17908e2b3a70ac1951565384e2e58ab29c23235c5594e0f8b8a2f92706c1c511b1382e3f280aa9c13101408f4b7992ce2de26aac4ab1aa9381e4448d5587a62dc26c8cad71b2130e661c8bcb03a613d42bf4da198b636826a1cc5b1a85352662a8d48988b31146aa4e0598b62552701cc5b0d4d380662d86409bff316c1d54dfd98c2080a6fdcc5500c137e662282c69bef311422d4df5988a1dc26f9cc45107937c6627827e9bdf30cc33e4ded938e129a6f5ca15097137a661984e69bcf30cc0174de5987221526f1cc390a81378662f84c89897312c24d4ddf98be1cba6eecc4b0f5d376e62581469bb3312c1824dd798620232626cc4d01e1375662f89689ba730e411f4dd198be174a6e7cc5f019d373661989829b9730cc3f74dc998660d0a6e3cc5512f5371661882d29b8731540e74dc198aa149a6dfcc55071536ce62581aa9b47317c1944cad98be19726bacc5b01d535de62d851898ff31843574b6998aa19c25b7cc55004d31d662d874e9ac328ec4004d2f98562272549c9e70ff12b16622870e9a372fbc0364b5598b601226d6cc2b03393356530897096cf2f545b34b9195e2314c3834c65987a31926daca2d1b692e366258b8c9b7330dc6dc4cdf98c2337a5bacc3716e92e6661e8b9899db312c6764bf998be2fe25f5ca9917d532ee5eb8cba9b37317c6cd4b539896203c5dc85049973316c65c4d9595b63652696cd5d1a5935c66b883bc9937316c18a4d098296226c41a4b8b88fa166a5b3cc3d00be096c2b24d8597ce36125bdcb630a8e2dec16281969a7330e43c14c77987211c2667cccf06b21cac3d183c302da065c4898b630a8e2ab455389d513b60a2463b85cc99b7336c366881903d214fc2bd8d3916ce1d04121811f09f22e2c2118d09032d328e5f68c370482328a698cb1f10b93206640880696cf20645b387411a621dba634c35f0e052d3641c8a1b1b192e1625088350d6e1b9a6d8cbe507061e5a69ecc4501f936ae1558daa9b071cac3d183c31b052d460b48b61841e340668080c5069e2d841658b51088e34f42c44ccf9b5e177440c4cd199a2206263dc34f0839336e40c8cdb18f533de3278c67811e)) (q (ReplayFast.packedGroup 6 0x31f468c8d4d19c93efe5b18d4d19ca3ad47d58e5a9f8726c47034fad954e2a845b189ad1b0626047d681e91c1636ec5ac8fc31f5a07a47058b011a222d3c4a38aa717360ee44f28c4f15fe2bb45738afb1f7e33947ba8bcb0eaa3424676884b1d2a3f045a38a2916ce3b3c0e48da91a7e335a7e1ce5b1cba3abc64f89db13b22a1c54085511c0d3f065758ae7163e1e9c3c64c9f950e327c5408f0998da269c4d48f089f7f2a1c64f8a811d6a2dec70489d913b631b43558e069f5b2e242bd8fad1b113ef628d8d08967b2a9c5c48b6316b22e746dd8e0b03d215ec6c48fad1aae03bc72d8fbb9d6a35346724fad93ca2d8c5438b01193e34446a68b4f19ca1b0c4a38eb516f6382472d89d9169a31b46438a27138636344fc8d2e9f632ad455c8aa71f4a2bfc5808afb0e26186c7d88d1f1a223eb44808fb30702319c7dd8aa71f5a24047d98c4f15da2b9c59e8ced0eaa2e727ddc3df168a3ee651b8d3f19f932065698c0f107e17c46998c811f052cf65698c0f08d22cf46ac8c1d16fe17c47c14fad9a3e2a9c5b18aff15f6396c75a8ce51a9a15ec0f48e0b1b762d647d98fb716c6396c75a8ce51a9a15ec0f48e0b1b762c046888aa717360ee46278aed15ce146c6848ced066217bc7568fad16893ede51b8fb59a7e335a7d9caff1e7d3ec65538b9b077233cc5508b631aa6355c7a18fb11f4a3e746748aa717360ee46798aa1189e2e245768ae719da3ecc7968f251c1625bc0418dbb1e463eb47564fb3954e2d8c5ac8dbb1c1607a42bd8d4d19ca3ad44808e5a9f632e740778f251cb62d6475a8dbb19ca3ebe7058d9d9b3a35325cecb9b07722e245ce8d091e773cec5ac4fad98422cf27d5c9db13b22a1c5408fa98d56381a565ca1d022e34ba7a1cfa515fe2bec7a14b3d872e342c0858e9f1a6e11a460b8a87181e2cf4164883f16fe16347738acb18012cf66078c4d1a662cf42c68b7e9aaf3e9457f8eab1aad3e9e51283fb1aed3e965c48dbd19ee36ec79d4fa395da2b9c6128c4a9dfb2a1c54081291c0d30066008ba91df93e864ed89d9104e2f2c5d08f9f9b1608527cece0d15fe2c046b74f9b84c63b0268dcb2100d6346a626caed15d231327ccc5170fa237ea7cbcaab155239327cacaf719ad3e4e78f898113be27744eb8f0b1d5e2aac5548aa116863ac46594f919aba2db42c44f8f9a3e16227c6ca2514523dd46834f8b92ca01746b88e7c9f13187428e8e3e9f0f304c7604f85962634445918c729f07130c7634f81954a2a8c5f24f0b9cb63c2c5bb4f7f91563b027becaf71a7d3dee4eb89dd1a322dca7bccbbd181a301c7ba8daf14363dde1c78eca9eeb2e546a64f73965238427b8cdcf198e326a7b7ceb316ba396455088f516e53db656b85c916a93dae2e48e049ed31f7c0e48da69ecf34645b94f319d6a3cc27b2cce91a253d8e2f08dbe9ec3321c77c807b171d3d7e75a8cae9ebb290471a4f5b9d5e32ba7aaceb51ea93d666098a889eaf2d7475989d116e53d565bb8f4d1cb13d4e70489811d5e27446d24f51934e3d3e4b28ebe9e9b274468c4cf79b7a33dc6dd8e0b19b53d2e4278eee9e93251c523861d095a38fc5d88ece997716fc65d4f4797c63bba7a2c3851c7d35ce2678d729e8728dc7558cdc9e8331ac52b8c6e9e7f34fc7544f3d9956336279dce0b1e593ce64a384cf1d1631ac6c3801f17b2390a79bccf916c63c7c4c089d71d622a847924f0f9e1e296c6744f35984e01ac28b8dda9e6728bc5188dc30d423702798ce5916ee2a8468c4f2f93ba2d744eb8aa11d662dca796c1e91a7615ec795cce71e293ca668e8ce11b5736ac6394f2793ae2dcc78f89dd1d5e32bc5b18cf91a3215ec6734f259e3e27747578e591cb634645b18f1d99ca33e478e4f2394b2295478dcd871a9636ae5928c6e95072e546a68ce513ba275c63e8f139e263462790cf1f13be27744eb8f211506277c4eb8aa9154207e42a68dab172a3c646574a838c3609e47578caf14fd3c8678f89dd13ae3c8478f898113be275c5548aa1024a3ac46d54f219e4239644d689df13ba2a8c5418ce51a9a2e5405a8d831e3636aa541c9dd1a3129fe6d58a7f0c4e18f40aa4a7f94fe2a0c4d24f219d5e2dda78fc9ad1b053c762bd8d4c9e373abc72d4f1999ce3ad278bcc0b1d893c564ee89d716f53c4e75a8aa1195d3c464f089df1ae2318e10a8c629e1f296452a84cf1a413c3678689df13ba275c75a8d1915562aa45508b43195e32ca786c9df13ae31f45b98f0b954a2a8c6598b429aab017424788711272189c138878b0d3e3552647cc3d18aa323a631c96500ba318a703c05d091e21c449c83a71c0d3c2602e848f10e2189c0228d549e0f2f5461e838f0ac935f662d8ad71af935865d386d9001e35824ffc9ff0db217444a04f0593721b640208dec9e072e9c2b689951ac1343e52f81391236343a780c9ff0192067c4a04eff93fe243c46f89409dfb0e0c20780b69df72ea4304804d0c893be64ff8609084a250277bcba70aee1a3c6b04ef594be1de42338d0e9de71de438c80b69de32e9c0da8d609ddf2e9c0d28d609ddb2ea410286449dd727fc14689409dd3297c0838d0e9dcf297c1678d0e9dcb297c04f8d0e9dc7297c3038d0e9b1f1e9c56b8d8e9dc32a6c61782d89dbf2a6c61781129dbb2a6c617860c9db72ba462088b49703) (ReplayFast.packedGroup 6 0x33cc6278aed15ce3fe40f48e0b1b763ffc5568abb03f22b045ac8f3701de25bc5ce8d8d1d593ffe7fc81e91c1636ec6a98621077233cc7d28f9d1e8633a47d88f2716b22ca45968d731ff207a47058dbb1aa63ec431083b919e63c9c5ac89ad1b062cb45948af11fee3e947ce8f4319d2313c5b18aed15ce2a047ff8caf1d5e400c7fc81e91c1636ec6a98fb10c420ee46798f2716b226b46c18b631ffe32bc75789471e863ff45968b291e5633947d28f9d19d2313c5768ae714a2400413c8f751fc2115406a8ca51a122a5468e8ced1a8a3222801cc6f18d6400c5ca82791f5a03bc4b780831a123ab476e8d86a007251c5968b291f9a3f845c3861d190d40066dd8d530c420ee46798f2716b226b46c18b2915e23e947ce8f4319d2313c5b18aed15ce2a047d680ef12de020c6848ead1a963b766768469072e39e46858c4d172e0b2476e4fff9ff207a47058dbb1aa63ec431083b919e63c9c5ac89ad1b063fdc7d28f9d1e8633a45b18f79172a09e44808fac9ef3251c5968b291f9a3de27fecb2d16523fee59e8ce09ff3354c7d8857b1fee36ec705857b1aa62d8c7fc8abb03f22b047f38f189ff3336c6a98fb1189e2a1c5768a8515ce39cc1cb8ced0a362e7259ecb3d18e53cae5b18ff518f927e60fc8d4d1f8a27e27fbcff7155a3cac5ac4ff796c631f46a68ce51feb34644e88f5e9f7b352c6c38b3d94a231ba7d6c9811d62396c4e88eae93f32d8c4808e5a969727144968e2c9ef33de47668ed1140e286c5d78e2d125a321a7bccfcd128e3de47e688e5128e27144968e2d16de2ee45d78a7d1d9e31bc5048f8918d53de66438a1b01f63b3c6378bb1175e31ac549c0b91c5a284471f4b87943620e47664fe19f9a23944a38b6f0bc227ec6378ecd1da231ac5048bb11c7d3f3628e83331f9331bc6354f258eba32944fd8b6e9fe729046bb4f199e32396a7f3cb891e5a336c6278aed15ce03bc4b78b9d18ce36366768dcb972e342c1cb4fb1954e27945508ab9156e3ec46e5840b05c636346728f751fce33945538b9b07722c0468f8d4d0af607a47058dbb16b23ecc7f78ff1145202cc7f94fe79aa6355c7f38b9b077233cc7058dbb16b224047924fe783d215ec6a64dcb9f622adc55c89e5189e372c4948fe7135a360c5508aa715fe2c0457d8eb519ca3dd475789dd1fa235347e48c870af6251c47281e91c1636ec5ac8d531f6634447e78fd3141228a45108b4719d62c7c6088fcd1da22ec45e68f891f6e3f5a7f3ce09193e3f9c7f08aa113ca2a9c68f8b87160234445a789471a3e289c4f28aa71f4a2a1c57f8a8115f628dc69f8cd719fa2d646dd8e0b03d215ec6a68ce516f627644ed8fd91386321c7038839022e2a4c7664b87970e2c046888ce1169e251c3618a27189e3de44e18d2f16962dec4fc8ecd0a3a0ccc6d34b879f662d646dd8e0b03d215ec6a68ce516f627644ed855104293f866a98aa71fc233946a6857b03d2382c6dd8b590aa22e1a7f3cf7519ca3f9c5bd4dcb954e2e6c1dc8cf315423f1c7d88ab715722a9c6e58fad1aa62d646dd8e0b03d215ec7df8c9f1f7638226e5cfb115722a846278aed15ce372c2988c8519da2cf47d98901154e2e6c1dc8b631cb63ad46728d4d0af607a47de8e0a9fe732245a34ff19c16313c5768ae71a6e33b428d8d089fdf2a9c68f8d4d0af607a47058dbb16b23ecc7e78fe3128e26b46c18aa116c63b3c5e58e5b1d5e3f447e94d8d97122d8c78a8eb516f6396c4808d571f662d646dd8e0b03d236346c44da99602355c6888b4f128e3e9457f8afb14522d9c76781c91b5234fc67e4d8d960234445a7894717962d646dd8e0b03d215ec33f8c4f172633645768ae707be1d541c08b9d18ce33b4425810b1d2a3a7c6448b47145236345b38ecf03a631840e48cbd1e3630241648c211a653fb657f8afb1f6d3fae5758ae7163e1e327f4c13f19963f7c3cf8ece9fcf276c4ec8a871502323e2a88e069d0f276c4e18a2717aa3a1c4ed89d903d60852743cd2f0ca21ae44b18e871d06024c7678c8f175a3f9647c8f609fc73e947ce8f0f1f913f864f28b7b13b2276c2a882149fbf133c28e83331a413f764ed89d9160234445a786c3144e2a1c5408d2f03d6381a5a5cb011a2233845a7880b11ca251c68f8a27135a33946a6857b03d2382c6dd8b591f9e3b3c7668f49177a2f345e48c7316da33ac6378a7d14f62dbc59188f91fae35d45a34f79960234446708b4f1016251c68f8a27135a2d8c63e8aeb15ce321c7ed8d1919ca35342bd81e91c1636ec5ac8fcf1d9e3b347bc8bc1179203ec0bb8daf19d631bc1318ad116da30a47628da10d362d1c64b8b4a9fb7251c5138a87150227644ed8839022e3b347038a938f0a26cc5494fd993b627645808d11169e1b0c5138d2f03d608527ebcc73168a1b7c60e81cb1fab3bd427f8dce9f9b3f3c6a98aff15f611544fd8b6f0c3a3f327e9cfcf1aa623944a38c8715fe2bec766845513f62dbc30e8da91a7e335a7e7cd5315fe2bec7e74fd19f92251c50d8aa715fe2bec41c8d4d1d9a15ec0f48e0b1b762d646a98fb31f9f14741998fcd9b5234fc66b4fcb95422d3475789ad1b053f265538b01169e34446a68d530af62d64666cccd03d13f1e4ee8f1f1e4a3abc7048c9f0d562e1a7dfcfc11f7e35347048fc599ca3ad27e0caa116c6)))) (q (q (ReplayFast.packedGroup 6 0x34247fb8d531a22403c6c28ced168a17943e08e3f18e53f9e2678b4f1a22354c5ac8dbb1c1607a46c4854d0f22396c6ab8b9f12de020c7f38c671b0e31445cb8c0f1cc21b8c4b18d591f8628545158ec706323472807ce0b1b76313c1cb8d0b172e403a5cecaad17360ee45c48b6316022bb45738b9d1aa63ecc6888b470f22218458f8d891cb607a47f0900b1c16314438d8c731a12309444889f8973b2ab45c48b6316022bb45738b591b76382c0f48d890a9a1e4472d8d571fc2402c6888b4718a21c6c6398b1f173a30940b089f999da34dc773500d9f4a2e245b18aff16022bec52d8a371e863fb469f8d151a222d645a78dbb0d86382c0f4857b1a9a339475a8f5f1e56382464f8fc3144e28746c48c870a9a396c5cf8791169633f27e1c9c113aa274c5438a811f8634ba76ecfb11f4a2bfc57d8edd1a3e34548068a371fda34fc5ac8dbb1c1607a42bd8d4d19ca3cac23f89f919f9403676e8b011a2226b46c18d1517360ee468f8fb116c633848068b6d18e631bc7f88ce51a9a15ec0f48e0b1b762d648088edd1a3e34545808d111f6240346708b6d18de3fc46728d4d0af607a47058dbb16b226b46c18b631fae3c6476e8d15160234447d8900d18e633845b68c6f1fe233946a6857b03d2382c5cd83b91986146c68450119eea049413c81891f5a3ecc0778cc31a112a4e50d80fb1d99330e7058dbb1736313c5438aed150a2b9c2f28ced08d20e5c5598d0b15762b045cb900f86623ab27ebcd1f1a2a2c046888c7319c22db46378ff119ca35342bd81e91c1636ec5ac89ad169e251c5cd83b9189e2f2c5b38a2914422d1c6758b23193a3ecc07780831a122d142f28c131fad32765438a8515d62b9c23f8c9d1d2a38427f8cb011a222d3c4a38d15189e2d8c5768ae71ebe3cac7fc8b9f08fe04947f88bcb16ce281c50d8a291c5a321c5a38c510e362a54496862d1fd63ecc0598b9d1a6e33b27f8cb89172a36240f48e0b1b763fdc4808fb2a01b2c0476e8d1119c22d3c68a8d1f1f622944637900d1fe22e6c5a78c4f17122d8c5758ae7201e33947af8f2b1ff2402c55d847f158204945ca8d8903d2382c6dd8a950c5a2c7c7fb885d1f66185c4b78d0b19853fc65a38ff1147e33945c48b6315fe2bec7af8f2b08fe04945ca8d8903d2382c6dd8ff71f6602e47a28bdf1f693fc64d68d8317360ee46278b63150e2a146a68f750af6049413c818903d238547d68e0b1d3e36ec5ac8fb301de25bc0418d091d5a2d14610883f181e17c46994cc3972e3ab2807c9ad1b062d8c6a68f750af6049413c818903d23eb47058dbb16b224047d9500d960234446708a5118de26b45a78d151a3e313c5b1900d1412285450d8a291442321c5a3862d163e403c8058f5f19d640146618f88a01f26b46c18b4f16c63fe46728ceb1a9a15ec0f48e0b1b762d646618f891e3140365808d11135a360c4c08b4f128e2d8c8068c511e6e3b3c7668bb1175e2f2c71f8a11148e38b46438caf1d6220e40fc8eaea01b2c046888ce1169e251c68a8d1f201a0d5c80789ad1b0626045a7894717360ee45b18a87150a382c6dd8b591f6614747678bb1175e2f2c7f88e1303f22a4c758500f83d215ec6a68ce51ff22f2c7678f690c5a2d1a806cb011a2233845288c6f135a360c5a789471a2a2e6c1dc8c4f16c62a1c5768a8515ce403480789ad1b0626045cd83b9169e251c5b18a87150a2bac573851d1d9e2ebc5e58ff919ca35342bd81e91fe202cc70981f91d622d2c566500f9f6616e423f8f2b1ce63eb4672839707822f2c6a68ced1d9e15ec63081e91bf6382c0f88dbb1a121f74756500d960234446708a5118de2d3c4a38d151a3e2e4c66c8b6316b236ec70581e90af635346728eb51ebe3cac55f81f908fe2b044fc8e5b17962e7c6d48ecf168e318400f8a65168a38b44e389c5190e3c1c1408feb197a185c0808cd4a01716fc7f05005950e2a146728d4d0af607a47058dbb16b23ecc23f8d8f19e23852661cce114a231bc5df8bd9168a1d5c60981cb1ee13cde5808d1119c2294463789ad1b062d3c68a8d1f16c6318428e8f69168e3cdc5438a85198633946a6857b03d2382c6dd8b591f6611fc7088cc51b1d330e5718b6315d62b9c7af8b9f1c5a271c4e282810c5a2c7c42e8cc31c093cde7fc8ce51a9a15ec0f48e0b1b762d6478ccfb3200f16e423f8fac9ff32d8c75a8f2b03f2396a76ecfb1189e3e947ce8b6315da2b9c6a98f430c4233a41dc8cf31dba354c31083b919e63ec47fc8aef200e3fe45778fb116c607e478c8d530c420ee46798ff716b215ec4808f369e3336ec70581e90af6240478c50079e4e3cac5ac8ce51b76382c0f4857b1a993b766ab83570b72062423f8f271e56339476e89ad1eea360c7d68d4d179615ec0f48e0b1b762d645788b29165a3ff46b98947200e31bc63590051d9e31846fd86bd190a33b43aa8d08a00b2bb45738a091436401464380b3192e34dc35e8ced1bf63424630900988222f8471f50079796313c7d28f9d15da2b9c5288b671452401468e80b3192e34dc35e8ced1bf634243e182b31a9540167d28f9d1452347454a8fea9dbb11fc7958ce50c420ee46798f2715de2d646dd8e0b03d215ec6a64fe1973e27147165001948e38fa801c863042936365d78e2c9fff3b3c5108d4d1a0d3fe66a986210772) (q (ReplayFast.packedGroup 6 0x2e1c07d8ad716f631bc6728ceb0eae0a046d781cb19853fae64f8e091d6a3abc6728b871a9a321c2bd859d0a5a1efc0f48b471ec636fc7058feb18de314c6a78617050236da7e5ce7303ae3722661ce0119523e6a7a4cfb31f9e2c046a98d11169e23947f68ce11a3e32045b48dc71e92327c7048eb51d5e33947e885e1190e388e637861d16d93d266298fcf1602354c6888b4f1016251c7f689ad19c232045b18a271e323b3c7668b4517822f245e58c3b14fa27ec6378eaf16f62db472d8ce519d63d246d78c8704c604040bb8ad11b422d1c614875705022dd469a8e229faf30f46a98d15190226045b18a87150a3f5c6a98d1517360ee45808d11169e251c7d88c8113022ae455b89291a9233946a6857b03d2382c6618c47130e327c7048e5d1f963abc6438aed08ae1bbc0ea8b471a9e3fac2e48db70c2d2bb67058d53188e2c046888b4f044a34545cd83b915da2b9c3778fa1168e34246a28fea9987354c5808d11169e251c6408b6319862c046888b4f0d8632044c08a8715023b7c7048e5d1d5e27644ed827d02523552661cc871f96327c6268eaf04fa396a7ebccaf1b4a39cc64f81d71bce32047eb4db7992236da78ccbcd16ce3b3c637801f16d93f2e64089811c123f2c72e4c4d93b2276c7094fe1968e28a47ed4edf99022d8c64f8a27138634bc13e8e5b1fe23aba6a4ceb51a923b7a666caad024a333262ec18908fe3dd46728f2a98032d64625cd4d201f36ec807857a957718841dc8c471c1636ec5ac8fd31aae229c48a865f1576353a666cb59199a3622807ce0b03d13b7e7048c9ea00f32048038b629f8b38246a68fc49a1733c47024d8d928e289c4e08d8d1d9d2e5e6488df49d5b325c35e4dcb9796396a6a2cd4519d93ebe7a18fed1fa636ec7d74abb9f4a3e745748aeb15de2bc47fe8edd1a3a185c2e48c911bf13ec63b18fb09d3b1f7c0e48fc89fcf2bac5738acc9ed32c046888b4f128e33845c98aeb15ce321c5c38839159a31847b48ec90e162d1c5e68bc919e22b5c58f8b451a0e072c64d4d4996f6276c4ec8eb516c6352472d4edd95d62b9c5664fb19f623b747f38e9d14ba382475a8ce51a9a15ec0f48b011f623b748068c811d3a27447048eaf155a275c7058dbb16b2354c6888b9b07722b0455d8981189e372c7058dbb19023a744e88e091d5e2ab45cd83b915822aec4c08c4f15da2b9c4308e5d0eaa0e046848ead172e17d46428d0a9b973ecc480851b066217bc72e8d091d5a2d146e58d8494bb275c7d28f9d201a33a45b18b01193e289c4e08fc30d86194435c8963169e2e747418d1119ca3ad47958a5d1cb621846ab8fdf1d9e3b345d78e61017224b46b380fb190d297674189d7173e2f2c7308ecf16ce299452e4fdb9ed23b3a685c51719d93a767d88b631ebe339474e8fb11dba32044c08da5193e382c6dd8d0b1f623f9c76e900d19023e947ce8ce916c63d7c6728b9d128e26046d28c9f1c16289c6578b011aa634546888b9b077209f47588fd71f663f3c7678bcd168a3f6c7578abb15823b7c8078d849dbf146c6844d0b9e3e2ab45ac89df13c2384a74ec1e90af6353273cc9e113be352635582149e3f32045b18caf1d5e27644ed8e129fa7347c68a8b589fb7289c7ed8fd29faf218475789d913b6384a640c9ad1b053f9e7f38ce51fae3202709c551042932060f4857b1a993f5e7d28f9d1f623b748068ce91fce33945ce88e5189e2d8c7058dbb1fae382c76e8fe719ca2a1c5408f751902327c70989d313aa15447034e139dba327c7d8900d1aa626b46c18d15160234447058b63195e40447098fb29faf18847fb8fd707722e5451889d7145e347c78f8cf313023c9c55f8abb158215343c88eb11aae25bc0418b6f1d5a3c8c6308b97181e1b8c6ac8ad31d8d3f5e7058dbb1f623b748068fe716c618847fb8b59172a2ab45778af1165a34546678ffd135a360c4c08fd7135a360c57283b91c163e947ce8fb11dba40346748ce5173a1b0c6278b6315da2b9c4e88eaf1c12327c7e18a15144628ac50e8ceb1a3a321c6058d49135a360c1dc8e0b189e2d8c57f8aed15ce2a045a58ba517462e7c6848fad19da212c234810b072e403c69a8e791d3a342c3358ec51dbe2fb45438aed15ce30846098c4b1d8a11a41cb826318013b7e1318c5d1dbd35266ab88c50f4e35247d686bd1fc2321438d8c4c9faf32bc6d28eaf193e27642a88214a0232d8c5438a810f2223147578fad13b2276c7d44ff193762a1c54089d903d6381a709c9ad1b0626045cd83b916c62a1c54289010a3617bc7588d09168a15346c28d371c2527e62e48df699033ec476e900d1aa626b46c189811a2a2e6c1dc8b011a2236ec6278aed15ce38246d289d11d5e2afc55d8ac10a9a1e4472e8fb301de25bc0418d091d5a2d145cb8c0f18422b4c64086e30bea35646428e571d8e2cdc6764c6789a60e144198f1a989b33b46844edf989a3b7a5cecfa51f3a2c045a78f0f1a2235346a9857b03d2382c6dd8b5916522cb46b94fe79f4a3e747d88edd201a33a46278b8916c62c0478a8eb51ebe3cac7048aad157e2aec5608c9f13823f9c7d88f2b155a2e6c1dc8edd1d6a382464f8ac115762d8c7af8f15201a313c5c48b0115da2b9c3618fc3141228ac50e8c87173a2d2c4968bb917462e7c72d854d172a36240f48e0b1b76) (ReplayFast.packedGroup 6 0x34746358ceb12e6361c0e58d85026230840858e9f1b9d333e5768fb11f4a3e745b18d0d193e333c5568aa11ebe33947d78ce9201e2e744728f49199e2bb46868c9f04c22d8c5508f5f19ca3e947ce8faf19d22e7447282250d86403c55689c31a1a3ec4640898116b63ac44308d571e662d646dd8e0b03d215ec6a64f499e92355c453901116b236ec70581e90af635325adca2717962d6c4e5c9cb13923712667caed1a1a327c1308cce9faf2a9c7eb4ccf999e382c0f4857b1a9a2bb46868c9f1f7e2d8c6728eb51ebe2dec30d89d913b63ea472d4e139a6e3e8a667caed1a1a327c7df8de91f6232047d28f9d16c636ec7e98ff71e8633946748b9d11ca40445ac8aa7199e32bc75789d91c2540465188a2f1b8537a66868de91a1a32045b18fd31aae1c4c8088cae9bd336ec70581e90af62d8c6a68ce51d6a3d7c5bd861b13b2276c6f44fbf95da343464f89c31f622a0c7df8ff119023e947ce8b631fa63d0c6748ff719ca2e744a388e51e662d645538b29165a32bc7e68eaf170e3a1a7f8cdbb1c1607a42bd8ff11b76382c0f4857b1a9a33947ec8b7a9fe33d0c7f88d4d19c93efe5768d0d193e270c5768fbf19ca403c6ab8fdd15da343464f8621077233cc6408b631e3e3f1c5ac8aa7195e3eb47d58eae9fbb36ec70581e90af635327dfcaed1a1a327c5b18f151ebe2dec5538b591b76382c0f4857b1f7e3f7464f4fbf9aae24a47df4ff19f4a3e7467489c316f63fc47ef8e87159635fc5c34ff1944e270c3618ff11a5d3fde5b18f151ebe2a9c5ac4a8397122d8c5ca8d89150607a47058dbb16b22a9c7fb4f1f92523c7a807cfd3201e3532686cc81130238246d28eb5154e2a846728eaf1faf27746004aed95da3f5c6868a812026327c4ea89d31c25404e62389d513a2274c6a98d1517360ee45808d11169e3fb44d68c8113022ba45758e091f8a3ad4757857b172a2afc5608abd03d21e442a68ad31c163ecc72e8b9f200633ac6059013173e382c6238b4f138e3b7a809cb470c0621dc6a78df502de1bb45c58d59192e3b1c76e8c51166e38b46398e1d142238fc2f88bd916893b7e22e8d4e938f2c7c5748aeb15ce31146fa8c510dda38b464b89c710b92bb65408fd71a1a2bb41308c9e95db27445808d531a222d3c64089811c123f147578b950f2215347d98e5d1a8b2e7c5a54a819a1a27544e98fd71602354c6888b4f0d862a044e08d451602354c6888b4f11ca1b0c68a8b9b07723fb44d68ce11f6232044c08b6315da2afc76f8b4b125a2e8c5cf8b6914de31846378b6d070a25cc5a38b45202615345708c0f1cba396c7638fc31d6a00345118cc519d6072c58f8fa0a0272e245b18b93172a36247ba8fc503d233947e18e0b1d6a28545118d091cb6341c6c281cb163e0a044258cc51bfd3b7e5768b631f661e444308f7519ca3ad413e8e5a9a8b321c50e8d2f13620852540cd0d13aa27444e98fd71aa62c046888b4f044a3fb47d88c8113022a1c5408c9f1c123f1475a8eaf0af62e5455f81e90f2215347058fb31cba2e7c6db8d8b1aa93e861408dfe95db27944e88d531a2a2c046888b4f11ca1b0c7f689ad19c23ec46408b6318fa2a1c5428eaf1a3238547048ce5191a3f0c7ba8a15144633ac6058aed19022d8c462827d1f592bb67d9892d16d229bc6308f8318dd36de5808d11169e2e7c5698ce51a2a2e6c1dc89ad19c22ec45de8bcf17a62f146758b451b5e36dc5a38aed11ca28444f88a6f1e8a369a576ce2d18a20b9c05c8d0918e63084591858d1dca35647634db795a60c640e58feb9d8e320c7cd4d0d9fae32044c08b631a1a2a847af8da519ca327c7ba854d04fa3ac2686cc8113022d8c6868fd7190226047f58e091d6a3abc6728f750c36397462689db13b232044c08a87150204a46aa4feb993e3f5c6408b631fd633947ba861b1b6e313464f4db79d5e09f472d4feb989a2dea686ccaf1b4a327c6408c4d1d5d36466a68f750af607a456b8e0b1dba353c58f870b0b9233c47028d9102c22dfa7e5c9f7177237125adcd2f13763ea26f4ce5b1f532a1c5408fa89e33072c7cd4f4996c62a843c88f5f1eea33927ebcd531a2a2e6c1dc8b011a222d3c47289471fda33847d88ae915d630f47eb8aa115822af47a48fb31f9e3c645498b691b7e363462384e3193e3f142bd81e91c16353c6fa816f0dda39ec64b8c851c9637a41f78c871dba286c5ad8ecd168a29f46c28fcb18dd3c667a48fb31fae2a8464089811b4a327c3ea8d531fda2d8c7af8ce51a9a15ec0f48e0b190226045808d11169e251c7e78a271d9e2f2c75889ad179233ac5e08daf177a338478c8b451d9a239468a8b9b07723ec45b48dc7185229f46378b6d0f2a34241318ad11a1a36127e5cb251da52a4e05c892d16da321c5498c6e9a1b34347624f499fae2a847d88c81130221847a48fcb1cba29744c38c9e9e933f5c4308aa1190226045b18da51d6209f464f4fcb9aa627544e98b011a222d3c1128c8113022a1c5408b9f1796362c13e8d549faf32047eb89d313a227547578e091c26327a7ebcc3d1aa634545438a851fae3f2c7eb8fb31f9e2c046a98d11169e23944a38d1517360ee47f68ce11f62320455c8ab71e92311c7f58c471f9e2c046a98d11169e251c7f689ad19c2289c453865f1e323b3c7668c87168e2d145de8bc11792))) (q (q (ReplayFast.packedGroup 6 0x7a47058b8b024a11fc7ba8bff1f652e2e52e8a95190e2c046a98d11169e202c47289471a2a2e6c1dc8fed19c23ec46408ae9150e2a145758ae71c2238547578e9517162d3462e8fb31a622d1c50f8aed1a9e026c32d8df710ba1fec5918b3097ff3f3c7d1ca1b17963b3a698ca9515d62b9c3168d3095db0a9c35a8dc71b42134c6d34e23813637d27f0cd991602354c6888b4f11ca251c7f68ce114ba3ec4640898116c63f84550812508fe3d7c7588fb319ca3dd45e58fcf1b8e2da4768861d14fa369a7f0cd991602354c6888b4f11ca3fb44d68ce11a2a29747d88c8113022d8c5438a851fc202d456f81891ebe32bc7588e111c2a3ecc6728eaf1a6a388c6a689d913b615ec0f48e0b15da31847f68b011aa634446708c510c3a3e8c5b68c7317fe31bc68784d3163a2d1a576ca6f18de2db46149003070a25cc6758b47168a302c5764fe19b322c046a98d11169e251c7f68ce11a2a347c52e8c8113022d8c5438a851fc236645808d531a222d3c4728d1517360ee47f68a5d1f622ae455a8ab708163ecc5c98d4d1eea15ec7f78fcf03d228a45b48e0b168e18742428c8918e6342470980b2972729742058fb3156a2ae46cc8b011aa634445a788e51a2a2e6c1dc8fed19c23ec45c48b631726339475a8b7b1cb627644ed8e2318c23f3c6c481e91c163e8c6e18a6f054e31bc6a78b6d1852400c1c289731a0e2d1c5a28adb1826072c391856b1a1a3b0a7f0cf5f1d6238547398ce503ae3dd46f78bcb18aa327459890051fc12bb60e58ec29a1b32a47004fa398c2354c68a8b9b07723fb45808d1119c218742428b6d18e634246378c251f46134c0858b47163a343a6cccb011aa634445a788e5128e34545cd83b91fda338452e8fb119022d8c5438a85186216e41718279023a07e47fc8fb3195e38446728eaf1b3235347ba857b1f9e07a45c38e0b190e2a5456a8e23188e14b46d6809b1a9d388e6e38b690bc2388a52eca5d1a1a275c5768ccf155a2d646dd8e0b03d215ec7e28987193d29766868ccf13ae2bb45568b591b76382c0f4857b1a9a339475a89e51f8a327c4ea89d316c62974541854d1f52396a667cccf190e320468689d11d5e382464f8a1d16c631f468c8ce51f4a3e747d78ce9173a1b0c4c38fc29a1b2bb431083b91f623e947ce8b8916c62ba45758d0d193e36145698de9155a2a845608abd0f223d7c6728faf19d2403c5ce8d5711ca39e462389150cbe2aec5188a2f18e23cb46df8d1d1c16318458f8d4f1bea17246854abb9f5e2aec0f4857b1a9939e67d28f9d1f5e33a45ce88e520222d6473c4de996c637a45768c81195e3abc6868c4d193d342e68588a49bd3333c6c28c3d15da343464f862107722ae4389861b1bd2311c4e58ce51f5e403c6ab89150cbe3f1c7d28f9d18e2364468e4fc7957607a42bd8d4c9bd3361430d8aa715da343464f8fb11bd23f1c6728fe311ca40445ac8e78939734345b18eb516f6396c4ec89db1f5139e66dd8e0b03d215ec6a64fc79a1a2d8c75a8b7b1cb627644ed8fa89b0b2bb46868c9f190226045b18d851f8e2ab45508f5f19ca39e4576900f10c21f546ab4e799d6235342bd81e91c1636ec73c8b589f8f36145768a831a1a327c6678c870c420ee46798c8113023e947ce8b63150e2a147e38aed1a1a327c6408b63154e272c55c8d85188e2bb45418ccf1a1a327c31083b91f623e947ce89291d5a3ebc7f1900f11ca355c48a865f1a9a15ec0f48e0b15763b746a78a31145e31c43858dbf1a3a33c45ad4ead99ca2dec7fb8ead188e3f9c3858cf1190e28747d28aff16022bec6888f69169e28dc4a38d3f19fa2e1c48a865f18c235b48068b469d5b1f546ab49cb939633947eb8eaf1f82396c2bd81e91c1636ec73c8b589f8f3d7c6578f2719ca3abc7d78ce9173a251c5a68eb11f8e333c6438ce51f4a3e747d78ce9173a251c5c38c61188e2bb42c98ead16b236ec70581e90af635327e3cdc9157614c466d8e4e9d5b2bbc5788dfb1d5a3b724e5cb631d6a2dec72d89d913b63ea25adcc6120193dae58f8f6aa01b172456b8b1f1c0936165768a831a1a327c7d88c8113023e947ce8b631b0a2a847af900d19ca33a48078b9d0d8608945ad8b6315423d7c6728b9d11ca2ab47d888611aae3ccc5ac8dbb1c1607a42bd8d4c96b73ac45e58b5b1372272c7d44d8595da343464f8c8116c636145768a830c420ee46798aa71f8e2a9c5768fb11252288c7f1900f11ca355c7998b5918953f1e7e38b591b76382c0f4857b1f823f5c6728d489b0b32bc6268eae9447343464f8ce5189a2dea667caed16c6333c4eb89d313aa288c5568b591b76382c0f4857b1f8a353464f8ce51d6a36142a68fa91cb536165118ccf13ae2bb45568b591b76382c0f4857b13ca3f1464f8a8304c2297274fcba30e3638b2511cccf13ca27544e889d315da32045b18c7d1d5e34647048ce5193e403c5118ccf13a232047578e09193e27941308a5c94472a0c51188a71aae23147d48fac944727445b18c7d1a3233947d28f9d1f5e33a45ce86c319023abc70489e513aa274c7e18a2314563a7c6728fa51f3a3ebc6748b9d11ca403c4eb8fb1118a30346ab8b4b125a2e8c5b48a6f1b0a382c0f4857b1a993a7e7d48fac9b0b31847d28f9d19ca3ebc6748621077236ec6848b5916522cb47fe8c6f135a) (ReplayFast.packedGroup 6 0x2a0c7d78ce9201e2e746ab89471fc640146cc8e1513ca29747fc8ce516622a0c7d28f9d1f5e33a4803900f1aae3f8c5ce88e51f6224b41f78b68a00b321c50d8ecf17822f246758c8116c635346d7857b04c607a47058dbb1a622d6413a8aad199236547d64fe393ae35342bd81e91c1636ec5ac8b291fc538566cc89e514ba2a1c5808a851aa634546888b4f1c2a40145cf8b4b1a6209d46458ab3157a30a465050059c2a354c68a8b9b07722c046888b4f11ca251c7f68ce11b32279452e8fb11ff233946a6857b03d2382c5988f751f9e2a4c5b48dbf188e138c6a7900513f2351c6985005928e2d2c5dc8baf1d9e3b445048a7d1f12369a598cc8116c6049413c8fac9c2b354c5808d111b3227944e889d714ba2d8c63e8fb308fe346423f8ce51f5e2a1c5808a851ffa385464e9005166136666cc8fd315062d8c7f08c81195e29740928eaf130209e46cf8eb0994b2f646f04d9f93b62764094821493f7134c1c28fc893cf02140b083191f793f4e6cc8b631fc23d7c6728faf201e3f4c6ab8fa51f3a33a45ce8947195e29747d88c811302279c4fd8aad03f23ac45e58f291d9e28a468e8d9f1a9927ee7d28f9d1f5e33a45ce88e5128e18841dc8cf319023c9c75789fb1f4a3e746748b29165a3ff47e68ca493f72d646dd8e0b03d215ec6a64f299f4a3e74199875d0a3a3ca2652cd1d170e329464389fb0b3a371a4f3cb631fc2320452e8caf13ce3abc55e8aad1b323d7c6728faf201e3f4c6ab8fa51f3a33a45ce88e51f6235342bd81e91c1636ec5ac8f3307de34c413a8c8b185232824f3cc3d1fc23f4c52e8a87150a2b9c4f38e7316be286c55b4b5f94ba04745718d9916c63f847af8ce5201e3f4c6ab8ab713ce33947d28f9d1f5e33a45ce8947150e2a1441c8b871d920ccc226851d177a2f2478d89ad19d6072c761869b1a6a393c7b98fe29ce737bc08181d71d2a2a543168b1f16be39ca55bca5d152a321c55b811d13ba36645b18fe11ebe33947d7900f1fa6355c7d28f9d19d22e74472862107723ec46a6857b192607a47058dbb1a9e2d64153852d16522cb47e68dc69fc72cb47e64ab78c5a29727e9cfe114ba11fc5b19007190232bc7e98eae98033ff46004fd393b6276409482149fc3366431083b914ba3ec46408fa51f3a2d8c5538aa108160b8c05a8a831fc2321c50d8fd31aae2adc6728fe31fae251c4728eaf1f82396c2bd8bcb03d23b3c705875d1b762d646388f331a3a311c6988617192227e422e8d4e956f3e947ce8d9914ba0b8c05a8a831fc2321c7e98f4319d2102c6ab8ad514362f5455b8ab9154e30ac7d88b631e2a3ad45bd8ff71cb62f2c5a68947026e0bd43cf8e83169e3f7c75085fd13ee29747d88d310c5a185c64889f91dfa35b24fbcd1d13ee311c3018fe71e7609d404d8c29191127de2fe8ea7190e2da46e389f70bc237146b38bb514d236846fb89b9073e37b2644cc8b1b5937de1688a129dfb0a9c22e8dc69fa72d8c5808d111fa62d3c6dd89471c1607a42bd8d4d1f8233945a68eb51cb53f866cc8a5d156e2ae45538fa51f3a3f8477e859d0a5a311c6fb8ce51e76322468e8c71180137de77e8c471fc214b46cc8a5d156e2ae45748aeb15ce3fdc6b68c2915aa026c6fb8dac9e7718841dc8b891ada353c79d4df78d2626646488c971bee1e343fd8b2316fd32266448d4713f13bf67f08d99154e3ec477e8ce51fc623948088b591b76382c0f4857b1a993bf66cc8ff71b76382c0f4857b14ba0b8c77e4fe19b322974171840b1aae3f4c6dd8e0b03d215ec77ecd4d19ca27945b18eb516f6382472d89d913b63bf26ccca5d190226045b18b011aa63fb46888b4f128e36647f08fcb1b322c046a98d11169e251c68f8a5d19022d8c550840b016a3ecc5c58c871dba3dd47e78a1b1fa23b3c7578dca9dbb29745c58ad5190e102c7d980b5156e2ae47f08c471b32354c68a8b9b07722c046888b4f128e2e245b18ce51d6a2dec72d8b4d1b1207a47058edd04ea322c79b8e0b14ba11746a7809b18893cde5a386031a9e026c6148dac9f973d7c6578eb119ca3f2c1f78b011aa634445a789471fda345468f8a5d150e2a147d9847f18ba38545e581c3193a31cc5988f37200a2bb47674fcb990e3f2c640847f18ba2d347574fcb9f663f2c0928bff1ee93f2e52e8a95188e2c046888b4f11ca089468a8fb119022a1c5428aeb15ce38447578e95159a21746988c51142e2c8c5a38c7310ee3d146df8bb11f9527e65748aeb013627e2576ca29168d2e2e52e840b1f660fbc7f04c9395c62ba4575809b0b9236b46498df69fc336646a98b011a222d3c4a38a5d190226045b18fe1190e2e2c7f08c871b32354c52e840b016a2bb46728f7514363fba576ca5d08163ecc05a8fe1190e36646a98d1517360ee45808d11169e202c47289471fda33847d88b8916c63ad45bd8e5b169a36240f48e0b15da29742058fb3156e2ae460b8ad51aa634545cd83b9160234447f68fb115d22bac644862d163e09d430b870b192233c462982a71c46353a678ccf1169e23946e18dc714ca31846398d0f1c0a2ff43328e7e95db2d1c5768a5d08163ecc55c8b011aa634445a788e51fda33847d88ae915d62b9c04d865b159a185c6488df51bee314c3fd8dc709a631ba576ca1f15da353a5c5cf5f195e3ac46728d4d0af6)) (q (ReplayFast.packedGroup 6 0x35bc6898cdc9cd339a46bc8ee095271ac460d4fb996463942783c38f1f723c1a5acca9f1bb13b5631083b919e63b545ac8aaf15622d0c7a88a9319f215ea7a8cf51135232ca76acf0d19ca353467c857a952731f454989d713a235345ac8ce5155a3462629cb2100d61a8a549ca9316b227746a68ce51e252a4e5538ce71ebd3dee64e8f7b15562aa45494c9d954a2a8c549cf511349337657b8cdc9e273c4c63e4b9782122e3a770cc771a7202a47704b6d98d6007c6c34e078902381a5d4c9d513a6323a7edc63b1fb53bce5d48ef29e7b3cf457d4ae998fa3cf47594da7910e167c5ba4ac196322c4c7284db792ca381a7d9c5e51dc931760bc8d4097372f047834fdb865a34e2802ca49149e38e257dceb316e53ee63508eca9ea33d446594a7f9ea229fa797ccb11e5d2bfe6198fb09f4b3e9457f8afb1f713fb64db8590957b1df47e7ca451ddd3d0e1738e2c9e531ee47614ea1948a3d1a580cd9b14e632e2741cbd71c6936a626983b31ae933361f084b71ae53ba62208ee89e572eb45d58e349ef32f847314a859952326a543cdb501253c6656b8cd9177a2f345e08bc91b0e32f478c8d069fc7271450d8ecf1d9a2ec45d780fb1b6a38bc6b39007948e390a65dc5bf138a2ec45d78cbb1c612b9e5e58ec895d7240c4488d7295bf240c801c8911f91348626781c90fbe34827c4ca471f113fe62678a291d9e2d9c0e48d209e73291c79c4dab99c20ccc28e8daa96c728845e48b669aaf33840b080851679403e67085f10b1a2cf2600c74518dd38563a28dc69dbf3b7c7054b3198a22dba541cb1d1903307477a4b9d8c3a291c4b98b9c9f5f3ebc6704b9d97b238fa6a9cbd91aa53ebe15a824b16792e265c48ce09d3f271474f4b899122240c59e4d538cce38fa52eca5d19c1366651e810f19a529761f084b716793ec67d28f9d1f6229746cc89d313aa27946a98b8919ca3ebc6748b9d044a32045418b31173e38546c582149c2b36645c48ce51f4a3e747d78ce9173a38544eb8d53180234748078a5d19022a0c0c48d5716c62ec47fc89e516622f144d68fb113a627545cf900319d6302c5a58adf11ca18841dc8aeb15ce35346d7857b04c607a47058dbb16b22bbc5948b2d18d631bc8038acd04ea33246148ec4a00f311c32d8dc70e8a353a5b1cd4d0af607a47058dbb16b22ca459689fa99033e947ce8d99171233947d78ce9173a08944ea89d31f6232045cf8bcb1b160852640cd9913ae354c5c48ce5201e279452e8c8116c6401c6ab8d4d0af607a47058dbb16b22ab47d68a5d023a36644eb8d53135a2e246728fa51f3a3ebc6748b9d128e38546008d1d17322f246758fe315aa2f044f28a87150a2bac5738daf04c62dd434d8c971c9e2bbc7958f789ff302e451f8e3e9e57311c5664fe39b32354c5c48ce51f4a3e747d78ce91fc62e7447289471c2a3ec45a5892d17722ebc6df8b991da23b3c68e8a7d141233847c48daa9713354c70a8d9913ca27544e989d714ba3ec47d28f9d17123cac7fc847f199a2e7c5e58da91d06321c5808fa30f3e3a846c5821496032c043ae8f29168e3d0a741cb9f16963a0c5a7875d1a3936a65808d571b522d1a6a9cd9913aa274c7d88b011aa634445a782251f9e2e7c55e8fed1aa638545808b471a2233845a78947200a321c50f8fcf1fb62e6c7ba8fb11b3227445b18c7d14ba049468c89e51a9a15ec0f48e0b18ba3ecc5e28daf04aa132c6db4abd9b1608525cdcd9913ca3fb46a98a5d1c2a2c045a38d1119c22d3c4a39005190e287c7e78fdb18ba3ecc6728f2b099629746a98d1517360ee48028fed1c2a2c045a38d1119c22d3c4a38c87143e3f3c7ed8b89024a36240f48a951c162af45608d9913ca31747d98da711ca3ec45748aeb15ce371c5b48c5101722db46398c6f16461d140fa8d4f0c2e196c5cb4da789a60e146d34fdb97963f6a7e7ce151602354c5a39005190e287c6888b4f128e3fb46708d9913ca29747fc9007166233947d98f751f9e2e645498ecd17622ebc07d8e2d18de28447a28b6ca00b2c046a98d11169e3fb468a8d9913ca29748028b9f20162d2c6398c9d1f6540168028ce51602354c6888b4f128e38545a38d9913ca29748038b311f663dd45a58baf173140165808d531a222d3c6cc89e514ba3cac7fc847f173e2d2c7d94e159b3227544e889d313ae29747d88fa51f3a2d8c63e8b891c2a26b48028b9f18a63ebc6748b9d044a400c76a8d9d18a63e947ce8faf19d22e741128d99200a2e7c4ea89d31f622f2c6c582149b3b2a0c6668d1919d62fb46058d9d13ce2f4c7cf4d9d95ca321c5718aeb15ce36746dd8b5915de2a543168b1f1a62329c3858c8d09a23b1a6cece0b1b393b567d88d99200a2e7c4e989d518a63e947ce8faf19d22e741128e15201e29745a58d5703122a0c5e58d8b0429314e6cc90051c2a297457189e513ae3ec47d28f9d17122c046728f2b157a11fc6668c531b32275c70a89e519ca3cac8028b8914ba33345e58b9f13aa274c7d882251b160852629cb4f1a223d0c6ab8ce91fbe3a0c54a862d1a6209d46458c291b593a0e5e58b9f13a224b44e28e311b6a39847418c53121e1312629c09307421bec7d18ed116d236fc6e28a7d0a5a314c4c88ed498a7314c518823aa00b36644eb8e15135a279452e8fa51f3a3fe48038b3119ca) (ReplayFast.packedGroup 6 0x347455a8ce90b122cb45948ab1155e2cbc7e78d13165e345476a8fd11ffa336c68e8ab5189e33a46de8363101616245968b2915ea2bbc5588aaf13f62c046898d151daa3f447fe8cdb1a3a2ca45968ce913f62cbc6a6857b19f233cc55a8c4f112a34042658dcb155e2ac44b28e909b9736f440580d11a2a162457a8af115de02cc12f8dcb159a2c8466b8199021e32e42c88c59188208c46fc8b5096033ef44b28e910166372c5668b210b3a2e7466b8c6b109e2c046374fcf9d521ac47de8fcf04ea259473e4fcf9b7a34542c48af515de372c5668b2119ae06647a54af38cce2bca597cd131a2a3b547e88ffd19b634746a6857b19f233cc55a8c4f19d236f44728589165a2ca461f806b19ae28f47a5810f1f7a3bbc358889517be3aa46808c6b13f6132c63780e11866371a66dcd13156a345476a8fd119d216245968b2915622abc4b28e91016618b458f8dcb19b63aa459786b11f9e3ef2597ced51a2a18b45578ab112ca3a440598b1f1b9636c41848d691476306a66dcd13155e345455889651d2202cc3168b1f1b962a5457a8aef0a9226947a88e4d0a96383c5718d4d0af633e455a8c4f1daa3f446748b2d1652336c6898d83163e34546a6857b19f2313c76a8fd119d235945978aad154e317c5fe8c9b16aa31844f38f751eb637d468b806b08322c0a66dcfbd19b63f3c68b8c331be93f3e61f8d151daa3f447fe858900d63f3c66b4df59b0636f44728b2d16522ab4553848520123a7c6358caf18de3d8c7574bfd9a2a0ffc7554ab5956a2ff457a8aef15622abc54a862d163e152413a89651cf92ad65fe862d1a262ff468a8ed51fa233a46b28dbd165a2ca46b48eab156a315c1ff8df51f792ad676a8d151aca3aac5fe8419156a345476a8d651d5635a45fe8ae31fde25946898d831daa34542c48ea91fa233a46de88e515622abc5568aa71c9a269434d854b090e3d447008b4918c233946a6857b19f2345c46d83ef0a3612146fe8b6913ce3d6c7ba4df597b633c255acd151daa35a45fe8ae31aca3aac7f78ab1155e2ad46898a451a2a3b547e88ce91b7a2cb45948af115de33e468b88db1e8e315c3be8df51f792ad62bd8d4d19ca2d244d48cb3168537d63e18dfb0ace08646628cf51c022c345fc4e2398223b0a66dcdbd165a2ca44598b9d1f912ff668a8ed51ad2344c68a8ed51fa23ff468e8fef0b122ff462382fb0cb63aa46898b29165a33a44fd8dbd1016336c70589e9021e356c65c8c8719e22f8c5ef8d2718d6014c6374bfd95622abc5fe8d131a2a3b547e88ffd1a3a28f47f78dbd15622abc68b8e231a26345476a8fd11ffa043c68e4e239c463d1a5feccf90af635346728b49135232cc5a14e239c46259474880b29c472bd45778c3f132e2b3274ecb2d16523a72676c5a9076631d2579cc6b0b5231ba7f7c9651fdd34ce6998b091b9d3fbe6c18d13135a345476a8d651fde3aac7e88ce91ffa2cb45948af315de2ac45578aad154e39344d28be51d221a6c27f8f51109602cc5a48ced187e3f3c7de8c211bb22fdc5f38fad118e33ac56d88b91d822c446ef4fcf9a262a546de8af515de2f6c7a5877d1a3a3f3c3168b1f0a9133c60cc8fce9fdf34546b48ed497ff33e422e8b5095db2b945588aaf1c9a32dc34d8ec706fe3b02622c4d71e6f30546e74dcb95ea2bbc54a878c9fa328dc6b44dfd9a2626b451b8ffd1b7a2cb45948c5f17b63d2c68e84191c022d546fe8a171dde0b546758c0b1efd2d2663e8aad154e3fd26decdbd1a262cbc5968b291ae62d246744f4b947a2f6c7a54edd963a38125c5cc1f0d62346c68fc6991b9d3e0e5698f8294ff2dac53f4f2f98fa368466c8eb29e5b2d8468885889f3b31e465a89a51ea234ec5744fa5946e3e945a08ed49a270eb46898afd1b7a3e7476a8eab1ac9344e6de8f9d1daa344c6b24cf7955a360c5538f529b7726046c1c9ad1b0536f66de8dbb1c1633dc7968f2e9353269c4b289a91d7d3f2e5b58a7f0d563d3a5bfcc79196a3f026f6cc5319ad3d9651b8f649bef27544ed8f1d9e3a3c4a6d0ccab19f236225a0cb411d52317657b8d3e9eb70ab41228f5aa013291c8044b6d899e2db46c38b2518b92f865f09006980314b44728c611802279a543cb9f138a0fbc480892d150e29ba600cb9d1b8e30046354e698ca639a2661cc05198532262f08d669eef2f047bb4f3b8eae35ca7f3cbcd16ce3b3c00f8d669a6334c447f4f0797823c1a6b6ccab16f132c66588e589dfb058468e49f78f4e326a7fbcc3b1d91351e03b892d1c6532c66588eb29dab3b546dd8e0b18f232d45a18d471ea12e6e50d8b9a994f3ef45e68ecf16ce329a5bdc9771172395278accbd19b13f067a88b429f4f29043778fa69faf3d444d24c9396322c540404ab7948216746ba4b5f9932004c3b68dac9ce70ccc28e8d669e6710f44578dc29b3f2b447624e21826e0bd477c8a129f731a6c7dc8e209fc3287441c8fd388863b226a3cd3b15d1388634d8c99158238824fccd3b15d12ace07f846f1a5d3d065298f40994f007c7e44d3199c60d826adca1f1ae6202c4fd84cb1ab52f0e50e8d731016197c4fd8d5b9aee32e451f8a3d0766356a770cbc31dc13e7e2a58c9a9b3b296452a8ade9dc323046dc4cdd848a0ab47b34d6f88860f547b34e0d963e10645aa4b4994a6295c5a48e0d146e))))) (q (q (q (ReplayFast.packedGroup 6 0x33a46a084771c4e23d44308e5a9c4f04fc5948b4f1a222f245108fd119d2332c3cf8ff91d9e3b2468e8c6116da30ec499852f1c4d3d067548f411fd127a61258c1d182a0bac69949fb96522d3c57b8d109ffb2bfc09f8b4f12ca2f247e88ce919961e7c7af8aa515463a4442f8c3316c63fe46a08d8f1a39287657f8b4f1e1e2ca47a983b919e637dc5b54fc195562aa47e04bfd85d63112594cb4f1fa233a45938b2b1ae52cb678989a89fa33b5451b8d159f6a3e566038f951a2133de5928d4119d128d65178a3509613d965978a5594aa29647e44d659aca2bf46898f65146e2d147918f5299671c6c5d18d289a273b5457e8af719ae344c6388c069d570c9c0618e0297ef2fe46e7845f17ee2d627fdc9d713ba3fea624cad315fa106472b8b1d02c237fa621ca7f1ea207f45b849ed941e281c4f64b839856316c5c14f6b95ae0c9c7b54d559ae225946aa4abd97b6066455e4aef93822bba783ca1b1e0d351e4e28b9f1a8d3ca66088adb1e5136de6b88db69ef727847bd4eed949e3bb277dc9cd1df53bce54e8ef2962f2c5c5488c42946728cc5268c48968f35945a38eaa9a2335946888eaa9d632d1c2c44c079a22162278ccd4d1e312d8636f8b6099872b446614f25855a3c92622cc1f1889383656b8e0c9567270c5594fdb980e3f6a6d4ca1f1b512bbe5d18aee9e872e8c7a14cbb948e32ea6c6c3d51b193dfe5688f7e9e8b28fc7a24ca395b6328a7bbca1b1eed2f862088be09aaf355c33f4a838dbe2a0a785ceb11e153c8661e8f209e2f2b6478b4eb19d6226a27a7cb6b1e9d32765b58c9c955f1d5c499852f1c06331c5fc4aa19c122a846d24ff59fea31f269cca9b153a34e262ecb4918ba344a7daced515f22bf47da4ceb9692162469f8c7315fa34426ddc4cf1e1e34b27c7cb5d15f635346834b5d93a235346838b5c9acb359476acaff1da93e165e6817918c93ac672d89d313b23ac4550caa11d5d3e6e5688c051f3531ee5e68eca9efb05c46bb4f2d97b6335a7fdceaf195d26f64de89b91c692cf667087570dbe2cf25b0cc1d163a3dc2597cb2f146e2d8469f8afd1ff63cb2741cb2f16c23cb47c88e83169d3d4e5978f2c9f732cbc7dc4d839b063d4a6aecb2f16c235742c48a17162634445a78f7d18f606647c28bdf1dde043c58f8b4699ff2cbc3108cff1f1e3aa2689cb2f18f5347668e8d129e1f3c3c6894e5d9b7639726aacdbb1aa938465978e109d5f360c75749ad935a33aa70ecb2f1c39387e5978e1e9ceb2cbc73a4e57965e395a6d2cdbb1b49393e5978e4e96932cbc5b04eb19b763ac2674cce91a253d0612282ad1e253bf66898b4f1dfa35ca4f3cd1319d2279c68e900f1689355e6ab8161010a3d02558ca5314ae3c6a7d8c8f5104e3c4a71cc9c9139a38e2750c9971d412cbe5978c331f612cbe597857b1a9a33945588b4913522abc6598b42965f2cbc68a8cf69a37309c68d4d1f9a6a347a68acd131a2a3b547e88ce90b122cb45948bfd1d5228747fe89fb156a27a27fecd131a2a3b547e88ffd1a3a344c50e8ed51a2a16245fe8ea91bf233947e88ce91b7a251c5968b291b963dd47e684ad1d9e2ef45664dcb9b96302c5664a1d9a263b5468a858917fa3aa46fc8ce519f2372c5f68fd119d23ff450a8a2b143a289c68e8c871eea336c58f8ae518163d6c4c9885f194e0c9c0ac8b511c2e2ab45138f75143a321c6de8b2d1652279c2f7890b18012ab676381751bfd329e6e58c0b1eb6217c68a8ed519b635945aa84191d552ff66898df919ca372c68a8ed51fa23ff45fe8ca7142a28ac5138d1d1eea336c58f87a71816326c7ad885e994f2abc5588ca712ca3a42653cd131b06097c4c98d151daa3f447fe8ca71a3a2ff46198df919ca372c6748dbd0d862ab45538ab5065635a474e8f7515b2302c6c088c515e62bd44e1827d1a5e25947d689bb13623afa57acc5919f22bd45788c8708921ad45a887d11a792bce6898b2d1652345476a8fd119d22ad41958d6915e63ef46e58c0b15b236f4405858919a6366450b8a4119ae321c4bb896515d92bce5968b2915e5329e6898c331bf233946e58d151daa3f446748dbd128e2cb45948ca71b96302c5664ca79eea329c6098acc93ef2c7c4fb4acd9a2a3b546e58cdb15ba2ac45578965185239345664f5b9a2a3b546e58cdb15ba2ac45578c9915123a42566c69b1d852ff66898c331bf2339468a8ed51fa233a46de8947165a2ca45fe89570f862b347ba4bfd9a26318468a8ed51fa23ff468e8a2b156a0cac6b4cdbd101635dc6b48a41190d37e65588b4913522abc6598b429b9726b45588dcb19d62d244d48aaf19662d0a620c7a71d51354e51f8d52959b289c6534dcb965e16f467b4ff384aa3b1a770ca191dc127a66898ce91b7a202c4f48b2d16522f0c32f8ff3190d33de67b8ab1155e2594580cf0916852bbe36b8f42965f2ac45578b2f19ca2d244d48cb31685336e6b2826d1d5535a650f8dbd101634546bb8a3d1ad12ad60878d68965f345476a8d691a2634546a6857b19f22cbc55a8d171daa3f447fe8cdb1a3a36f47e7cbe3147a200c0878eee965f344c68a8ed51fa23ff466d8d1d1a9a15ec67c8ce91b7a202c2c489e9165a2ca4623865b05f62d4475489fb1ad2043c6ad8cb9190e014c6788c6f17be31aa55acd131a2a3b547e88ffd19b6) (q (ReplayFast.packedGroup 6 0x3c3c5948f53077233cc67c857b1a9a28346748d4119ca3ad4603824507aa3aa415a8efb1c86348468e8d110a5e0ffc4998bfd1daa2bfc09f8b4f1fa233a46a08a0d1652301c1228ea9056a0f544f289d11e8226ac7878f53077233cc67c857b1a9a3c746728eb505c2152c42f8cc919ea2fe41758e5b1eaa3dbc53f8f971a0e2b8c5444bfd9ad62b24700872d17fa29fa7f4cfe9027e2d3c7e88ce919961e7c7448d21147e27347fc4fe99a3a28e45058ea91fbe3fa45d88baf1c8228447194a3996522d3c1ff8d1094172bfc4f2813f169e3c3c5948f53077233cc67c857b1a9a282c57f8ed5056a279409f8b4f1e1e2ca47a983b919e633e42bd8d4d1e3a301c50b8ac91636335c5d382811a2214bc51c8e5f1996016c09e8c470e5a29fc4e08b8f0ef634ba72fce0105c2217c6648cf51efe2fe468382eb1cbd282e6888aff056a3c74672852f126635ac170854b10be332467a8bf905d639647aa8eb31f2e341c56e8a889cbf3acc72c4a3999ca3ad45fece5b10c23fd26b5cad71bfd390e57f8ed519961e7c09f8b4f1fa23c3c4398d67200e286c5dd8ce91a82283415a8b291ea60ee46798cf90af6301c2678e891d96390c50b8a43147e335c68e8d6b0502135c6ff82e110be332467a8f1917fa3dba5ddcbb114c63b2a77dc13f169e3f444f58f0f200e21cc6b38e8917aa195c192838f1df62eec5ef8a3897773a245dd813c941b401c50d813f169e3f4478788731ace33a4665879f099e3a2409e8bd516da361c7bb8bcd17b23f9c77d8ecb13e637e44f589ef17772eec5068e429bf32bfc09f8b4f1e1e2ca47a983b919e633e42bd8d4d19ca28744398b2d1ccd401e09f8b4f1fa23c3c4398d6719d2133c7448c87148e401c57f8ed51bf2382c64389ab027e2d3c7e88f0f10e6359c5948f53077233cc67c857b1a9a339475a8c07027a397c5058c4f188a2f847398a631d521ac468488db19663c2a5f0caff1daa04fc5a78fd11e1e21cc6b38c871bf2382c5058c45189e26ac5948f53077233cc67c857b1a9a33946038ccb0ece3a245f08d090d6222547548b8507de18746e08b69087a0914798500796da361c5e68bd9200e1d4455a84bd1de228e255ac13f169e3f4475288751d1237843be8a38988b3b5409f8b29169e301c7878f5307723f446748e8905d604c47548d091fbe2f82505caff027e2d3c7a089ab1fa23c3c5948f53077233cc67c857b1a9a3c744398d67190e291c6728eb5143a33a47448c3d141631f472d8eb31a0e2b446228d1d1a422ad44e2807b165a27b2505caff027e2d3c7e88f0f10e6359c6438a4713562ca47a983b919e633e42bd8d4d19ca3ad47a08a1d19d23a2461e89a91416270c4e2807b188229fc7858d0715b6311468e8d2113d9282e7a08a0b17163102505caff027e2d3c7a089ab1e3a3f446748d411652282c55a8d1d163e1d5c0e582811bfe0b842a5885f199233d47bf8dcf183e39524f6c9ed139b2ec47214b8b95a2341a55aced51bf2382c09f8b4f1fa23c3c4398d67190e291c6658a1d1dd633a46a08b29180e3d4c1dc8e89027a2f545148d21171e2f845db8ba71a122ad466b8ea912ee0ad45c54a0b9e82341c620c9651f8232747ab4c459daa321c09f8b4f1fa23c3c4398d6719d235045948c07163e1d5c1408c4519ae2f7c6888ab518823ff2622c4d7188a331c6ff4f1d982a304c72c8d071d6537e657f8d3b15d22dfa4d5ced5027e2d3c7e88f0f10e6359c5948c07135637e45ef89fb19ad37e609f8b4f1fa23c3c4398d67199637e45cf8f1d173e2f2c09f8b4f1fa2332c3cf813d10e62f545cd8fa31df629945dd8a0b1c653c7664385bf138a38ca6fccaff027e28745a78f0f16523d4c1dc8cf319961e7c7528df9169a3c726fcced515fe04fc5a78ccb0f3e2f2c7e88ce91ff2347478788731ace35045948c07143a3d4c1dc813d17aa321c55a8ea91bf23b247688a0516da27347338eed174225947ce8e0b1a121ac47134eed827a27343d3813f169e2c7c5948ea517763bb427a8dbd15fe04fc5a78f0f16523d4c1dc8ea50b56313c3588dc5174234244b28e0b1f3936f67fe8d1093572bfc09f8a1d169e3c3c5948f53077233cc752882711ea3c767158f1d135127364e489cd17752cb64ec8b2c9bf32f5409e8bcb1bf204fc50e8b4f1fa23a047448a39174e2eec4e481290b4626aa6fcc13f143a3c3c7528873139a3bb40e98e66956b291c09f8b4f1fa233a47448fdf0c3a390a713c7a7163e2ca45a78d111ffb0ffc5574f4195fe3b5409f8b29169e301c7878f53077233cc7e88ce919961e7c5108bc912ca33e42bd8d4d19ca34447a08f4f193a3f047fe8ea918662d8c7fc8ecf1a8234746308b6d0a5e0ffc71388631ea9389e1758bf90d3233146c74ffd95fe3d047e08965193a04fc5a78fd11e1e2ca47a983b919e633e42bd8d4d19ca2f245108ce919ba3fa27a0caff1daa04fc5a78fd11e1e2ca47a983b919e633e42bd8d4d19ca2f245108c0719d23d0457f8c7d027e2d3c7e88e8914722ca46888f0f1ea60ee46798cf90af635346728eb512ca2f245108ce91d4a21d4665879f099e3ff44e88d191f2e13fc7138a6116ce35cc47a8e5b13d22db46c38ecb17b60b5453b8dd49c4f2bfc09f8b4f12ca31f47e88f0f16523d4c1dc8cf319f215ec6a68ce51ffa274468c8f971d6a) (ReplayFast.packedGroup 6 0x36ec7538d1d077229046ba8cf3038620ac67c8e210af62ed46a68e6119ca3d9a52cced514f614ac22a8c3b14ae29445308a59190e2f545b18b6717622eb45d78bcb179a27fc71789d5169627147188e9f1c5a3474628875111f238dc71a8eb11e022d2475483b91ff215ec6a68ef115fe353452b8a5114c22c846398b45183a28347d78ee51a1e25dc73b810b16f2341c5ae8cab197a3acc5558aa91a76396473e8e0b05d63f6c6848bf11e693bc666b8ef118ae31cc5068b449c5f2bfc4058a59190e38bc6438a11105635d468e8f6719ca35347a8857a9c5f38bc5208c751c6a26f462b8eff1c52269c616896500ba3d9c7078ce5135a34947cd8dae9c5f347471b8e2f0af635346728f6693ff2bfc5d68a5114b2321c5a78a1d1b7634741dc8a4119e633e42bd8d4d19ca38c459689e31c5638a42c389ff1aea20ac7424e739a3a38dc7584fe79a0e2d747598aab155231f47eb4e4395fe1a6c1b08e511af22a3c69c8e4c96e73c4c64e8b731a323d065558aa91fad3fe668e8f519c5e38de52b8a51164e31ca717caff14b23ac45a483b919e633e27b3c9651e263f0464e8f669c63321c5208baf138a38c477c85e71c6e38ba718cc87138a29045d78bad1d0a3a3471885871c6f070c6ba4eeb9dd638da4d5cbd5027e04f46658b4f0f3e3f446748a1d13563d446438eeb18663fe457f8ed5186604fc5a78fd119d226ac5308d7316463c3c5948f53077233cc67c857b1a9a3d046038ccb0f3e21cc7218fe718c239cc5b68a711d5230742208a0d0f4e3bd4573854b1df53f9e57f8ed51c8630cc09f8b4f1fa233a44d58a611ae63d445918f0f16523d4c1dc8cf319f215ec7a08c0719961e7c26788731fce3b547218c331ea2321c4d5813f16522d3c6038ccb0f3e3a045718ea91a8e2ef45d78a8515fe04fc5a78fd119d229846b986df183a2c8c5948a1516c20f5c2c28a831dce152c27f8ebd1bfe37445868e9296c32854503813f169e3f446748a611ae61b7c60e8ccb0ece326c5b0854b189e3bd46288f631c6637e2542cecd08aa37e44e28a849a8f2bfc76a813f16522d3c6038ae31d523f4467489ab14c235cc36f8c1d1c8630cc7a88b23190e3c3c7a983b919e633e42bd8d4d1e82332c3b3879f1d9e3b4450a845514fa37e46a3892d1e3a36fc5b78c4f188e3dc27f3cd87179a3f9c7528ed1142a11542958a7d1bf234ac6438767125a12f46df4d2b9d5222443d38bbb19353a9676a8e43186604fc5a78fd119d226ac5308d731ea22c8c6438b29180e3a9443a8ccb0f3e3c3c7408873179a3f9c7688a07142a115453b8df91baa34ac5df8e3118a224b475488910f4e3bd47cf4ff99a3a28a46908a411ff23b345d68455171e27146fc4bbb9a9a0b846648b7d19b2341c7f4cf9b19792a164968e3095c72bfc09f8b4f1fa233a44d58a611ae61b7c7218c3316463c3c5948f53077233cc67c857b1a9a3d04665879f088228343d38a831796152c7678efb942a326a721caff1daa30cc7a88c87027e2d3c7e88ce913563c3c5948f53077233cc67c857b1a9a3d046038ea510ea332c3cf84cf1d0221cc62b8a3916da361c5e68fe71da2281c513845514ee37e46ea8d2b17b638c466b892d06723aa46838b5d1d6611fc7214a0d9e3a3074591824b0882320434d87d709fe37446e782eb0f8e39647598d071efe3e6c6a84f5198663b5457f813f169e3d042678fd119d226ac665879f1f0a361c7878b291ea60ee46798cf90af635347a88df9169a3c745068d211a3a28e460388731ce63aa46308a611ae6307450d8b671df62bfc76a8f51027e2d3c7e88ce9135629846b98a0d1a42347458e8b29180e21cc7878e731d5231842678ccb0f3e3e146c38c1d1ea60ee46798cf90af61a6427f8d351dea0aa478c8afa9df7373c1758efa9ea33b5457f813f099e2d3c7e88ce91356332c3cf8f851b0e28346908d1d147229846b98b1d1652301c4398f0f1ce63aa46308c1d01f6286c7a983b919e633e42bd8d4d19ca3ad47a08e8113ca30cc5b38ae7177a2ebc7a889c11c62314464084ff1b9e0bac72d8fc11ea93d4657f813f14722d3c7878b291ea60ee46798cf90af63534672900715562aa44308ce51d6a396c72c8a7f1ea23acc571872d134a341c5428a88941b26ac665879f01f6286c6198ecca00f27945ae8ff51eaa29fc1758d1f1e5126ae09f8b4f1fa23c3c7a08ce919961e7c4398bd51a82359c4d59007143628347f48a65177604fc5a78fd11e1e21cc6b38fe914d229948038a1b19d2332c3cf813d17aa2e5c8038ccb0f3e04fc5a78fd11e1e21cc6b38fe914ca30cc5c34b979bf227bc4f88ecd1ff22eb45cb4bbb9a3a2eec76a813f14722ca45a78c0713de02e45058ea8977737e46198b869fd3401c50d813f169e3f4478788731ace33a4665879f1d4a3fa46fc883917762ff46198fe915fe3b5409f8b29169e301c4398fd11e1e37e4665879f200e2e1c7398ea9143620e47648a0d19d235044d58f53077233cc67c857b1a9a3bec1758d1115fe28e43ab8b4f1e1e2ca47a983b919e633e42bd8fd119d2133c2978bf90d3234d478c8b7c97fb34746908a3f1c81390e63e8a7e9df7339475a8f0a9fd33b545069007143626ac09f8b4f1fa23c3c4398d6719d235047a08b29180e332c7528bd51fd22bfc76a89e513a204fc5a789ab1fa2))) (q (q (ReplayFast.packedGroup 6 0x2cc63168e0c996f2fbc65b4edf969e3f4467485f10b1a35ca62acb29169e306e45c8d109af72b4c1408f831af637fa65bc68d196e319654c8a9d1ca5391e57f8fdb077233cc62982791c8e33e42bd8d4d19ca3bc464b4c5395fe3f6c1dc8cf319f215ec6a68c531e9a2a8c6728ef11d6a382450e8e0698a72bfc7ed83b919e638a464e8f2f154a2a8c6d8836118a62ca45a788ab1a21314e6148f169d6f2c846138eb69da711b467d4c2395fe3f6c1dc8cf319f215ec6a68ce51d6a3d5472d8f4097e32bfc5f84e4b9d663d5c63e8c9c9e6b0f545b94e2995fe3f6c1dc8cf319f215ec6a68ce51de238a479a8c971c8d284e1368d10992f2bfc7ed83b919e633e42bd8d4d19ca3ad47048a1d0aa236da723caff1fb60ee46798cf90af635346728eb51c1229fc7308dbb171f2aac78489a49e6b2d3c79a8d1d1ea22e3c5a78f351a3a3d447e88ce91a4230ac6438a1b17aa0bd47538e47192e28fc63a82d119f62e9c7828a12992f321c5a78fd11e6a347450d8ce91a423d4417a8ea7026e3c3c6b383b318ea28f467d4b8f98662e3a723cb4f1e6a34746438a1b1fa233a46908f5105ea3a9c09b8f0f1c8e359c1d98c75147a33ea723c2f51d4e12445a78fd119d234846438a1b17aa28fc63a82d119f62e9c5ef8a1313e2398a5c7caff169e3f446748d21190e286c5ea8fdb077233cc67c857b1a9a33942678ecf170e3b345d88bad16e604240bb80fb19ee31ac51f8c7511ee398c4f88b8e9c8b0ab45c34f3595fe3f6c1dc8cf31fae2a547148c3d19f215ec5a78fd119d2133c58f862d1e6a0b842a58cc51992322c73d8c711c8a391c64b8e4b16fa3c646118ed31e6a0b84645854b1c8e325c3168b1f152a314c63285171e6a152c72289fb1835314e42e8b17013630a46504ed39bde2c5c42e8549093e3b4a632caff1daa2d3c7e88ce915d63f5c7148f35198a0b846458e7b18e2152c7228e47192e133c5be8fdb077233cc67c857b19923c646118d7318d6159c3168b1f152a2ca460386a30a9230fc58b88591bf6313c6328c530d62335c6c38b6d17b6290c3be8c551bc131964fd8c1a98ab3bdc35f4c239daa18b458f8a9516522d3c6038fd119d233dc6118aff1fb60ee4679862d163e2a5461e8e0b190e2d3c7e88cf90af635346728ce918aa3f7c66e8c651d16024c6f78d4f1dbe2c5c3a28b310a91308e7548aeb08823b8c3518c23184a306a6f7c09b1bde04746504f3595fe3b547ed83b919e63f5c3168b1f152a2b547148c871436382c5a78fd119f215ec6a68ce51652301c6748f351d523f7c6528aff1fb60ee46798cf90af635346728ff51f2e18044cc8c29194132967a08cdd194a33dc64780fb18a22cdc2f28ecd1ed634247458edf0a36024c5b44c8f95fe2d3c7e88fdb077233cc67c857b1a9a339466e8f5719d23f7c6438a1b099e33dc07d8ecd0f3e3a2c7518093191e2f3478c8d8715061a6a647caff169e3f4467b8fdb077233cc58f8e0b19f215ec6a68ce519d2133c6478ed5163e2ca45a78c071fa233a42678e47192e2a0c35185491b0e2c5c2f78f6d18ae2c147968de0991f13fc6478c4f120217bc28d8f551b0e342451c8c210dbe3cda647ce0b1fb60ee46478f6d1a9e3b7c70a4ca5969e3f446748fdf099e35cc1408b551472361c5e68ecf194a3a8c3cf4ca5969e3f4467484cf1ae631ac1408b5518ae28e46c385ef1949323e5a78fd119d2133c62b8a391b0e37844fccbdb19f53f5e57f8c79196a27e47eb4f358e5a2d3c7e88ce915d62b545948b1f1c0a10646884e2995fe3b546438a1b169e3f447ed83b919e633e42bd8d4d19ca3ad47048b29180e33a42678aa51546279464e89a51d2239345b98f9d18fa02cc34d88391d6638a468e8f191e6a315c51c8d8716da3b2c09b879f1d163a8c0498c8f1e12269c76a8fdb07722d3c68e862d152e382c5948c0714ce22646f08bdd17b62ae46f68d0894cf3b545a78b29180e102c75449a7934e2d3c7e88f0f055a17bc5b48dc71bc2299c64449a788163aa2714caff1fb60ee46798cf90af635346728aa5134a2a8c75a8e091c523b547a88b4f1fa233a46908c8714362ca460389a705ea3a9c77f84cb08163aa24d3caff1fb60ee46798c8719f215ec6a68ce513ca2dcc41c8a1b18663b32714cc8f1e113bfe6bb8a3d19f53d460878cfa991f2bfc7ed83b919e633e42bd8d4d19ca2a8c7788eb51c1228746474f3595fe3f6c1dc8cf3154a2a8c67c857b1a9a339474889a51de23ad47048a1d1e6a18b46478f089e6b217c5948b4f1c1a34425f8caa5154639f2638caff15562aa473e4f959eee32f279dc6df1e753bf662d8b4f1fa233a40428efc9fb72ca47ed4c5d9f2a317268acd151da93e5676a8fb518e23e5267dced51f6a2d3c4fd8c0719ad296e57f8a5b146e353462e8cfa9fb72d3c7878f529e9b341c7598c7d1fce327457d4f0b9d6a396c72c8f0b1f823d325aecb771a1f396c64e4ef193a627645b94cfb99f615ea718c67f1fa233a2717caff1b413cfe79f8ed49f6f3edc76a49ff95fe33e2730cff514fd388669f8c71169135d668e8eb118e22d226ddcaa91546339e6738ff494b32bfc69d8ae916fd3b7652b8a611ae633a274dcaff0f4e2c7c593889108823b8c6628e9b19362c1c76e4a519d9a2bfc53d845514a2321c5ea8a59128e0bd42488b4f143a) (ReplayFast.packedGroup 6 0x32da53bcbf3183e1b047db8b0b18ed369e51b8fb51b9e2fe460e81011c3d39d660a8a3718ba0ee46798cf90af637ac73a8c8715a2369c52d8ce506c229dc7fa89651f2129de51b8c5d07722b147058eb91a1234d434c83611af21a6c73a8ad1190e37ac5f68c1519f60a547da8a4d149229dc34c8deb182a28dc67d8fb517e6307460f8e1d1f6e14bc4558bf918c23f2415a8b3f168231dc7ca8cd915f62bbc7ab4a7794ee373c6ef8b39168231847e48e5718322cd45458ba90ee60b247db8b85187e3aea5d4ca3719f63bcc7ca8a9919b238445778afa9b4f3ca46d38f9b1efe3b047db837f183e2c845d48a7f1e823d5c66c8cbd1abe38bc5728fc9196e3b1a6afca5b19ca35bc5cd4ba994b6339475a8e09146e31741dc8cf319f215ec7fa8dbb1ebe2aac4d28ba91e1130fe4578c3f1abd2bbe57781f914fd3e5651b8c5d077233cc67c857b19f6251c7ca8da09d7334d434c869b1bd62fb460a8a371f6a30845f38eb89ceb37ac5f68c15158a382c51b8c5d07723ed473a8ab91e9e37ac60a8a67146e33ec14a8a4d1492121428d8db294cf3e945338deb14ae294c7188c1d183e31ac7db8c6f0a5e0ad45fc86991a6a2db2533ca771e52154453f4e759a1230845f38ddb0d3634d434c8eb99b9e377c59c8e5718322cdc77982c916b1376e6108deb182a28dc7da8f7f1f6e2c8468d806b1bb63ae434c85e5167239d255cc9651bd630545628e0b14b6339475a8e09146e31741dc8cfb1f6a31f47fa8f5f1d663e446388cd906c206847948b011572308460e8c1f1a12387c7db8aef0a5e299c7d24ab9946e31741dc8cf319f63ed46e78b391f92387c6d0824b07aa2d2c5a04bdd8a5e299e15a8bf894ef28dc7da869b1a6a1a646e78b390496395a6f5c8b912ee3eda562cd3b15d22dfa7e4ce3114ae294c2f8858d1f913bae26b83ff1f6d325651b8fb5168e3ac457b8cd6969b391c4a38b4c998730240808dd09f232aac5548db09e972aac5548be495172a3c5458e50971b33cc1dc8c4f06361f1c1278d171c622e345a48fdb1a7e35943be8f471e96290c7c84f4790061df47a34f4b9c622e345a48d3f15fa3d2c51b8f53171233846378d6517c63f6c1b18a6b178e2f4c5e88f0b083233944d68daf04da1e9c6614d3d9c4234427a5cc5d146e3f6c4058e311aea2e3451e8f5319c22d146378f4b109e33b44cb8c86971b2e345d08f9295232a445468d3c97d32fa45f38b769bf7240c3d38d8f192a37ea76bcfdb18ba28dc55e8d651a7e33a47918b489e073acc63e8c40960325945558aa9160129d626584d319712e6e723894717353f4e5e081d31fa53b4e7ed83b919e633e42bd8dbb1a9a339469a8a891f022f945558ff49c072ca45a78a129d6f01ac75b4c8398163e0c6418f7e9d7b3af442f4f7988223de279ccbd91cc5399669d8caa93eb2da44fa8dc09673373c59c8dde9fa32d3c7e88ce91c523c3c67b8f391cc92cb67ed83b919e633e42bd8d4d19ca274c5964e019c022b247014d0f9fb60ee46798cf90af635346728eb51a1d26ae4d58bc91da62e026b9cb4f1fa233a415a824b1ae5269e2dc89291cc12db66098f7e9ac3303c7c14b599c9232145ac4e41899e2d3c7e88ce9196233dc6358bd91c52291c62989730c3a39046b08cfa9963314c7148cb10d7e3db467d4cb1969e2ca46038cb116da269c70a8e4718a638a450e85ef07de22cc5358d9b175a2eac5e88a7514e6186467d8a4503323bdc781831f08a2247c33d85911b8226dc76b807b11aa3bac56285231bd532c67548b6d134e314c6588a6b17a62c145b689651c9532c67ed83b919e633e41ef8b051b1236846588cd910c224a47ab4b6d934e2d3c6298c5f1c523f446748b6d179a375453b8cfb148a066477b849118663b424d3cbdb19f527e619c8add193538566298e1513f238a462986bf1eda33ea4fcc9f91762385471486ef0b5229046298d9b19f629cc0cc8ef711ee32e270ace290dde16a45208c5316522d3c60385ef07be3aa467d8bdb03323bdc47b8d77145228ac5828fdb077233cc67c8d891e5e32c42dc8a7e99db287c6764f6d948a3db279bcef50d35392e7ed83b919e636847978e4a94d737845358da29e5b30944118ef4960b3f6c1dc8cf319f215ec6a68ce5118a1c4c3c88f549edb2f6c0cc8ef693f316a44fc4d97943a3c3c0748d969c8f348c7144ed59fb60ee46798c0f182636845bc4d9780ee399a618cc310a9a365a5ffcaff17fd37de57f8df69f3b2bfc7ce4b4196823b52797caff1e5d368657f8da096f72bfc5bd4f9795fe3e5a7c5caff1f153e0657f8f809cfb2bfc73e4e9195fe3a426d8caff1b613aa67548ed499f32bfc67c4e1995fe386272acaff1ca9383e57f8e0e99af335c76a4be595fe2f92726caff1c9934ee57f8d3a99a32bfc6684ddb97ce346c035884b1bb5392e66c8f411c95343e6878c229ca72c8c77a4ccd969e3f446668ce89de73bcc7294ea38f3e3a8c5e68de117b633ea79dcb4f1fa23cec6744c538efa33ea4fcc9f91bc138a64b28aff1fb60ee46798e2918a6391c6d08f2f19b2323e7a08f569c8f2bfc7ed83b919e633e42bd8d4d18a6391c6118ce51de22bfc7ed83b919e633e42bd8d4d19ca3ad47048a1d025236da652ced515a62b945948b4f180e3f4467484cf177e2f645ef8d8719ae3b7c5908cb71f05)) (q (ReplayFast.packedGroup 6 0x28a476789f317453fae64a8feb14b633947858c4113523bac7e48cd9136a30dc7188a5b19ca3c2c5e28ab1179a2f5451b8cfb044a18b47329005140a3cf458f8e31178a2ac45e68a3718ba0ee46798cf90af633ec4a3862f149e292c4f98c3918c2383279ecf6711ea0f7c6c54fc98d5629fa7f5c8631a0d2e8e47a8f669f6f10647db4e0d9776326a732c9b5186e296c6728f0b146e31741dc8cf319f215ec67d862f149e292c5cf8e651ece30e465e8bbb1f3638346648eb71f6d26d613683391f6d3c0e78189b51e062b447188bc515622f3450a8a5b19ca28dc67d894718fa3acc7ca8ba31c622f145588bcd142a28dc67d894713d63b3c0798ad719292e8e78989f301e62b5c64a49b593522b447188bc515622f3450a8a3718ba0ee46798cf90af6296c67d813f12ca3bac7a68b8101462b5c64a4f03946e31741dc8cf31b423cbc66c8c4093e727cc7674ff7982a04c46e74bc5978a2ebc4e48eeb1fee28dc62e83b919e633e42bd8f0319b226d465e4ba5946e31741dc8cf319f215ec6dd8a5b19ca3e5c7268aa51fe926d651b8cfb0c5e293c52589b313693bae52d8ce51d6a382451b8c5d077233cc6f54ff7978a272452d8ce51d6a382451b8c5d077233cc4b28ff71dd637aa7fbcff7174a259452d8ce5178a2e8c5b98a3718ba0ee47818cf319f215ec7f58f4d175e33ec4a38c611f923cf451089f31ffd3fde7fb8ac51812373c5fc8c1f1ce937ae6db8df71e9d27ce4f98eca9fd725947f58ac518122f145d78a5b19ca28dc67d89471f6a37ac54f869b1a6a3ae46d38cbf174631847e48b4116e63cf41568ecf14522ce464a4a9f9bd63e6a59cc6df0eae395a682cc6d13492e967fb8ac518122f145d28a371f6a30846828dcf1672377c14e884b1c3a0b2454f8b371bb13fde7f58ac518122f145d2800519de3fdc6148dd69fef1a6469a80051fd628dc62e83b919e633e42bd8a5b0c763e2c7758ff71fd618ec5e28ddb17462e145108db31e792e160028bc5146e31746ed8feb0c763e747058f8b007a2e145d18a5b19ca2dcc6178baf19f617544a38a4b149a26dc681843d1b263e944628f3c9fef3e6c7a64eeb978a2ebc51b8c5d077233cc67c857b14b633ec09f8c571dd637ac64a8f4d144a2e026edc6991fd62f144e48a5b19ca3ad47048a3718ba0ee46798cf90af6376c6f58ff7153618ec5f28f4d135e381a7fbc00519de3fac5628c09178a2e946148dd69bb725945e28ba5158a00147f58c0909fe3084642803d186636cc34c8d1b1f6e1dcc73b8d35175e28dc62e83b919e633e42bd8a5b19f6251c5be8cd91bb636843308f4d14423fdc6f14c85990a39245ac8a9f093e37725abc11d1bad36ce0028d5918123f247f94feb94b633947858bc5173e3d9c4e48eb51c12276c0948db69a0b30845628c091bbe346c73ac7731f6d399651b8c5d07723992562cbc5146e31741dc8ac51746399451b82eb1682013c6278bc51392296c6728eb51c12317467d85d51496293473a8b851a0a3d9a73ace0b1a762ba45bf4e659cca2e844b28d091c163e72732ca5b19ca3c2a5d1ca3718ba0ee45d18d091e06382c7328cd8958b25940988bc51392296c6728ac5173e39d45b94bc592ca2f1253bcabf1d8d32fe51b8fb5056a092c70e4c8f9d6631f464e8c8e958b296c6728eb51cb632747a08f549ca717947294ff395a63fca79eca3718ba0ee46798cf91b123cbc64e8f3c978b296c6728ef11d6a38245e28b7313b636dc56281291e152f165628a5b19ca3c2c7788eb51c1228dc62e83b919e633e42bd8cfb128e18bc1128a4f149628b44ea8db71e0633645e28a5b19ca32fc7d28ac51e16296c6728ef11d6a38244ea8db713ca1aac0c48fe6978b3e546d08bcb11ea40146c58a05189e3b3c6308bc51bd6304c6d38f9a978b32f41a889b5936a374a7f3ca5b19ca3ad47048b011cc132fe5628a5b19ca3c2c4808ac514b633947858ef11d6a382465f8fe7158a296c6728f0b1de23ad47048a3718ba0ee46798cf90af633ec11289d500ee36dc6c58f03177a2f2c5e28cd91b4229dc65e4cbf96e6276c0948db69b4f34d46648da69fcf2b1452d8ce51e163bc475a8e09146e31741dc8cf319f215ec67d8225189e39d47b389d500ee36dc6c588631e062ef45e58bc51fce33646f58ad11b4232f47e48cbf1fd539d652d8ce51d6a38244ed81291b6d2b165628e0b14b6339475a8e09146e31741dc8cfb0baa0a545258a4d149239d4627804f05d604c45c28b411a1236cc17389651ece3bc4682c9db087a36dc1b78d049ceb39d45ab896519392d5e73a89e515462a9452d8ce51d6a382451b8c5d077233cc67d86c318fa37dc7898eb313b225946318b431c9a1a6c5ab861b1e5e3e546f58f291e1207ac4e18443144e34bc4538f5696af336460a8b570c363e527abc9291f492d5e6438a3718ba0ee46798cf90af633ec3178a4b1bd62b447cd8ec1197a30d43b5800b16ad369e34c8da69ceb296c6728e751eae31f47fa8eb30a9a3e527abcfc11ead3e5652d8a3718ba0ee46798cd91a0e3e546d04f579cea28dc62e83b919e633e42bd8f571f1e33647ca8e2f1cea28dc62e83b919e633e42bd8f8f04f2310c53f4f9593fa28dc67d8bd517924012621cc4303fa35c253bcad31f922b9412a8ec7132635646348cf51b4e29dc6998fb71642) (ReplayFast.packedGroup 6 0x2ba46558cd9188135b67148b4f1c0634743778f5114823f6c1dc8cf319f2391c6bb8f7d145236247978e4b1daa35b453f859f15121db46984f039c522cb450e8f0f0bce161c7458f03125a399c79d8b4f1c0634747238a29055a294279dc9651c953c0e5a78e031a3a3c0c51489651c953c0e75382c10b0e3a2c7148b4f1c0634743778fdb077233cc67c857b1a9a339472389651c962944792824516e526ae5a78e031a3a3f6c1dc8cf319f215ec6a68ce51d6a38245968a1d144a25946db89ab1c952bae7ed83b919e633e42bd8d4d12ca3d32720ce29169e39040cc8d149c072ca45a78c07099e2c7c70182e115ae2bac7548f031e76361c4fd8a3919622d5459d8d4093f727ec31684cf1e063cec6c38efd18c22ca45a78c0715d63aa47ed83b919e633e42bd8d4d19ca3ad47048d8918a617bc751896520022c024fdcae9195633646204f039e062ca45a78c0715d628e47544aeb8f4e2bac70182e1163e2ca45a78ad71c0a10646884a3994722ca45a78c071c5239040cc89fb19ad3c0e56b8e0305c22c7c5948b4f1bfe10646884e039fb60ee46798cf90af635344b28e031e9a3c0c6388ce517e23fd4529896514ae392c7ed83b919e633e42bd8d4d1c063d3451089fd191e33242678f1917aa3c0c56b8c7119ca2fc47fa8fd71c1639ec6458cef16522d3c6038e291d523f7c66e8fff09223a2c0498c43152a18b46f78d4f0a5a30a46d68a8d1cfa2a6454d8fe516d22dbc627874516ae30547e84a538b72310a7f2c491026e391c7148a1d1fc9380e6648f0315ae380c6088c291d85295e7818fdb077233cc67c857b1a9a25946388ce517e23fd46648b29169e303413c8c431e9a380c7bf8d109e0725946878fdb077233cc67c857b1a9a339475a8e09165a28740948db69c83133c7208d869e6b3d9462e4a278be23e0a7e9ca271fa53df65158a411ef9310e6218a7e96872b5c4fb4b0192ca29fc5808dbb1cc23c245528b42a0032f34513900113e63cd24d3c861134d3fae6e389ef1b8138463c88e10992b2c9c5958c6f18d52926723894719c22d147c28c6e949733e42bd4cfb964a31ca558c3ff1e7d295658f862d193538f652d894717aa321c5208a2916ce3b3c71a81c91e0238f2674ca5519d13d967b28ce899ef296c67b4b3d94b62cf24f3ca5b13cd36766ce8ce89ab733a452d8d5a978733a452d8bc29b57296c6d54fbd9f7a33a278ccf1919d12bae5758ce89a4334846744faf94b63eba633cc6719d1403e52d900e94bb296c52e4fdf9fbe33a25c4ca5b171131ce52d8c729a97352c6744c6b98d633a2670ca5b19c135066a08ce89c77296c71d4bc594b638f26b3ca5b1acd3c6e78d8ce89b0f361c6744b4594b62d126a2c0771a8928de60e8b2308823b8a708c7131c2138c66018ff2a0032f345138ece9ec717847b187bf1b8d2f662df8bd9200135967ba8ce51e253c8e6748f231aca34fc5a44e1797da2b6470b4ceb94b633aa674ca5b19d13bae79f8afd1cad296e4b28a5b19ca3bc477581291c6228dc52d8ce51d6a2f1472d8a7f016a04947aa4bc59c6228dc52d8ce50a9a09e430d8e60951f2a3c54682489c63296c67289651de215447754a37946e31741dc8cf31c6236847978cd9188138c67188bc5156228dc67d8363149629245e68c951fd631f47598e31178a2ac45e68bd51e06295c5298a5b19ca3ad451b8cfb1ba63e945cf8a051442401468389b5149e1e9c72d8c111fce3edc6c79002973f3fac63e8eb31c622f145588bcd173e26d45dd8f9513923baa5cfcfeb1c622f145588bcd14b6339475a8a3719f608945cf8feb18fa3acc51b8c5d077233cc7188df7178a2ac45e68f0314b6339475a8e0919f60d8c09f8a4b149237547818feb1ba63e9463e8eb31c622f145588bcd14b628dc67d83631496292437e84bd1a0e32b46088c611fce1e9c7db4dd59baa3ec46308dd31f4a30447f387a71f6d3ec66838f95170227246db4b9f9cb62e7c52789651de23bac7d883df1b152e7e7f58c7d1d66296c6838f951392218c7754c95992a03cc48e8dd49f63296c6728fb0949f31f47598cd9146e31741dc8cf319f215ec52d8ce519f618bc5278a4b173e25947898ba518721a6c7f44fe785c2152c6648a891749374e7188bc515622f3451b8cfb06c6292c524844d0bde32b27f5cbc51e0628dc62e83b919e633e42bd8a5b12ca32747f58dd3144228a45138f4d192a3f9c5f689b50f723ca458f862d152a34d46648c9905d20b840098c9b16aa16e46508b3b19be1f6c7dc4dd39c622f145588bcd146e33ec1b18a4b1492374c4b28c9d1f82295c5298e3114b6339461a8cdd1f4a2b7c7188bc515622f344d48eeb18822eec7f58965193a3f0452d8ce51ade3f9c3968f031c622f145588a3714b633ec09f8fb705c233247948d070dfa2e0261ace31178a2ac45e68a3719f6251c7678e31178a2ac47f58c4113523bac5e68f03146e296c67d813f186a38c45e28ab1089a3e9463089a91dd62f3460889b3186d30d668386fd1701374e64a80f3123a37525ddca5b146e33ec09f8c57136a2e046834fb79936380458d8fb6986f26d461b8a3718ba0ee46798cf90af633ec3178a4f14962c7c3d38c9b05c22eec6648dd3186a3b027f5cc4113523bac7818a5b19ca3c2c7f58e31178a2ac45e68a5b19ca28dc67d894701e6)))) (q (q (ReplayFast.packedGroup 6 0x345457e8c0717d63aa45688c131efe33241708b431a3a1a6c6438699191e31e47cb8cd91c1634ec5d98b2d1a42304c7bf869b1a763e5c66482e1148a33e4679819907de0ee45a489d713ba277c4f08a3515423abc50389c31b6e32bc53f8b311a3a3f3c0878d171aee308463089ab02522fa25d9cd830af6339c6558b2d16d6321c2ce8d15148a2e9c57e8699001a06647e7810f19e22ecc5ef89a9146a3d4c1dc8d091c6a28a46c48a271c3a2c8c2f2858d19012d0e57e8419163e2d0c6ff4e35965a3484643859d1c6a35dc78084d3178926a65968d211c82043c6788bbf03322dac4d4859d148a281c6bb8db718c234cc6278fec9a772a945518e4c946b33dc51a4b438dbe1d5c70e4e6b99d2043c6ad4beb97d6345446686b105d639ac5a18d3b15d22dfa5f5c69917ba2bf45f5824b1c392fae34c8bdd15fa2faa63bc77318ed2fae51b8e1c96872bf45968e0b12ca3e4c7a983b919e6342467c857b1f9e34745a182e118e22fc47c584811f1d3e4e7868f931e22218c4d64e6b98260bac3e386b1119a2bf434c8ad11efe22ac34d836119923264735801312ca2fac4d58c1d044638740c98e1b1db62a4404d821f152a30a46d64a918d3223346098f7f0d361ac41758beb1356088c57e8c1d1c3a064c1b08e6b0f8e33244558e1b1db621646418f971922040c4508a911c9a2a8c6f349ab98262fb457e8dd10a5e1dcc72b8c191de52fae54c8beb154a3932714cc1d1ba132d66098f7f19920b8446684191142380263ccc79196a3932620c363165934864058b2c992f23945964fdb852a2cb267bc42b165939060688b2c969f251c5964b29827e2cb2701c6c31659375e54c8a9b1bad2cb65968e0316522d3c6038e4119ee3aa47ed83b919e633e42bd8d4d19ca3ad4704818916012cb65968c969c072d3c7018d1d1c8234847ed83b919e6368466c8f2f188133de5a78e031a3a133c269838519ee31aa720ce41169e380c68e8fdb077233cc71484cf13563d4450a8a2b144a2a1c76e8cb11646361c76a8e4b1ea22a1c2678cb11b0e2d3c7018d1d144a28ac7598c5516522afc69a8b6d1a212afe2678a871962361c7208f51142a2d3c7018d1d1456289476e89ab1daa3acc62a8c1d16463f6c1dc8cf319f215ec6a68ce5001a0d2c34c8a371dc63b1c6e88dcf07a2179455f875b1cc209e46f84e4b9e5e392c5758a7f152a09046518b5f0d3616146404eb39fb60ee46798cf90af635346838eb318fa3c3c53f4a87969e380c68e8f51144a3f6c1dc8cf319f215ec6a68a871a82302c4b28f4c9a8326ac7ed83b919e636847978cd918812a1e4d58fdb077233cc5438e411a823e0c5a78e031a3a3d445158fdb077233cc67c857b1a9a339475a8e09165a287400689651a1e04a46db4d0f9fb60ee46798cf90af635346728f4b1f02343c13c8e60950f36847978cd918813c3e7ed83b919e633e42bd80b5024a3e3a7a8c9ab1c8238a45a78e031a3a1bbc7a88a411fb60ee46798cf90af635345948c071e1e35dc2f388f7150e359c7148b4f1c0634745208f510dde35dc54389ab1c823f6c1dc8cf319f215ec6a68b29180e133c76e8cb11b0e3b545068d9712ca3aa47a68e4b146e2b6462a8ed3193a06244628a7f04fa308a506c9ab099e32c46c38b4f150e3b745308fdb077233cc67c857b1a9a2ca46038a0d099e32c46c38e29169e380c68e8a411ea21bbc6bb8f031fb60ee46798cf90af635347238c551a0e3acc6188e589c8f133c6588d871c522d3c7018d1d14823d443778d771e06303c7238edd16463a9c1608a1d0bce3be42c38e41165a3c3c6198fd51cce28b44e2892d1b6a2ed47464a0d9d52283462a8b79160a36826b3cd411ace3de44b28a591e9a392c7058ad918162b946848ca51f06398c3a88ef719ae2c846138cb6950f28747ed83b919e633e42bd8d4d19ca3ad47048b2d090236da6cbcea70582179c5968e29143a3c3c4808d9700ee2a1a6cbcd971ec638aa7eacc1d0bc23d8c5b78c4f18a23f524d5ce29169e380c68e86ef1ea229047ed83b919e633e42bd8d4d1652301c7238f0f099e30f45148d770bce23dc2c38ea713563a2c5758e3b1c522d3c7018d1d14823d443778a291aee23dc7b68d149c77361c62a8e3b1d1628747238ef9169e380c68e8a2917aa38a45208b2d1e1e3d847148b4f1c06347452089c50b7e3a345db8e629ec338ac4f98bb1175a3d8271dcc6b1c762c945288d731fb60ee46798cf90af635346728827174535ce7818a0d1d513d867b08e629c8338a45a78e031a3a1bbc7a88a411652301c5968a1d1e1e133c6308e411d5235cc6c38e1519ee31ac6668a29179a35dc47b85871d4e3ce474585bf13e638aa666cb29169e301c7208ea9199a25947254e4198c238a45a78e031a3a1bbc7a88a411fb60ee467984cf1c8232c46c38edf1e063e9c6bb8f7d19722854514805315d633447978e4b18aa382c53f8f591a9e2a54120865b16bd39066308e29099e350467b8b3b167e31ac30e8e411dbe35b45a78e031a3a3d447148a411fb60ee46798cf90af635346728eb51c122cb450e8a251f4e23dc03c8e6319962ec45c08db69adb2bac62a8ad11c8238a430e8b4f1c0634743778a411fb60ee46798cf91ada179c47b85871d4e398c74582c1176234c45a78e031a3a2cb450e8f0f17323c947334d319b12) (q (ReplayFast.packedGroup 6 0x152c42f81f7183a3a6c6408d5918e233d46488e6f19fe31447638dd118661124587845f14de2e446238df317fd34ce6948be91a7a33a457084191af637fc79a885f183a33d46994aab8fae13fc6e78dd10eb63542646cc5d191a3c14674860b09023e2c5f282e1001a2aac5948daf18063fca555cbe91a7a3c145708c871dae34a45a14c8d99ca32344638f0a991b33944b28ef11d6a38244b285bd04f23982782cbe91aea3c146468c0f19da3172730ce6115562aa46824c8d991a3172730ce61154a2a8c6824c8d991a3ad4704896517d23c147a98ce1169228bc6ba8f01147a38847e78ced201e28d42bd8b0114560cac6698d7714da31644e18c6f179e0e146b084c30a5e321c67f899306a6335435a8cf510b227c47054a3597d235d47828ced1f9e33e468b8c211ea6403c7108a2f146932364b28f0517d23d4c5178d7519ca35342bd8cf918ba38847e78d1719da403c6108a35946a00344c98c8d1e963e0467a84611b9928d667c8be91aea3f3c68b8f051ea638845698a2f201e28d46b0816b165e2c8c2f28c211dc63bd47c0853109fe3732676ca3d16923c047918ed7190e287c6d48ced1aa6350c4e14dcd93e234cc7f68dcc9a870cac6a14f05945e3c144ee89d7118a1c4c3c88ffb1d5e29fc13e8b769e233c447868b8113593c165f48d7519fe132c7828c331e4224048084f058aa23c42517cbe91aea28bc62e8b4917d23d4c6ba8f011c423c143778d5d16de33c45e78ed7177e33ac4e18c0f031233fc2698a7514f22eac34c8ae91dc53c165a48c871b52062467f4bab92ca2f947a58f81175527c661086b11a6536a678084cb1b5228f462e4da9943e36a46bb838513853a0e2658c671aed354e5f48f5319c22d246438a1f1e022e9c51e8fcf19da270c63786671aa631d41688e8313e23c141bc8ed8945f28bc5188c2b031230cc7908cff1202132c6e14bab97563c045e78c5c97572eac79b8b6f186609e40948a251ea92eae0c48cfe95d331446998c4f1b813cde7918abd18b92dbe5f48f53201e3b5a512cd5d16921bbc5208f0119d6270c60e8a6d09a629d45128a79135a34fc5b788b918a23cdc5b64bcf97be33c25bfc965191d3c060878c5c9ecb15ec6a68ce4955f1e9c58f87c31a522abc5fc8f6509fe11045414d2997d20ffc69e4d278dbe1d5c79a4a8995ae2fa452d8c13151234d466482e1168634f264dc3ff163e326c6ff858512662a0c72b4f458c3a3d1252dcbe914b533a65f48d5702c202146748f5294b709b469e4e0398322fb46098c1d1de5347e6108d1e97cb259402e8d7117c93b8630589ac94933c8c524801f19f531061368ec0992f07243ef89c29a433dd47bb8dae9fa72d3c7e94f7d9a423df27f5cc971fd527d664b89f49c7b38f459649f3969e27ca63dcb4f18f52f665ec8b2c9a8b35145964a759a4229d2535cc4114d533b66908cec9eef2d3c7bb4d539aa62cb27c2cb4f1f0926f64de8b2ca01340245964ea19d422cb255ecabd16592ade6908ab69f9f3f3c5964cf199e22cb2594cb291dc13c1e5a78f069e873d0c5964f33992e3cca7f0cb4f1fc12ace7018ab295cf2d3c5734f2b9e562cb27f1cb4f14b63f8a6d4cd211b5136666908d9896c72d3c5b14b87969e2e1a7c4cf8916592e765ce8b2c96972d2c5964d8d9b1a2cb274fce9f1659404664b90109f472d3c7d1500ba0162cb2777ceef16593d167a28b2c9c5b38b45964e0b9a4e382a684cd091c152d9e5a78b669a9f353c7054e3f9c7e2cb26a1cd211a8536e65948db894df325c5374b8196522e02768cb4f1da13b3e5a78ece9d9b2d3c7664de198823782765cb4f1d9533de67b84b09b3731046cd4fdb9fb634a26e3cc971b8d370e64b8dc29b83325c6e04b539fb62d4a6d1cc411b4535de6908d7696d3325c5b44b6f992e2dba720ce410b2132e66908cb898eb348463a4cd39a42334a697ce031a5d2bfe52d8aff0f9d26a65948c87143e26a451e8c5c935326a40e48ceb1e223c344d68f0117922e024d4c9a916fe31724d4cb2d169e321c50f89ad1e1a33ac4d48b4f190e287c4f78f6718662e1a4d4ce3f176230cc76749ef969e2cb464389f113de3b3476781091e552f165968cf917ba1ac45e249fd9a422d3c68989fd135a2c8c6438a1f142e315c7868ceb039231d40bb8c331d993dee4d48f7a9a3f22e45b68c130d62347a4dccd21143e0ecc3ef8c7493fb2c8c5948d21165a321c2368a2513fa2c4c50b8f3516fe26e42658d211652285c5bf846d190e28946698d7704d20e146dc8ceb179e3c4478681fd15d233924dcccff13722cb44fe8a17175626f424089651e9e35c402e8c6317ca274c4ec8e111ac926e66dc8b8103be09a47888d711d0631d467589b9141e298c71c8c6295d33c847ba4b7f96523484512846d17922e046dc8c8704d23c4463a81c919d53fb65968131178b3f3c68b4f0188da3172536cd211aee29b46694f9d9fb62ec45d78d289c17382c7ce4e739b561d7468e4f5d965a2f545148f5c938732544e18c069d633ac45958e72995f39ac68a4e739a3a39cc6378ce09d932d3c7648ecd179a38d475483330a3a3c6a7cec9651f3938d65a28e35168a297c6578fbc9c6b352c5938c069353275c4ee8f1297d32c9c5958f3493572cbc62e4caf9656301a4e1cbb319c128d68078ec6976733ec6374c7992ca) (ReplayFast.packedGroup 6 0x35d451e8c8713722c9452f8b230bca31bc6408d2d09fe3fdc7c94c5f98be3c8c6948be918ba34f4693841915ae2e5458f8dff05c233245b6885f19ea33147108f75190e25947c58c7117e212044d68f0d15c233845218a1b164a28dc6378cff01f60ccc66e8ecc948733ac5218bdf17d234f46648b6d1cee35342bd8f751e6a33ac2978bf9189e31dc6d78d211e0e299467f8fdb8d620bac67c8d1712ca200c7ed8c7117e23bbc5d08ee11ea931de3308cc31812194c5f98c76972b323c62e8c5f1e46349c6948be91a7a106456b8ba7190e339475a8f0d12ca38247788b9517aa286c50b8c8f19923e2c5b684811a0d285e17080051bfe285c58e89bd1e6a33ac6db852f17be12045fc8d07169e22ac5918f3515922c4c7bd8f5319d636ac0e4801f19fe35d47918f871a6a1a6465a8bdc969f38fc65a8cff169e02e47228f66972b259462f8f231a4e34a47108be91a7a106456b8b95163e37fc1708cc91f1631c45f88b6d09023e3a62fcb1f18ba1df462f8be91a7a321c5aa826d191a28647ba8a1b179a2f6c4d68db91e2233a25edcc8717d2317469e8b5504da323450c8f75190e3e145e68a1b17b6317c7868ae1169229244e189f3148638fc4f78f669433323c3be8ce51a0e3ad450c8bd1170238244b28d711e9e3bc470389d513b63c4a5aacc8f18ba1df45f48d3d190e2d545b88c8f16aa323462e877d18be2fa469e841915ae321c6308dff05c237846838f7514362f345248f1115c12dc65b88c8d190e3dd450d8bcd18663b3a5b8cce51a0e3ad450c8bd11702378470489650b7a35c45b882e116623c226f0c77d14322f445c08f8a99d302845708a4918f52d5656b8be91a7a22ac5aa8c99185233025aacbe918ba34f4455877d17b6106456b884110be37fc5aa8c6119d20d6c67f85ef1bc22ef4620869b166225947cb8d3b1b913b960e48a3f18e9360e66c8be91a7a317467c857b1c4236846c18c8f1a9a2fa469e8b23183a3b1477a8ee51dc61a6c27f8b1118ae0ffc45c8d751a0e28a45e48b8117c92c466a68ce51d6a38246e8896516222fc47a58ef119ce3d3c7a68ce51d822b6c2a88e609e9b12047a64d839e6a336467c857b1a9a38846d08d8319ca3ad47048be912ca3c347788ae119d637ac5ef84811e9a2d0c5e78d5d1f123c0467f8d751f5e24cc56e8dff05c233247bf4b4399b22b842978e211b4233e42bd8be9190e22ac5b68ad10d360d8469a8cc91f2e1a641708b431aea36a40e48faf17ba3ddc6e882eb197a2fcc7344d83991e339475a8e0917aa2e9c5f48c5707fe22e46ba8d07145228f45e48b81137a25947788db69d8b31745f48c611a4e092c6ba8cff145228f478084cb1aed2f8e5f18fda96173b0c5858ec499ab382475a8cd519ca3dd44f28d830f2229aa66accd519e60ee45f489d71ea628447ae8c731402280c72e4a0191ea402a501ca6b13ca21846c14f5d99aa33cc1dc8f5d19aa33cc1dc8be913ae3d4c6708b2518de29ac50889e51b06280c500896514c22d8c6ba4f5d9eba2e9c62e4f5d99aa33cc1dc8be9142227147ae8d7514d6335467983b917d2275c7a98a1113ca360c4b28a6096c73c043778a6c94c32e247a58a371dad33567168e08942330cc5084e2d99f215ec6a68ce51d6928466438a6b13ca360c70489d7173628446308e2d19e60ee45f48f531692292475a8ce119ca35346d7857b064633546438be91ea629246308a6116c61f7c7fc89ab135a2a247a58a3699ab270c63781c908ee04046ba8d8f050233540fb4e2d9c123ad46728d4d19f215ea508cc8714d627946c18fa310c23972535c9e51b0638244eb8a6b1d6a28441dc8be91ea62d2467f82451b5638b45f489d71ea636ac1228b4919ca27544e2892d16963f8c5dc8bb5175e259471e8f891da23b3c7c88d75138628841b0852b135a36bc52d8f9a9c5b321c50d8e2c9423382475a8ce51a9a15ec6798cf89c5b3b3c7668bb1175e03ec4e180b91c5a284471f4a6b9c1229ac7ba8d4d0af633e46798b7f077129ae6728eb49b47388476b4a4b94963392606cd2917d2373c34c84ff198a326c69e4c039646385a66cccd9191d292e5258d4c992338d46a584b71d5135ee5228bdf0c3a38fa567ca411aed323e4b28c8e9b532d246ba8da919fd2fbe5f78b21159d34ce4e18ea895c32fa47a94c979ce63aa464b8eb09c433c146468a5b19d22fa469e8e2116d92dfe6468c0b1e0a296c6748be91a7a3dfc710cc830d3633241708c48991b31745f48c8d135a3c347a98ce11c422dfc6ae8f051dae34a46078ce915c210646998d7b1bfe313c79a8c6f0a9632046288c33013233fc1f78a6e96ff2fa464689ad1e1a3d4c6708b4916fe341c6a6857b19f233cc7828c91177a303c6018c0d1e4636bc785877d17b60f7c6f08da314d61c344e18c6f1a02290c4b98b8d1e8e2cb25c6ccff1a2e2e340f885171bf532467828c8d163e26b46488c4f1a663c8c1ef85ef1e16231467f4c919e0a2dfc6468d071a9a15ec58f8be9135a3c347a98e210832321c51d8ce112ca33a45708c911e0a2dfc6468d07163e2fa44d68f0d1ea6388420c8ce1169233a4570877d17b635f44b28bc717a636bc78586611fe609542a6800d0d1a264c74b8f8118d22d9469c8e4e9afb378453589c318de25cc6be87a719fd32467918d291af637fc79a8c6f05c2))) (q (q (ReplayFast.packedGroup 6 0x2b947aa8d1119063dfc7de8c6f0d3634d46648c99001a0b847638c491a3a28f47e58c0318be3a846128d089807321c54a84d118053f2e6798cf90af6339c53f8a2b14da197c75488c51f9536965938b2b1f7935860948db69cb333cc4ec8b6b19aa33e42bd8ce714fe15446db4aab99aa2aac4ec8b6b04f2394c0948db69ca733cc67c857b1ca63962555ccf313b22dac5698c0f19aa33e42bd8a7719ce29fc2a88db69ca735346724e3799c22cac71b8c6e9fef30847fb4f55968a345252ecd1514ba2d027e5ccf319f215ec6738fcb1ea9276667989d896d72dac679ccf318bf317c1dc4c25984a394a718c68d181e38c46b08aaa9ecf2d347ba8fa297d3110c5f44ee582ee3b925f4c3d516e5393e3558db69e8b074c7684a779f2e1a3453b4bdf97be3d12632cd3b151631947274f7591ea2dca6d7cdaf1ee932ae6558cd893a7274c5f483b919e633e24e9c57b1a9927664ec8cf90af527664ec8d4d19c927664ec89d31ecd335666a8da496d737dc5b54f01948216746bb4c5f97d2317c7808d751b460fbc67f8ef11b3a2cf2778cbe91e0235d47788d291e453bc67788d4d0af633e462f8da303aa2d446238be91e0235d47008be91e0235d458f8cc50ace152c68b8ef11a9a15ec67c8c5f1b4607545a883ef19fe2fa47968e1d10b23e643588ed69c0338040618d3c9a2f317c6d18ef11a9a15ec67c8d1718ba0af47504da39de2368c6468f751a9a15ec67c8c5f13ba2d245708a4713863ba47ce89dd1e46291c6758c1d1dd22d244e18ae117d23c046ba8d29167a317c6ae8ef11b4632347ba8d4d0af633e46798a8309fe179477a4a839fee17945418ee70a963a3c69b8c5d1a7a06647558bf716a2313c44a87451a02371c7f58231055a055c7988ee11c813e7668b88db0a3612147ce8b5314de37044fa89cf048a29f40708ecb1466282450384fd19ee26fc4f14a4795c2317c5238ef11a9a15ec67c8ae118be402468b89dd14be26ac5f48f011aea3c8c6948b3d1aba1ac469e893317ba331c6b54a4799fe35ec62e4ae193ba317c5708ef11b4632347ba8dab1dd2297c5238a6514c626ac5708ef11b4632347ba8dab19fe2fa47808d751e4634a459e8c5f1aba2d246a6857b18ba34fc4998d6b05c2217c67a8bdd189e3f6a774ccff13ba2d246758c5d1a7e28ec7918c1d17d23c046ba8d29167a317c6ae87a71dd2110474d8a371cda2b1c74a8cc51d323aac6b58b17161a1e345498aae9e47317c7918abd18b92cf65708be91e0235d462f8b3d1e462af462e49dd93ae277455089e113be368c6db8f0d090226b2780cc8f1de2368c6468f7518be3c0452086ef1f1a29b46bb81c913862d247888f0d179226b26d1cef11a9a15ec67c8c5f17d2317469e8da3148a3dd468f8c5f1dae2fa469e8add1a4e309c62f8ed715ba304c5f48d3d199230a45854c2785c2309c64d869a9a3f35d478086ef1f9e28a468b8d7718b6318473980f319fe347c7914c2791722db258dcb1b184e01ac75e89f69de333947868b491a7e323c6728eb51c12259477889d51b6e346466c8c5f1a2606645228ce51e1a35745a4896513a238845f48bed182622e463a8eef18ea27446098ce51d6a38244b28ef113aa36dc62f8f0d1aba2b8456e8b3d181a30742a88f351cc218b47fe4eef9aea3c047e78eef179e2efc67589c318322d8c50a8a291efe1a6c69a8a8b1a761a646ef8da11a2e3e5c7b9845f1532321268cc4811a0d31d66728eb51c12259477889d51b6e274463a8cd91a32313c62f8d13033233947868ae112ca274471083ef138a33644e88ce518be313c4ed8f0b009e0fbc68c8c131e1a2b847108c331e6636846c18dab18a227d24e2cb73138a24b47a1824513d62f8a7a1ccd91e862da468b8dab1b4131d667f82eb02523c2a5f1cda117c6345a799ccf31a2e34042428f3293b73ad470489651de227540948db69a33339475a8e0912ca3bc44ea8db713a204c40948f0a93a3317c7918abd18b9396675a8b5d1cb639644e88f411a3127564ea89db1ecd317e5f48c5d18be35d463a8ce519da33646478c7519ca321c5f48c5f1aea31747e78f01147a3c1469e8f0d15c236a46708faf174e2c9463789b91b42345c68f8a371a0e12045f24ba7991e31d46728c5d1e1a2b846438be918be36a47d789651de23ad47048d75143e3f3c51e8d3d174e3cd46758bd7137a36dc2408d071172304c68f8d17168533b67868cec98eb2fa462f8d751e02317451e8f051a7a321c7ba8c751e463ecc45c89a918be3c147ba8c8717d235d462e8a3d1e0231d47918d2d1a9a15ec6908e7319fe26e40e489c316923f3c67c8d171a7a3ecc45c89fd1e5a13fc4f48f929a43317c7828f7517d2317469e8c871aea28f47808c751e463ecc45c89fd1a5a3f3c6a6857b19f2345c50f8d211aee302426589a919fe3cb427f89f098eb287c5e680f31d9605dc63a4fb398ba2fa462f8d751f9e35342bd8cf91a2e3c147ba8c8718423ecc62f8f051eea2fa469e8cc916da320476289a899032fa462e8d3d19922db462f8d751f9e35342bd8cf91a2e3c147ba8f01190226a27d9c0051a5a3ecc6a6857b17d234f45e28cc31b5e33fa7d9cf3516463eca6d7cf071b5d34b66438be918be35d450f8f0118ba28f46308ec51aee3cd426582b519fd26a65f48c5f135235d2640cc2117d2) (ReplayFast.packedGroup 6 0x304c5b28c61190e286c67c857b1a9a33945f48b871d9a2dcc45889c1130e34ba5b2cb6514fd30166a68ce519b230145b28a7f17d22e1c7678ecd16e6042407d89c11b1a3c6c5348f2a96cb2a546308c871eee286c5688bed19f215ec6a68cd919ca098c7b38e531b2a1a6c1b08d7919c630cc7668c3b1a7239345468b651ac62cec72b8c19166a390a520ca410dde35da691cd1d1c6e2d1a761ca4118ae1bbc6bb4e359a3a1b7c3ab8e56971f2aac67c896519563dfc6c48b8f1c6a3b0c67c8aab195636246918e371fee315c45c81cb168e33845148a410dde35dc5368ace9fef33e42bd8d231a9a339471b8adb155632ac6c48ff719f215ec71b8c131ce631dc66c8bc118662db27fbcc1f1a6a332463b869905c2336452a8eb11fee33540948db69fef394c7fb85b91a123aa46d58c331d3d3b0e5a28da51d86315c5098f5e9d872d147bf8adb1d9234747618cc905c22952761cd1d1efe2b6c5f68a9514aa2c7c1708ec317ea39fc6148b829d872b6c6148ec29c6b2e3c67c8aab12ca32ac6c48f7f190e38d471b8b451c5222e40e58b7b0d3630cc6dd8b469c5333e42bd8c871c5233646198b9a9c6b2e3c67c8aab12ca32ac6c48f7f0af638d467c8cab1b123dfc78a8ce513a6306c6d78c869e2b3dfc78a8c571172072c6888d1d18663b9278acc871efe2b6c67c857b1e2a3dfc54a8c8715b630ac5938beb1ca63ca434d8d351f2e1a6466e8ff70b7234247e78b40964f3dfc6098c8717da33e42bd8b9b19b238a47cd8b1916262c9c5958f270d3639446578eeb170e3e8c7cb8bfb200e2dca78acd1d14aa0b846648f291e2a394c5f58b9a9e2b3e6c78a8b7c9c6b35346d28ce51c6a284c68e8c33147d38d667c857b1a9a339471a8c8715b62aac6558d8917622e6c51f8cd91a3a3e6c6548a5497072b6c66086f717053b2667c857b1a9a33945a28a2916ce394c61985b91d923cfc6338ab71eaa29ec5ef8f1a96cf28a45e58f7516ce275c7674e9f97823a7c7a2cf4516e5307e6098adb18523b0a63bcd350d320d846bc869b1826307c63b4b6d945233845b38acf1d9d39ce56d8c291d853dd64138f74959f07245d94d2399f22aac6558d891a46315c45c81cb1a2234743778f2714522b3a691caab1a4639cc67289d316da31e46884b6d93a62db46884e7395b639cc66482e118de39cc69a869906c239c4671869b1f2e2a546098adb17da33e46558d8918b628a467d8b19162a2bf45958f2715822fec6e78dd10eb6354413186dd18762b9c7658cdd17963cfc1758e5299f739cc63c8d1098df295468e4c799a6a31e2739ccd51e52394c0948db695cf3b345738e731ca616e479f4dbb99c2286c67c857b173636ec66c8c6f04c633ec6ca81c91f46394a5d8cc8717d6394c794869b1f2e33742dc8ea8947f321c50d8dbb1e36072451f8ecf170e2ec45b989ef1c7d3b967938c87143636ec7668ee519292fae5a68f74971f33544b28ce714fd36ee07d87df1d99339e2a88db6983f2b446098bed1f361a6c69a8699183d29fe66a8cf90af629fc6738dbb171d36be4e98e291a2236bc5b68f3f1a6a2faa714cad118262fb47cd869b06c234d46bc8699183e31de72a877318ee38a260fcf97183e2c846618c651832395a793c7df1e4d38a67148e569ebf347452086ef145229b46bb89d783923c6a793c1c919292aae5558f2713ae3d7c4b28f4095572aac66a84811b6d33ce6798e2c9ebf33cc5258f5e93ff33cc4ff4f2f99e63cba684cc5f1a112dae5b589d91aa931b64ec8c6c99f333cc67c4c8f9a0e323a793ccf31e4d353e62f8d4e9b6f2dac4ec8db699b332f466c4d8793b22dac6c34f7f99e6323c67c857b1a9a341a555cc8f19e633e42bd8aab1efe2aac4b28ad313ce403c0878d1495a7335456989d916d609e46b08e5295a72b4c6078a771cb13dfe6a68d071efe279c0878f549eff302c6d28b4518ae3d546888f7f19061a6c66482e11892043c68e4d878d5636da718cd1d1c6e2d1a572cbed181e2b4c53b8ae5183e2c84632869b16da38c2555cc8f19e62b4c4b28cd519f215ec55589e71a9a33946838bed1816361c6798c5f17da33546308cf90af617c4321900f0b1a2ccc75a8ce71e7e3df453f8d5b1172344473584cb190e32e46bd8c9500a6353c04d8c929ab7317c321900f0be2163479f8c0b17da31846ad859d1af63c0465c8c6b143e31bc0298d4f0136324c70f8d1119923dfa599d00f1a29361e5a28da51eaa34446c38cf319f215ec6a68ce51d6a2b4c572869b166632444f38a3d164a352c5ef8c87143e3a0a599cb331f79361e6148b0a9557323c6798ad312ca33e42bd8aab1c6a2d146c38d4d19ca341c5f68c0b14ee339c6d28c03142634747aa8a3d1a222c245838f83147a2b4c53b8e3515ca1a346ac8fcb18be28f46c38e3514560cac6bb8d9914da319c78d8c6f1d522f3c2618e25190e216435a8d4e9f9729fc7e58cf1179e2efc6a58b2318c93f2e6438a1f1d0606247544f839f0630cc6378fcb04f206247298ea918ce240453a84cb14f2371a599cb3516663192648ce3519223aa452f83e11f793cfe79f8ea915fa301a649ca9515a62b9456084b50e4e324a6adcd5b190d3df67be8bc3190d3ad65b589d91d6a3d042a681251cb6393c7304c0399e636944b28ad3181629dc67c857b1a9a33946c38b451c6a)) (q (ReplayFast.packedGroup 6 0x2ac469d4cf3969a2b547b28bc918c233cc7048db71702315c69d8d1d07f63dfa5a6cb4d190e3d945e48c61134a2a8c5598d4f16d63dfa6a7cd4f1ca63dac6058c96969b3d945a68fe11ca626941718c8e9ecb25947b24e5392ca394a4d2c9ff134929fe53f8f2e9a7734ec52a4bc99e5e2f2451089f29fc32f247f08f2e956728845594f6b9a763daa5a6cb4d1e5d2a8e2218f2e97033dfc5108bc917012a962058c8e9a7734ec2a549a592ca2a944d24d3b92ca34ec6474a219efe28847974bc99efe2f247974f7f9efe25945518e5319f215ec6a68ce513b53d964f28f6495470b8c6474f7f92ca3dfc55289e51546269467989ff1c12361c5ae4aa3954a2a8c4f28f2f191e33e42bd8ad11a761a6c4d28cf31a9a38246728f0916e63f4c66c826318522dd27b2ccf91eca2dca4ffcaa313fe31b42bd8fbb1c11302e4948c8e992f325c797cc8f12ca3cbc30d8c0b1e2e231c72e4f1792ca36dc729886318152dae38b886316d5302e4b28f7f1e5e323c6058d3b0d362b4478b8c2916153c5e5518aa5191e3c5c7488e0f17e2305c58c8e19147636946478c0b1f02003451389771c3a16345724da59b4a3b1c57c8c610dde247465c8a5d1a213b1e6478ad1181634ec34d8f81001a3b1c61483f71b3d297652e85ef173a366c5398ce09e5f323c7978c9c9e2f2a8c5528c8f190e2b4469d869b1d22383c5f88c0b1e2e305c6148b0a9b4b36945a28d109e2f323c69d869b0b4a30a478b4c17991e305c54b8ad917de385c5898e1893cb27946474aa39546323a60bcc17191d2a965528c8f991e33542408db6991f323c5558cab187a2f34630844d003e05e453f8f3f192a344450988ab15ba2c7c6148cc0979b2f345558abd176530f66558aab187a2f345558abd176530f60798a7f1a392ece6558bb3190d323e67c857b1a9a323a5e6caab19562f3461e8c411eee321c6738adb12ca3b3c53f8c7b1c461a6c1b08d3519323e5c3e68103002637bc71b8b889bdf37bc6a28d4f18221ee46508c33151a3b446d88dd7189e07545a08b9d1b8e29f46704d4592ca33e42bd8d4d19ca3512620ccf90af635346474e2395563b3c53f8c7b1c6e25946738adb1c4633e42bd8d4d19ca276a711ce5318221ee47118c4106722bfa63dcf7712ca339c63d8ec314523ac466b8af71c613b0e67c857b1a9a33947618ecd1822394a63dcecf1eee25946738c8718f628a47588cd715ee38c263dccf90af635346728aab179a31ec4f98ec316e6394c5ec8d9519c2098c2958cd89d9f25946738aab1d9e11346158f3e9d9f3ddc4b28ce7190e30f467c857b1a9a33947678d1d180e3cfc7da869b06c234d464c8f970f9a040c0098cdd1bde353c2968d4518221ee46508a8d1b62375c6278dc716d20a9c4968b729f6b3ddc6438aab180e3cfc67389651d9e34745e68fb519f215ec6a68ce515b63e6c66c8f751ca61ee45098e22985733e42bd8d4d19ca30ac66a81291b6d35164ed8e529eeb3dd46a28f44980f339c7678d1d15b6301c66482e11b1e3ed46648b1f1122387a603cfb51eee339c4b28ecf1a3a33e42bd8d4d19ca321c7cd8cd9180e2b6c19c8f291ca63dd474f8d091636346c48188911c39301e6038cd69d9f2aac5e68a2918663b3a53fc01f02f23382673ccd512ca339c53f4b8997122c7a615cc2b1ca52c6e19c8b1a985730ac4d34f779eee2b6c5558f8514363184079844d003e338464a8d1d1e7e2c7c7cd8cf90af633646198b9a9f37284c7cd4a1b94362aac5e68c331d9d3dde66a89651eee29fa58fc7a7163e1a6c66482e113f227dc7028b071ca92ece50d8aab179a30cc7674ce19766338257ccaf915ee2d1c6ab8d149957259467c8cab1b1233545c78a7f1b6e04a413c8e529eef15446db4b8f99aa339a620c8ab18812aae66a8aab090236da555caab171e25947bf8f771d6e33e46558d8918c2290467c857b1a9a339456d8bed195636246308c13152a31847b38b871ca52a5654a8c1f0d360d8469a8cc9193235e467187cd05d2004c7668a29151e394c3dc85b91782098c6028b3f1c9a2a6c54e8dd710f23792726ce4d151a36b4650888b18fe30645454bc195b6304c67c8cab1b12307c34d8cc906c235e46718c611d9a28a45478e530f7230cc64c80130b7234d417487cd0af635346728bed19b22f0474f8ed11a1230ec610813117ce3bcc6eb8e03158639345468ca101022cec63f4a41968a36945208ec91a3a2dec66482e1166234425bdcb451b4a29045bd8da5168a33e42bd8d4d19ca2f2c7ba8b671da234745098f9b19b2074c2958b7320163c6a75bccd512ca339c53f4b7b9e52394a520cc57142634745148a40951f304c67c857b1a9a33946308bcb1eea3b4461d8a8f179633e42bd8d4d19ca3dd476882631156336474f81d30a5634245b9900b192a2dec75b8e54951f2a3c7268a991a72380c66c81d30a562dcc8058c9518e638d2766c36119c635e434d8cf90af62b6c6198ecf1d9a2f0461d8cd904c63012761cbcb1eea3b3a60fccf90af635346728c1f011622e44ed8e531b2a098c66c8bc11d8628a46914ec38116318476189f31d9e34747588b73048a3ebc7544b87943630cc2dc8ecf1d9a2e1c5d780fb16e632ec5a58d32980b34e45478e4c9eef33e45558965195636247bf8b8f18c215ec6438a1b1eee301467c8cab1b12) (ReplayFast.packedGroup 1 0x1eca2f246308b4d15aa33cc53f8dab1e5d29fe53f8b45192e2a945a64c97992e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002100040080060000000000000440000002040400000400000210 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002100040080060000000000000440000002040400000400000210 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [4,9,34,58,66,73,102,106,161,162,175,186,200,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b36,b51,b53,b80,b81,b87,b93,b100,b102,b121]) rfl
