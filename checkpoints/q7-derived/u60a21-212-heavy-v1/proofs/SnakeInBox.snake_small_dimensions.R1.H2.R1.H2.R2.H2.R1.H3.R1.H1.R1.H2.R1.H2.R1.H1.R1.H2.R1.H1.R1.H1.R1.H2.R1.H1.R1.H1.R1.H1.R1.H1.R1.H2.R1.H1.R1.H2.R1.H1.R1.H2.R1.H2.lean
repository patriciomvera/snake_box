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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 50064736314)) (leaf 53331750395977)) (.fork (leaf 1267728283084220674326203465856) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 643)) (leaf 42336097181701)) (.fork (leaf 130303739076653) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 673482905652448238364382052364)) (leaf 639)) (.fork (leaf 99515801968661) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140204577906811)) (leaf 41877512257)) (.fork (leaf 138003407855771) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1084509830141125496230477217846)) (leaf 58384717)) (.fork (leaf 469013799703) (leaf 4555183))) (.fork (.fork (.fork (leaf 4227393) (leaf 1228113899115955198962762645616)) (leaf 4440493)) (.fork (leaf 53959077) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1247920940039705221737177874552)) (leaf 141304224555201)) (.fork (leaf 443643552467) (leaf 4227453))) (.fork (.fork (leaf 4506083) (leaf 4538755)) (.fork (leaf 86322065793051) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 45099130993)) (leaf 40134925950981)) (.fork (leaf 58384665) (leaf 4440451))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4309347)) (leaf 911196409186092209084383756336)) (.fork (leaf 138004481728715) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123708011454617)) (leaf 130304007577645)) (.fork (leaf 14844279480323) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 62128917192781)) (.fork (leaf 52883652708) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70926084087889)) (leaf 56171187)) (.fork (leaf 4276505) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 106115288703129)) (leaf 139104127393965)) (.fork (leaf 935920755438411884356153589818) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1064700371882249584611597336622)) (leaf 55958169)) (.fork (leaf 22541129293829) (leaf 5014111))) (.fork (.fork (leaf 4424109) (leaf 53002939)) (.fork (leaf 4571527) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 35736342749209)) (leaf 4407703)) (.fork (leaf 876496006111077417330701516834) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 53332555702301)) (leaf 139105067163771)) (.fork (leaf 631) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 96211495673871)) (leaf 4456961)) (.fork (leaf 1049843277800734667185862017064) (leaf 451160662759))) (.fork (.fork (leaf 99513654485029) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 67626072694811)) (leaf 139103322218701)) (.fork (leaf 42686259806) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4325757) (leaf 931005867666333557036501762104)) (leaf 53582199)) (.fork (leaf 88521223397517) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 23641312026627)) (leaf 931005867666333555936184696888)) (.fork (leaf 66527500738601) (leaf 53188935))) (.fork (.fork (leaf 70926889525313) (leaf 1247920940039705221737177612408)) (.fork (leaf 138004481663099) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1257824460501553204927940493436)) (leaf 464718308107)) (.fork (leaf 453979579121) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 58384705)) (leaf 871577492225609516479488393296)) (.fork (leaf 96218744217647) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 112706183602251)) (leaf 454248047345)) (.fork (leaf 141304358969569) (leaf 463107498759))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 85221614641283)) (.fork (leaf 68727329169461) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 130306155323469)) (leaf 136905775440087)) (.fork (leaf 106113677861009) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 585)) (leaf 4301323)) (.fork (leaf 95111849844781) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46173003905)) (leaf 103915996995637)) (.fork (leaf 120406926319643) (leaf 141304358985967))) (.fork (.fork (leaf 140202833862871) (leaf 4456919)) (.fork (leaf 141304358772929) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53332690001999)) (leaf 127008023044231)) (.fork (leaf 130307497500845) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 69827109511223)) (leaf 4456953)) (.fork (leaf 4424133) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53331750395921)) (leaf 4530727)) (.fork (leaf 127008828317795) (leaf 4243813))) (.fork (.fork (leaf 94018647187587) (leaf 4391281)) (.fork (leaf 4432411) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1138976170440675999679115264076)) (leaf 124808194449539)) (.fork (leaf 4210971) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 132507057823917)) (leaf 455590388467)) (.fork (leaf 99517816021045) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 97318390292525)) (leaf 4473241)) (.fork (leaf 4235779) (leaf 55417431))) (.fork (.fork (leaf 109411004637315) (leaf 57731139264581)) (.fork (leaf 54532587) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 140204444672215)) (leaf 99509627953173)) (.fork (leaf 4243837) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42817151055) (leaf 54843921)) (leaf 85218258313243)) (.fork (leaf 62127843385361) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 141303956119769)) (leaf 121510330736837)) (.fork (leaf 53330676293663) (leaf 136904298930389))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 141304358985919)) (.fork (leaf 635) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 454113813233)) (leaf 87420906365063)) (.fork (leaf 53795217) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53975463)) (leaf 792339655980340863884071403552)) (.fork (leaf 130) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 86322064891931)) (leaf 53942691)) (.fork (leaf 136904298930329) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 53017886822) (leaf 1064700371882245078263190896686)) (.fork (leaf 122606352326811) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4522495)) (leaf 4506061)) (.fork (leaf 732911281978543932467369525284) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4424189) (leaf 120406926254107)) (leaf 4555235)) (.fork (leaf 4506031) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4571575)) (leaf 4407743)) (.fork (leaf 95115071037453) (leaf 58384765))) (.fork (.fork (leaf 4538779) (leaf 56351433)) (.fork (leaf 473846227747) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 87421577420827)) (leaf 911196408632676376074215096368)) (.fork (leaf 4489679) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1262776220732490710621275799678)) (leaf 470758843163)) (.fork (leaf 46734143692805) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 35736342732825)) (leaf 105015105904687)) (.fork (leaf 439213826761) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 44964896879) (leaf 452771472107)) (.fork (leaf 24740152582149) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 66528037642341)) (leaf 54876693)) (.fork (leaf 92918464454791) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 135805726941411)) (leaf 140204444672231)) (.fork (leaf 132506789388457) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 46734412161093)) (leaf 67627683438675)) (.fork (leaf 57729796874249) (leaf 4260217))) (.fork (.fork (leaf 4571585) (leaf 472369652513)) (.fork (leaf 1267728283084202655529647472768) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 62126769446957)) (leaf 69827243532351)) (.fork (leaf 1168683104938148213610415063128) (leaf 57826173))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4489665)) (leaf 4268551)) (.fork (leaf 4473315) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4555261)) (leaf 4571547)) (.fork (leaf 129207986053219) (leaf 4473271))) (.fork (.fork (leaf 88521357598865) (leaf 460288582399)) (.fork (leaf 5014110) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 85222151577731)) (leaf 58186665)) (.fork (leaf 703197093815532109814848192524) (leaf 4522493))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 53762445)) (leaf 95111044505643)) (.fork (leaf 1158785629363652716749034520660) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 445120127705)) (leaf 439079592649)) (.fork (leaf 64328477483107) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4571543) (leaf 4555257)) (leaf 435857973953)) (.fork (leaf 105015105871919) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 140202833862863)) (leaf 4440531)) (.fork (leaf 141304224751841) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 54696447) (leaf 99517815234611)) (leaf 69827243728959)) (.fork (leaf 1030033819615609698666218127392) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 58384737)) (leaf 4342043)) (.fork (leaf 136905775308983) (leaf 4440549))) (.fork (.fork (leaf 134702591025205) (leaf 132507191861423)) (.fork (leaf 792339658304644129070137081888) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 443375084243)) (leaf 68725718556749)) (.fork (leaf 1252872095844639916863203786938) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4374849)) (leaf 53332287332425)) (.fork (leaf 132505178595533) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 577)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53332689936415) (leaf 97318524526737))) (.fork (.fork (leaf 4374827) (leaf 96218610196615)) (.fork (leaf 100615985488007) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4440571)) (leaf 45501833335)) (.fork (leaf 4522423) (leaf 4407751))) (.fork (.fork (.fork (leaf 4407727) (leaf 657)) (leaf 463241732871)) (.fork (leaf 4424105) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 141304358904033)) (leaf 653)) (.fork (leaf 53332555767837) (leaf 4456911))) (.fork (.fork (leaf 4440533) (leaf 88521357615255)) (.fork (leaf 114912724033613) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 112705378295821)) (leaf 53778831)) (.fork (leaf 4489697) (leaf 4424141))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4465183)) (leaf 4325755)) (.fork (leaf 68727597867061) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1124114240803434059977488121926)) (leaf 120407194820635)) (.fork (leaf 44) (leaf 4522489))) (.fork (.fork (leaf 4440523) (leaf 812149115899509319876720771140)) (.fork (leaf 35738356211759) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243741)) (leaf 52822711)) (.fork (leaf 113811198697607) (leaf 54483429))) (.fork (.fork (.fork (leaf 4588005) (leaf 7129)) (leaf 4456945)) (.fork (leaf 4424129) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 5021876)) (leaf 4407799)) (.fork (leaf 1005271995260933923337441165334) (leaf 4334095))) (.fork (.fork (leaf 136901614280873) (leaf 742796666782183246296282071052)) (.fork (leaf 4424165) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4522453)) (leaf 4391267)) (.fork (leaf 4571573) (leaf 4440517))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1158785629363652716749034913876)) (leaf 69823350956087)) (.fork (leaf 70927023611969) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 56875785)) (leaf 629)) (.fork (leaf 4407767) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 136905641074869)) (.fork (leaf 57449295) (leaf 4260145))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 469148033815)) (leaf 4440573)) (.fork (leaf 40133852274697) (leaf 4260175))) (.fork (.fork (.fork (leaf 4587983) (leaf 109410601984131)) (leaf 4407803)) (.fork (leaf 4358501) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58039191)) (leaf 4596271)) (.fork (leaf 29138736029701) (leaf 54628696190))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 62129722466349)) (.fork (leaf 68726792233005) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 139103322218709)) (leaf 54494462076)) (.fork (leaf 56548065) (leaf 55777923))) (.fork (.fork (.fork (leaf 673) (leaf 57629541)) (leaf 250)) (.fork (leaf 128108608643271) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 58219437)) (leaf 106114751766673)) (.fork (leaf 137997233119323) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 139104664330421) (leaf 1064700371882249584611865968782)) (.fork (leaf 85214231748619) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 123705863954585)) (leaf 134702322458677)) (.fork (leaf 106115691372719) (leaf 4571545))) (.fork (.fork (.fork (leaf 4374829) (leaf 56515293)) (leaf 5218380)) (.fork (leaf 101716972740661) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68727732084829)) (leaf 140200686117039)) (.fork (leaf 96214716899371) (leaf 41743278143))) (.fork (.fork (leaf 4407791) (leaf 55024167)) (.fork (leaf 72019286728707) (leaf 7147429601283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 57990033)) (leaf 132507192058031)) (.fork (leaf 47834058006599) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 137997098901595)) (leaf 26939175854089)) (.fork (leaf 58399683) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 34636696870927)) (leaf 131407277777123)) (.fork (leaf 57105189) (leaf 62129856700463))) (.fork (.fork (leaf 122) (leaf 55827081)) (.fork (leaf 123710025162959) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 625)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4587981) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4325659) (leaf 44535120011273)) (leaf 54680061)) (.fork (leaf 841863304062539150880236142612) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 106115557138605)) (leaf 134705544077493)) (.fork (leaf 4374813) (leaf 476665144109))) (.fork (.fork (leaf 55614063) (leaf 141304358969537)) (.fork (leaf 1064700371365736244199323451438) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 70926621089889)) (leaf 123705863938193)) (.fork (leaf 4276601) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4538837) (leaf 29139004465157)) (leaf 452368769771)) (.fork (leaf 76425118900227) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 85221748859011)) (leaf 4260161)) (.fork (leaf 50601672770) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 55530505183301) (leaf 54335955)) (.fork (leaf 4424149) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4538849)) (leaf 4588031)) (.fork (leaf 58203051) (leaf 478410187567))) (.fork (.fork (.fork (leaf 435992208065) (leaf 85218258296859)) (leaf 67626341195803)) (.fork (leaf 55073325) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 112707257475149)) (leaf 85214231765019)) (.fork (leaf 88521223381137) (leaf 120406925860891))) (.fork (.fork (leaf 44535523156041) (leaf 5021748)) (.fork (leaf 615) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 127008828350631)) (leaf 137997233119347)) (.fork (leaf 53330676293661) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 437468783299)) (leaf 473980461859)) (.fork (leaf 655) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4358443)) (leaf 469282267927)) (.fork (leaf 4325729) (leaf 95119232573485))) (.fork (.fork (leaf 49796268086) (leaf 38655893521)) (.fork (leaf 69826572574767) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53332287299657)) (leaf 4407783)) (.fork (leaf 4440475) (leaf 39192829977))) (.fork (.fork (.fork (leaf 476933612333) (leaf 55531042086981)) (leaf 55433817)) (.fork (leaf 101716973494325) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 66528037642313)) (leaf 30238650343447)) (.fork (leaf 137997098901619) (leaf 440556167885))) (.fork (.fork (leaf 132503030849709) (leaf 681)) (.fork (leaf 54303183) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4588003)) (leaf 99517413531813)) (.fork (leaf 107211712913411) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 66524279119897)) (leaf 55056939)) (.fork (leaf 4588027) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 123709622460577)) (leaf 35737953542169)) (.fork (leaf 141300197695649) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 841863304062557166928214392852)) (leaf 1178595087991454503742496538716)) (.fork (leaf 1223161534459014884902752075886) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66524279136309)) (leaf 98)) (.fork (leaf 1064685864255900868649226977326) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571567)) (leaf 4473301)) (.fork (leaf 4211023) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1049843277800703140339202981928)) (leaf 752720740753933180650568089616)) (.fork (leaf 1143928535577249675705230868558) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4538769) (leaf 52228882915351)) (.fork (leaf 56531679) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 35738356146207)) (leaf 4407731)) (.fork (leaf 130303739125805) (leaf 56711925))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 47380054034)) (leaf 112707257376845)) (.fork (leaf 105015642808479) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 40134926082057)) (leaf 4522491)) (.fork (leaf 1079557465668652625655670014100) (leaf 470624609051))) (.fork (.fork (leaf 450892194535) (leaf 1242968575382764907674482425974)) (.fork (leaf 807196751205662006868798095366) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 141303956299993)) (leaf 4260193)) (.fork (leaf 132506789404841) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 57285435) (leaf 871577492225609516479219892256)) (leaf 87421577486363)) (.fork (leaf 4497955) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287234073)) (leaf 101717107974313)) (.fork (leaf 132503030833297) (leaf 54319569))) (.fork (.fork (leaf 96210421899303) (leaf 4227441)) (.fork (leaf 35736342732817) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 911196409186092210183895384112)) (leaf 645)) (.fork (leaf 792339658304644129070137147440) (leaf 53746059))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 99509896421429)) (leaf 95115071070253)) (.fork (leaf 437334549187) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 70927023808609)) (leaf 955748349207967563039883952259)) (.fork (leaf 58384725) (leaf 139105066262651))) (.fork (.fork (leaf 4571523) (leaf 4243739)) (.fork (leaf 665) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 107212249784323)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 133))) (.fork (.fork (.fork (leaf 51809779796) (leaf 127005338427527)) (leaf 1138976170883411369896696709196)) (.fork (leaf 56908557) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4440501)) (leaf 62128917192777)) (.fork (leaf 53823291506) (leaf 53328528777233))) (.fork (.fork (leaf 136905372803241) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 61027123585067)) (leaf 46732801122309)) (.fork (leaf 42334217707533) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4506097) (leaf 141304224768237)) (leaf 671)) (.fork (leaf 53332287348809) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4522395)) (leaf 135802505322675)) (.fork (leaf 35737416622125) (leaf 4342033))) (.fork (.fork (leaf 95111044505613) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 67627817787491)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 442032743119))) (.fork (.fork (.fork (leaf 54352341) (leaf 138003542139035)) (leaf 58384669)) (.fork (leaf 4243835) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 443777786579)) (leaf 99513654485013)) (.fork (leaf 464449839883) (leaf 66527500509225))) (.fork (.fork (leaf 53565813) (leaf 698225385127853240133640929290)) (.fork (leaf 35737416605737) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 40266702889)) (leaf 62129453998121)) (.fork (leaf 120407060602907) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 460020114175) (leaf 123705863938201)) (leaf 1049843277800734667185996464168)) (.fork (leaf 52212482138) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 127005338443943)) (leaf 123705863954577)) (.fork (leaf 4292907) (leaf 55530236715013))) (.fork (.fork (leaf 53926305) (leaf 57269049)) (.fork (leaf 70926889525345) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4489713)) (leaf 98416693764227)) (.fork (leaf 461496689413) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4489723) (leaf 87421711769627)) (leaf 1084509830362490931463398277174)) (.fork (leaf 583) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 97318389293101)) (leaf 461765157637)) (.fork (leaf 4489725) (leaf 24740957921293))) (.fork (.fork (leaf 112706183635021) (leaf 48185458718)) (.fork (leaf 141303956300021) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4489633)) (leaf 52229017165851)) (.fork (leaf 51407077454) (leaf 4358465))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 737863646672391243276268879882)) (leaf 56138415)) (.fork (leaf 100617059360903) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4563499)) (leaf 51944013910)) (.fork (leaf 911196409186092210184164016208) (leaf 51129237069837))) (.fork (.fork (leaf 58384741) (leaf 70927023808625)) (.fork (leaf 35737953558581) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 42334217674757)) (leaf 443509318355)) (.fork (leaf 55528894341157) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 473711993635)) (leaf 4522465)) (.fork (leaf 4555177) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 68726792429613)) (leaf 53332689952847)) (.fork (leaf 4432411) (leaf 125906229502117))) (.fork (.fork (leaf 135805190037703) (leaf 66526963769417)) (.fork (leaf 39033266823171) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1163730740281207899548793618518)) (leaf 827006209981051255601953816590)) (.fork (leaf 123709085573265) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 464584073995)) (leaf 4571537)) (.fork (leaf 141303956250817) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 649)) (leaf 46843117578)) (.fork (leaf 70926889607261) (leaf 70925010083873))) (.fork (.fork (leaf 48453926946) (leaf 5218911)) (.fork (leaf 1059748007188411278803332268172) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 46574649350)) (leaf 57088803)) (.fork (leaf 100617059377319) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 42145980485) (leaf 70926889590881)) (leaf 106114751766697)) (.fork (leaf 123709085196433) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4260209)) (leaf 70927023743073)) (.fork (leaf 4588017) (leaf 141304224751857))) (.fork (.fork (leaf 35738356211743) (leaf 69825498701855)) (.fork (leaf 4522421) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53286355050)) (leaf 4210987)) (.fork (leaf 53205321) (leaf 53401953))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 118207768879239)) (leaf 4456865)) (.fork (leaf 136901614297269) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 55040553)) (leaf 822024830477183337389646970892)) (.fork (leaf 56187573) (leaf 58384657))) (.fork (.fork (leaf 4391269) (leaf 68725718491165)) (.fork (leaf 80823433846787) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 136903762043093)) (leaf 62129454227497)) (.fork (leaf 140203907735727) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4276581)) (leaf 4506085)) (.fork (leaf 4506001) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 135804250415303)) (leaf 56892171)) (.fork (leaf 123709085556881) (leaf 43354087511))) (.fork (.fork (leaf 57465681) (leaf 4342113)) (.fork (leaf 96217938911367) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 134702859460661)) (leaf 141304358985975)) (.fork (leaf 817101480593356629586108497930) (leaf 4235779))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440525)) (leaf 4391251)) (.fork (leaf 70927023825015) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4538831)) (leaf 1138976170883411369896697167948)) (.fork (leaf 48051224604) (leaf 4456897))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4473257)) (leaf 121510062301261)) (.fork (leaf 48934106505241) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 438945358537)) (leaf 70926889607285)) (.fork (leaf 62125695672361) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 58384681) (leaf 51129505521691)) (leaf 135805190037671)) (.fork (leaf 473577759523) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 72018481422339)) (leaf 138004616012003)) (.fork (leaf 58022805) (leaf 4440469))) (.fork (.fork (leaf 138003407790235) (leaf 4489627)) (.fork (leaf 4424161) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1143928535577249675704961974350)) (leaf 569)) (.fork (leaf 4292909) (leaf 4276579))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 125909316690019)) (leaf 70926889394241)) (.fork (leaf 931005867408065628105368862776) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 99509359386645)) (leaf 4358525)) (.fork (leaf 53008689) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 4424185) (leaf 476799378221)) (.fork (leaf 455456154355) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4358445)) (leaf 69823350956063)) (.fork (leaf 647) (leaf 55990941))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 33538661785629)) (leaf 125909315919971)) (.fork (leaf 58384761) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 62125695688749)) (leaf 111610833232003)) (.fork (leaf 4522497) (leaf 62127843418185))) (.fork (.fork (leaf 69827243728991) (leaf 467805692693)) (.fork (leaf 4309361) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 57072417)) (leaf 29140078370853)) (.fork (leaf 54663675) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4522401) (leaf 140203907735783)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 136904835915945)) (leaf 45631544647683)) (.fork (leaf 140204578660475) (leaf 4456873))) (.fork (.fork (leaf 140203773452463) (leaf 123709622067353)) (.fork (leaf 141302345244833) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4211019)) (leaf 35736342749201)) (.fork (leaf 444985893593) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 55450203) (leaf 53332287348761)) (leaf 106113677910169)) (.fork (leaf 48856629288) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 121510330736797)) (leaf 58383297)) (.fork (leaf 641) (leaf 57252663))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 117110136316053)) (.fork (leaf 55401045) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 69827243663455)) (leaf 129208120270947)) (.fork (leaf 623) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 470893077275) (leaf 70927023824991)) (leaf 53331750412365)) (.fork (leaf 85214097530891) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 64328745918563)) (leaf 53330676293649)) (.fork (leaf 68727060930605) (leaf 4456929))) (.fork (.fork (leaf 4292987) (leaf 123705863905425)) (.fork (leaf 106114751783085) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 141304224686305)) (leaf 4587989)) (.fork (leaf 68725718556701) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 56924943)) (leaf 4309293)) (.fork (leaf 55530505150469) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4268551)) (leaf 52231030431771)) (.fork (leaf 4325697) (leaf 55810695))) (.fork (.fork (leaf 4424177) (leaf 57730333745161)) (.fork (leaf 139100905971885) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 109411541508227)) (leaf 136905372803303)) (.fork (leaf 1104319288916514748262704726078) (leaf 43085619283))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 22541666164741)) (leaf 841863303177095435342177665044)) (.fork (leaf 95117218521101) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53332287348821)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 4424081))) (.fork (.fork (leaf 123708011454609) (leaf 141304224751809)) (.fork (leaf 101716973658265) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 97318390276241)) (leaf 40669405231)) (.fork (leaf 124802288099427) (leaf 56498907))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 54499815)) (leaf 31339772813337)) (.fork (leaf 4522457) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 117110136348821)) (leaf 445254361817)) (.fork (leaf 693292364427837485998026178580) (leaf 84122371432583))) (.fork (.fork (leaf 57056031) (leaf 4309291)) (.fork (leaf 103915460059181) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4489645)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4473317) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 53598585) (leaf 836910939368709853920291733522)) (leaf 136901614280857)) (.fork (leaf 11545476112387) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4407755)) (leaf 87421443301511)) (.fork (leaf 66526426865689) (leaf 139104127590573))) (.fork (.fork (leaf 4571561) (leaf 43488321625)) (.fork (leaf 437603017411) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 92919001325703)) (leaf 53331750412361)) (.fork (leaf 136905641205941) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 56367819) (leaf 103916265447477)) (leaf 132505178595473)) (.fork (leaf 140204713140347) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4366867)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4342091) (leaf 96218744414351))) (.fork (.fork (leaf 42682916941) (leaf 26941189365777)) (.fork (leaf 66526426767385) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 56154801)) (leaf 57645927)) (.fork (leaf 136905775554777) (leaf 4555265))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4571583)) (leaf 123709890928845)) (.fork (leaf 4260169) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 139104664461493)) (leaf 58384685)) (.fork (leaf 99516339658901) (leaf 64328208916533))) (.fork (.fork (leaf 129207851573347) (leaf 4506063)) (.fork (leaf 69827243729007) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4325753)) (leaf 70926620958785)) (.fork (leaf 141304358985951) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 136904835899561)) (leaf 4227357)) (.fork (leaf 141303419248849) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 88521357615247)) (leaf 136905372803301)) (.fork (leaf 57613155) (leaf 56335047))) (.fork (.fork (leaf 4424097) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 55630449)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4358513) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 66528305913909)) (leaf 74225826193411)) (.fork (leaf 112711552868493) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 137996964618331)) (leaf 4456879)) (.fork (leaf 45636067449) (leaf 4243757))) (.fork (.fork (leaf 55531042021381) (leaf 99513654550581)) (.fork (leaf 132507057627309) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 461630923525)) (leaf 1084509830362490931464203714614)) (.fork (leaf 464852542219) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4456849)) (leaf 24740957888517)) (.fork (leaf 593) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4260167)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 29140078338053))) (.fork (.fork (leaf 67626206978075) (leaf 96217938927759)) (.fork (leaf 4407759) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ac14a4b7b967e1bfc14a49db93b62cfa5bccb3f05022d025bbc433167d2dd606e8b3e96e7247459f4b718c4a2cfa5b7c2f5167d2db63c78b3e96d71dcc14e4b6986c61322598cb31165a255401c853d058e0b4c12e817d0cba2cda5b2c753167e27fc4fd8b4296cf2b9441d862309f62d7c5718adf0ab2107c5b38b2d12aa2cc4571825d02fa2d7432e830b166e10c416983530a7a116c139813716c92d9e1638039073209cc169813714122d361d08b4d03d12d9625e81e896bf205c5718b5e96c7099c37d8acd15a2206a5b0c24103d12d7e43a81e896bb2cb44aa8a31145a09740be865d16692d6e4828b598aa224f25a2c58b0ab2107c504839905a52cee4c4898b10b6126c0438454937b2d545a989bd09d224142a887dd01822cec49e823b010e2d1424d89b3150a0a1a5a2c61309d224142a880c10fba2d124decb5316aa1f7427480c1136e26f45abc2871502172a5aac61316a707cc5a8c98d13162d4415386d10f560c4c11d8923010e297424d4b5188aa262442d8a5714b2126c49185e106261b425a7c2c70732107a5a6c4bd0e912d1e40b858b10ea1d245a34b4b8b9626cc1434b4982c6116c2f384bd168f0e8456d81e8968b172c59d8a8b127a126c11d8086968708f40324b4191aa2cf259fc5dd167b1b841fc4b3b967626cc4dd82871506248a59dc5cb15022a2414389b512452ce62068a290de92cde5158a2f166b103458886f496670b4c515883b16261032598c8f5165f2234596c95506592cae2d4850c9653097c2864b278de21432592c4070a192c8e01e850c964324cc2864b1f8c5e143258ec2250a192c6e28683d103592c66286829703592c5e286872903592c5628687fd03592c4e286851103592c46286836f03592c3e2b085d2961b08242e94b0b8d5e174a584c3bf0ba52c1e02e85d2960b25242e94b038e4e192c2864b018e4e0c842864aff8e4e1eec2864afd8e4e131c2864afb907a1c9a57cc5470e4d2bde0f5872695eb010c3934af392721c9a578c6370e4d2bbe186872695db1e8c3934aeb895a1c9a574c7330e4d2b9e346872695cb1c9c0cf844295c71c9c144844295c31c9c21b844295bf1c9c493844295bb1c9c17c844295b71c9c3ca844295b314340e380ea95af14341c080ea95ab143400c80ea95a714344b980ea95a31c9c3978368959f1c9c2248368959b1c9c078836895971c9c3ff8368959323b42e94ac785c6174a562c7850ba52b0e24685d2958304e42e94abf909e174a55ec55b0ba52aee0fe85d295731a942e94ab7876e174a55ac0510ba52ace1cd85d29563174c01d8294955f174c1808294955b174c25082949557174c0a482949553174c1118294954f174c35e8294954b174c1e782949547174c464829495430fa40754a9f811e03aa54ec8df01d52a6e2f280ea95331a0c0754a9786a203aa54ac7e901d52a4e21780ea952303ac48c87f8951f03ac17887f8951b03ac24a87f8951703ac42c87f8951303ac2b187f8950f03ac10587f8950b03ac1e087f8950703ac02f87f8950303ac4a587f894ff03ac39a836894fb03ac225836894f703ac079836894f303ac402836894ef19c42e94a75867e174a539c7db0ba529c61b484e701d529be1b4818901d529b61b4889d01d529ae1b485b101d529a6407836894cf07241b44a6592ea0da2531c68106d129861b488530001297e1b48203000129761b483bb0001296e1b48059000129661b486470001295e1b4831d0001295623c81ac94a7047c0d64a51906e06b2527c545035929360f381ac94970e7c0d64a49926e06b2523c6330359291618381ac948701dc0d64a41919a06b251fc29b035928f639681ac9477111c0d64a39835a26042864a37835a1a4c2864a3586c206b2519c1ad117e1432518c1ad051a1432517c1ad087a1432516c1ad125a1432515c1ad05fa1432514c1ad0f361432513c1ad0f5a110a512c1ad0972110a511c1ad02c2110a510c1ad10e6110a50fc3f50529287604d8294943723ac14a4a198bea0a5250bc2b7052928563aa8294942722dc2214a118b92110a507c2850885283622185670e4d282e10884429413110c1278726940f06b409d87f8940b06b442887f8940706b42ae87f8940306b40ff87f893ff259c14a49fd82d20a524fdc879052927e62c8829493ef091c14a49f587e60a524f9c8e7052927c62f7829493df0acc14a49ed852a01cc2e949eb852a232c2e949e98baa0a524f3c2950532174a4f2c2950a26174a4f1c2950366174a4f0c29506e2174a4efc2950a0a174a4eec29501ca174a4edc4170529276627b87f893af22b43fc49d58b861fe24e9c42b0ff1274606b87f8939f1aac3fc49cd928e1fe24e5c6490ff127263fc86dd01d5271e3fc809901d527163fc88e901d5270e2f987f893831fe408380ea937f1fe429480ea937b1fe41c680ea93771fe401280ea93731fe44ae80ea936f1fe419b80ea936b1fe43e980ea93671fe426e80ea93631fe424b8000935f1fe409f8000935b0a5418785d29357056414a49a990d60a524d3c57f05292696119829493471b2c14a49a187b20a524cfc00100fe1fe24cec00111a21fe24cdc00105421fe24ccc3eb0001265e00e8000932b197c0004993865e00024c8c7cd0001263e000853f06d1263600083cd06d1262e000807106d1262600088c706d1) (q (ReplayFast.packedGroup 6 0x2d1e5a384fa9a4b09ec2c64d238592002451a4d21902e13ea626c54d1899347e57f8b030b1934362e283251a19347658487709a37305c1b64d1994122ccc1a98623086213ec1858cd1168d345e60b89829a2b25ac0634d13941628d43138571036d344627a81b89a1f12c43984d0d95962b345678b4919fe11b2685cb5f09f532e665c829c9a1330a43744d078b321d641154ccd999a20ea682c8010e6e140a681c0b3081a2cb43014d01872e019a67fcc550c2933f62a18363018533ee23986f519f31f2c2024cf789ae0974163839905a5339e22d8cbb0b160e8456e8ce69693121c5588130992314746484c8f8346323a65eccbd00352cc659885b896ab095c5aa4b3396662d2265fccbf04fd32ee65d85e699eb2ccc25e4cf385a61dc41cc870899c333844164c3f941230fa5a6cb3314122d32678c90d12d60b4a677c29d19db15243644ceb86c6150a674c48900052926610866b1492075a673c2d3107633961cc8ccc99c70ef407e4cb9878632e2670c6f50f961bb266fc14306d529fe60a8a7e99bb113c2cd81ee99a328bc58a8b191636103437a8cd11075336e376890d105a1f8259bc4d7080a169c3e58b36966b11cc20285a70f962cd261acc3505a53366384877099af03f43b84cd5858219ca650cca105a5334e265846099a330c42ac85a7083e11cc33c4ccf8d461b5a666c41f0ab131be63788ba99972fac4184c6b978231aa664cc4b0d2d331e1c482b4998b0b040a280690b39330e0a280691109330648d894c997f25dc65ec2ad1977058c599cb33166209ca65cc599024a118465bc6670ded32d620a83410582329e653859c9967199c1e18cb18b321182597c399165e02ca657c8ab0efd32b627a864c995724d459f863099531c7c3cb4ca780d220040a287370a0610e2652c439028a01a2651c38902c9328658a8b1b081a2d3e41d8b2d169e156253fca7f15a22b5c0da4c9f81fe22d264ec8bb19371b8c071856d129d32663a484fa966707ec09b8b33083d325e57f8382992b03fc1d04c93984e1162648c5cd191f24a410b865507fa2d52646cc2f08d61b8c4a7856d01c622ec07a86c903da15242be87370a0610e40a280690b3a0b0433989050aa22634491893d0476318c14e4c8b903e1f52644c4f5035d314e55c8a7515b22b4c6294c8786c6212a642c4890265319653a8c64990731642aa4c538c5a154c62981a099032f040d44c7f900206f439b87f098fb262442d8455137a11ac371894f0ada038c45d80f5100131ee51b83d298f3204c4f282aa98ef2f0c56f83550d0e0bac48a87890a822edc5358a6f1565298e2858a6305213106620892298eb1b8c400894f01ea15b445d80e298e7295c24d4c718aa21bf41434c6f81ea2002630c75d0472169453a8bc3067218b463081a8989331244c34c6186d631840d04c6d98b6212a635cbe30fe931a65d382a90ea60f12633c5a50fe9319631681a098c7296c52f8b3a98c322ac0e14c5f94ea2c3c22882fb0ef931766098113128217141154c5b86c6261a62cc76b120d315e3478c5587120ffa629c9070ed625fa628c4f50a35313e316877c989b1cf459e4c4b8ed60792624c3630025311e4c3836312f12d6e530898d124526d64d989b50b96248c3398b5a988b24142a84c4396a613a4235819a988324f411d4b55833620940c58b54987f2b7c5718c3d874207a443a80fe966720ec5898b17166630c437a8a29145e30ea599c67908e609742d382c707322cca61dc40d05a62cb461cc2c7073130de61886f4969b2b7c5718b4c986b09741638399083e0ed42ac890d107625ac5898c3388e6169c2064c3192aa1972596cb2d02f92cbe59780ac985f1f745aa4b5381822d4a5a8c84716a12cf61288b3c985b029c4784c2b8bfa0afa614c75b08c9309e0868820984b14cc0ec4c23872600ba610c9650cd9307e19e87d8983b13940c34c1b913616ba60cc2670df5305e20980be982b24043074c1385ae1de2608c4810251303e1d48048981b0c443d24c0b896a056a604c86d0b01301e11b86cc980b0f740404c0381f2202a600c37f00292ffe4b8867c97fb0d2c3f14bfb914a16f25fcc427019d2d062768b4097ef06345a04bf5913e2d025f9c5b516812fc61378b4097df1c145a04bed8ca61b0a5f5cb4107ee174a5f4cb410146174a564cac916812f9e2978b4097cb07545a04be3871e2d025f0c02b16812f7e4b08b4097bb19a45a04bdb86762d025ecc7d716812f5e2718b4097ab0a8c5a04b3f96821ce459f4bd39682113459f4bd19682201c59f4bcf9682071459f4bcd96820df459f4bcb968225bc59f4bc9968219ec59f4bc796820d2459f4bc5968213c459f4bc396821bac2e94bc19682100c2e94bbf8ca601f25dec8cf16812eee2eb8b4097730a7c5a04bb78ca6124c1b44bb58d3e2cfa5d9c3b1167d2ec60258b3e975f24fc59f4bad8c7a2cfa5d5c315167d2ea659f8031052927fe4ff8b3e974f2cfc3378294974b240c59f4ba38c222cfa5d0c77b167d2e7e2418b3e973b04ac59f4b9b90862cfa5ccc54f167d2e5e1d58b3e972b2d0433f8b3e97272d041a68b3e97231f9459f4b8f967e13cc5a04b8d967e06445a04b8b967e229c5a04b89967e16fc5a04b87967e1c3c5a04b85968210a459f4b83967e03445a04b81967e244c5a04b7f967e25145a04b7d967e) (ReplayFast.packedGroup 6 0x1c240cd8cb5191a04bc2e58d5b16b624f42428b7116b221a43988c2d0fa231743b84b7196e22e7c485871a96e3119c5d38c010d6933ce52d8989137a11ac0cd4c5d8e7e35d46138c011216107438d862913f226946a189d7157622045848c5c9aef307407d8c7b1766054a6bdca991af534b669684049af72d6436480470c1a138429580a10c9e2a1c5a2830b05e62b9441d8b2d058e2d343f58041116a30fc2398ae316c21a8c6bd8d771af62d6436480470c1a138429580a10c9e2a1c5a2830b05e62b9441d8b2d058e2d343f5804109f6246c4a686df103e1f5405c81ed10d215f412588b5187e180c2398b1d0aea0bac1ce861518c608ec5308d7519e62d640f688690afa30fc239840518c608ec61887cb0b4e0a4c206861d0a4e256c39880b31afe305c30c819b196a2d6c49e84850e3604045b8800f1a7d33ce37a8a2911260cd420680b30e62169c6bf84d7091e231460080c50c32066c65a812f1ab62d6c314893d1112121452481010e3535de6bb8a2f09b633ca6bbc6f51862169c2068a2b071633ca6bdcb590d92011c30684e10a5602843278a87168a0c2c1798ae510762cb41638b4d0fd6010427d891b129a1b7c40f87d50172092c45a8c3f08e62c742ba82eb073a18546bd8d751aee338c0f6857d187e11cc5408c6314c228a420688010b4e135c462819b196a323409785cb1ab6176c6bc862914e6313a671c6f5186235f42d38a1f081935ee5ac86c9008e1834270852b0142193c5438b4506160bcc572883b165a0b1c5a687eb008213ec48d894d0dbe207c3ea80b9049622d461f847315c62d843518b1d0aea0bac1ce8615159e2b2c6bd8b590d92011c30684e10a5602843278a87168a0c2c1798ae510762cb41638b4d0fd6010427d891b129a092c45a8c3f0c0611cc2028ae315be2d843518b1d0aea0bac1ce861517d22b3c5658d770a9a2d2459e8a7718261cf40fa89ed15522ab45578ce30b4e10345148a2b0f0e347437a82d31afe27cc3e5839901661fdc20f8d6b0ab230f26bdcd810dea28a46bd840d0a9a2d242d38b3d14ee304c39e81f513da338a627cacf1596313a6c0cc311afa169c2068a2b142e33ca671c4d718621fdc37a8a2f05a60e643848ce29aff2b445658153177a2fcc2524ce38ee227cc6714d7d880a2b445658c310f96169c34c840d175231ec5ca8bb302a62ef42524d7b987e11cc572883b15c62d843518a8114c228a4517840d05a620042d3839909ae1c2446287710b42066c64685cb0bb630040164d798e8622240164d7796b21b24023860d09c214ac050864f150e2d1418582f315ca20ec59682c7169a1fac02084fb1236253436f881f0faa02e412588b5187e11cc58e857505d60e745408ad11596298430e87af091e10340a985a71956135c6188c1b118a1bd4400819b191a172c2ed8c0112c535d65678acb14ee2c240fa4b45950228b42068b590d92011c30684e10a5602843278a3110021bd45a28c31116a169c2398c3e968b2a1c541878d05e6253418586df137e066c40f85cb0faa02e46464d3b982e2b44565813d17e61e7a599c45b166634ec5a2883a9ae717641ae4c35946628c45168c3496a72d4c1434b4b94da29bc2c64c2f974e043c4f782129a9b35340cd846b09d230bc48285cb16a226cc38d8619050d310e0cd8a8d150e11ac6218c2f169534de4f78ba70fa20ef43a282131a6e0f9a647c0f5191d35c653a8b09158e18b40d08317195e070a6b7c9c5040935b65698ad90ef935ae50b8663107214826b4ca071402286428084ba9acf24f42c24d6591ee1afc4f44d638f1a25326b0c6df103d357e4ed8218965f2cbc1694c8b81721b7c6454d5d98222b3456782c29a97300c6a54c4f9612313a68eca2b05a628dc51486f5163a30c42ba825d05d60b1c0f0839915661c2468e4d5b82ba26341d7892296bf162c22d835301b608340b782bb005216b441f87730dee0a743338b5f08c213ec2cc86230785262622a898910b535665048c35986a2cde5a78c3699ef2cdc67b4ce58a9208c2652cca50b39336e20686f50f96336a5abc341120a1bf43398b56969b2d346728b5e9aaf285c1c580fc987315f40f680b90faa207c36f894d12360c2c5aeca3316ba30e41694d5583da15f25acca5b18fa066a4daca8f151a2a1c1a089b5050e263437e8b591245354e0358b870f852ce658c8b15165b09745968c311671327607a8c9c9aa332444004d4f89120dea6a6cb5309d211ac0cd4d4b8f5231aa5a1c9ff181227bc5d0845f1685352621f8bcf1181351e6048ba713a627642b44d4398122e9c6a14d45984e2c2413d88e51281350e4088b9f0ad1350643487309a7f34c40a94d3d84ba180a69dc45b19ea2b840f44d3982e623ca659c3630fe52dae1858cbf041a05bc15d80290b5a20fc5b586f716ce32ca5a7cb11162e10345a782d29a6f1b5417b4c87990e1fca5a6cb4d05a534d6642800a99cf11ac61785ca966728245994b45968a339a668cb1b10761564668841e998710e466183569a670e2405e4cd1963233445148a2b0dea0b4c6188ca1873209741634cd199a23282698cbb313052d865b081ce9a5b135c6964d2f88e61014696c5a70f962ce261fcae510762b8c0e78679083e156461f4d2b981e081a64ac875192930fe61f82d312d607a44868d298d460902693c6df0215))) (q (q (ReplayFast.packedGroup 6 0x17e41154ced8456349c6764ce5853a1cc46728c90996f0a7465b81249d1b00cc2e54ce199c2103267cc0b30dea33e43b34d3d9a7a02ca65fccbf0aca12aa745c6b1095534a641d8d2903d12cc641d877116621562667cccf10753a2641d804f01213a1e43a81e899eb33d40f44e858082116c3424b618082205c3f54d0f96c2343a505c6d51242282a4f4c6d50aee27a2741c6d507cd3a062b8821c9cff15c41304b1d82861e7458e4ae7828614645734e7d8286187a73dc143130939e60a186409cef12240e08ae6976f12243888bb69ceb122401f4e7389120c62738c489083139be1b1837915cd39b61b180d5176d39ae1b1872a9cd303840a689e8938703843dc89c29adf03841768d6e9ccf03844924e6591de037c5054e6391de219c4f44c7b91de129c63d4e6191de08fa72fc8ef0c552f5628b823517a92ace28b876915652a4e28b84f91525263e28b83e1131d397628b8193176d396e28b891e9cb3145c3b24e578a2e061272ac5171131394e28b89429b030e240108d809ca30e242ba8b1c9c9f0e2423e81229c9b0e2438b8a929c970e243a0898e9c930e2426a4e4787120732722c389115d390e1c486649c830e2424c4e3f8712104271ec6070f22282a71dc6070492270a71cc607068538de3038856946b15e41b98a34972315e400b8b909c6b15e42c989c29c6715e41148c7a9c6315e442a8d6e9c5f1c6c13482d89c5b1c6c20a84849c571c6c4828b5098e7248c31483af02b9359e49186291ace31ca714c76b10ca2c72713c76b00222b9a712c76b11a62f52711c76b0a822aca710c76b04fa2a4a70fc76b0c422eda70ec76b0f4d386e3b584449c331dac0ca4e178ed618d270ac7a118f5384e0a88c7a9c231b0463d4e0f8d3231ea706c0ef1469382e28a8a349c1310d45054e0785fe2e426dec7b51b79381611389e89c07127c4f44e018f1635ba6ffc55f1add37f62b98d6e9bf705b44e14df9898a270a6fbc45d1b0137d640c8d809be7052c58e4df186062c726f7c4a3163937b605a81229bd7200c5734de987b62f526f3c82f156537960cc8a929bc7171c5494de191662a4a6efc085131d37762e08bb69bb7073c45a4d318faa02e2686c415025d2d564a78b549aaf309c6ab4d0198423402608cc111a19305e60b8d309bb3305c0024dd79836034a6eacc271281374e61386a09ba3309c31f4dcf984e0eca6e6cc2d0401372e61080669b9330441614dc7982211b26e2cc110ebd370e60888269b83306c13c4dbf980219da6dec9eb098536ee60084ee9b73300401b4c05980a21026dbcc050a9536d661584d09b67305c2524db198561c8a6d7cc170f3d36b660b814e9b57305c1824da997fe027a60ccc190205263e4c784529b4f30ac4a84da5985617426d1cc2b01cd368660087de9b3f30041a24d9d9842258a6cdcbff059d366661081d69b2f30842984d9598420e426c9cc170361364661583269b1f304420d4d8d984e03f26c5cc270a41362661683b89b0f30b40294d85985a1a9a6c1cc210cd530f6610802c9ad7309c3a24d1d941a1fb26bccbfb1101338e60887029a7f2f0c03d4cd7984e013259ecbfb0341360651c8958998b2e9c6624c2f981230ba6b7c9ff1add357e6018d5e98d7300c6354b6598122d92655cc17195535266158d48977f29e45df4c7b975231ea6a9cc2b1aa5325660b87fb171e143a63ccc2718f1352e55f8d4a9aff305c5008a0506b22ddc2874d7d984e0c5a62ec15310fe207a6bac4890b3d3316604806504a615a269dcbbb1a752d5e5a2855116ae0b040cd49b5980a1dda696cc0508fd327664e86c9100207b42a4857d1a5a1cdc11d8503136a10e4662819a98cf2f04601823918cd35de584884896b70d8c37c4d5b904627bc6a14c8d8956207c35886de96e32edc1c48788931330440884c738bc20a9c4c58c73131134e638f8797079234e259cc16f1667083465fccbf01b60d4c59982c71672116c5b8858a992332444004cb586a610c264ec801193a310a618c64f16d702846a8c52b19db13843068ced07ae35425afc15716c32d845af8c3516d52dc661a830a96c333445af4ced808e1b241d38cec98fb31f4364854914c20a724dec19b14b226f263ec19b14b231f2676cb59053933de33c8cf708e534b6631829c969b2d346768d2c969b297c14e4b2d8336295c4dec98908d626f2696c19b14ae31f268cca2b1466346261fcc2b051d2d16631823b14c224f44c689229af735ec3838d7b16b21b24023860d09c214ac050864f150e2d1418582f3116a30fc2398d2d0d320d9c3fb89310d762b9441d8b2d058e2d3427d891b129a1b7c40f87d5017207b4434857d0216092c3018ae316c21a8c58e857505d607dc1ce86151502318c11d8a610e622dc45ac81ed10d21cc42be8c3f08e62b9441d8ae316c21a8c5408c630476298461885a7081a28ac16988010732107c2ac819b196a323409785cb1ab62d6c49e84851aee35d46168c5c9aeb1cfc61f84731862169c2068ae315be2b445658d75143e35f4520842502a635fc65580b318362e8426881e90ede32526bbcc310b4e103451582d307321c245d38ad115961dc40e88a1713f635dc6c08a41167a10940a98d7f195602cc60d8ba111fa134259ec771159e2b2c2a68b49167a304c3e0873d19ae1ab41154b718dea28bc16988010732) (ReplayFast.packedGroup 6 0x31cc62689f9134a350c4eb8d789eeb2a5454c8a871ede2b8c5728adf0e0e18647ba8c35199a2f544718f79070e2dac7c08a8717aa238c7bc8c1b15a22b2c5948cab0e9a35427c0c3ef165e3dfe5048cf519692ca655b8be108ee2ca46888bef1af617b47ac4bd5986a2a1c5a28ae315be38b474a8ca51a0a15f40f68d311ac233047bc8f7d168a38b474a8ca51a0a15f40f68d311ac22b946668a8716ce0f0c60d8ad11596149462e8cab066617ac7458bd5165d3df65048f7b99ea32627bccae31e293dde15286ad1b1d3dd65438b67078632c45408b451a163dcc78c8f751ede3db46788a8716ce0f0c6588a8118362d645688acb19563ddc7818ef51a62255c04a8d611de62f547454f77950e2d146608d611a6207b42be8d05194a3a544718e2c9eeb35440808ef51c5a330474a8d61194a35566988d551a0935465b383c316b2354462e8f119e2233025eacbf316512abe4f881271af13c667b78ae315be3c62594c39d198e047473d8ceb08ee2fa45308be116520b144148d7b0b1e3b1c5578bd496532f8460c8c3f1652163c6bd4f739ede2b8c7438b609ee327dc2058d8a9edf2d646b18c311ac23c4276dcad115962fdc6d94bd597aa2dfc76d4f6d9bb62b8c5728d289ed7096c5df4d3f961a01e469f4c1995a22b3460c4f698a3e1f046e54f6795162a2470f4f6595b632627b1cd19169e162a7b0cc350b153d7e4fb89fb1e9a330a7aec61d0a4e383a7adcafd199a2c3c61d4f59899a3a9a7abca8515062eda7aac88b177d3d4e56d8cf49ea326e44df8cd516a53d3e1ca8eaa9e9b343c6824f4b951a39424decb151bc12cb66798b2d137a387a7a4cda3190e35f27a3cabb0b8a335a7a2c5c51ba93d0e3e881d1166d3d0611c886f1c5a297279fccd516a53cf67498ce715022d4a75dc8fb1d753c1e74a8f069e6f3cdc6354f3b99e2333a79cc5db1b293cde72583649e6b313476b808d1ac93cce74a8c709e6328647014f2f9d1a31c2791ce951e453cb655a8f2b97ca298a794cce71d2626cc5a94f2396a23c8c7154f2795722f946334f259a1a25a474689b31d1d3c8e4d98cd49863358c6188d611a623272790c8391d993c7e4988a1f0c3a12dc7078b871d5d31ee2dd8c7a9e3b2ed47664f1b8716383a697c4d71a5d3c665048e87193d3c5e6198a2f186d3c5667a8e849e2731bc64d4f119a623c0a70ac93109ae399c6198d3d00462eac70a4f0f996e2d1477b896913723a445408ef49dd33ba45198cf09e1b3a544df89b91e0d3c2e5a080790a3e36b2784ca011406366434d8d969e0f38ac5a88a8119a93c164df8ce713722a047498b529e0707b4677857d1e03329c7764eff99b2328477dcefb18753bf64dc8b531dee26fc7468c71168a32dc66a857d194d3bd677b89bf1d1a38ac7168cd5168a329465b8ef49de728c45168d679a7a340c77dcb11186d3be66878d05194a26fc4dc8c451dd73bac66a49c19dee27044df89b91df23bec4e089b915122a040fc85571ace343c7788c709df718641388e8d18e2297277ccef7137e26e477c8ef712d227044dc8a89150204d47488d669df33be47158d73138226fc5418efb194a341468780c51a723bcc6b34efb937e335252ecd6714ba18a431d815c94bb296452e8b3a9df33a345a84ef79ae634e277ac57d1a093bce7468e2c9de3329c74a4eef97ba3a8a776c9bf13722d5a775ce95150231c2774ca31145a135c59a4c6197f6300c6304ee7974e30241ca856898a72fec5848c529a3b2df436a800d1a393b964ee86d50b9e24aa771cb7d0ae225ec68e4ccb946e050c47c8cca9dc3277407081a512553b7e5be88ef06ea347276ec9dd11de22f44954edb8712108c0654ed996fe181c02a86449daf2774303843b12553b565be85790d123472769ca370ed611d46654ed18ed61c2c0654ecf96fa06ec68e4ecd96fa06ac68e4ecb93ba0a2c4954ec9946e04646654ec7946e0b2c6654ec5946e02bc6654ec3946e18146654d458f322aec6a24d698dce26a46b44ec194f62ff416a4ebf94f62ff43054ebd9852168a75dcc2902f13ae66068acd03053ade5668c0d112931a64fd8c0918d134ae5038d2a9d6b30341d14eb3983a2b4c2c14eb1974e302435a4eaf974e30240324ead974e30241e24eab974e30241094ea9974e30242b44ea798122b2427f4ea5980e083a64bcc25192d3a8e5e08c030fe932066018c809d432f0460188c294c7300c5e08a629d3f300c5e08290977f300c5e0850a98cb2b1c5fd8c64981f2b3c6078ad90e25305660a89b1125d2de65bc876b0d8e2efa5f6cc0b15962fb269fca0d091215ec69f4e9d941a0d8c1178d3e9d3728343b586c51a7d3a6650683d51a7d3a5e50681551a7d2d7e40081bd16be17643484c8f9002323c0de4d7390022d7c6b94ca986ae32a41e484ce96ab0d5c5aa80e30ad933560cd8cd50b95339e673819a9a7334e40cd4e9583360b041a04e93833611ac2744e91850e1c6c2d9848496a30a1c38d86fd16a13a3e14385b3025d34561698d150ee1328665082d299230b4c1a382de996b0e8402087490fd532ee1d0830b197632d2693c3a1008232ec3424c9999320e8264fcc9f07412dae18584ab16d6246c0304cbd8616010465e843099a70c2c22d8cb4998333041854c3198620bcc1854d519aa2092c0a94b3382a62ccc6694b399672)) (q (ReplayFast.packedGroup 6 0xf0c6588faf198215f44718f0e9de3358469881ed0afa238c7784e579dfa3c046608ca51ac234c40f6857d1a0930667b9835b0b6e063c2458efd1e02329460c8d731e9a34e47d38d05173e15f40f68d311ac2330456a8b1516323ec469789311cae30dc6198f8d1d5e30b46e586b7189632ac3a68c5c9f1b2b4456589e513de3e3462680c318b233ac35b8cab1b9631746168fb5884a2ecc7074e57973e306c7b78f6d15a22b2c5148cc513f63e3466c80c318b233ac35b8cab1b9631743d982af1a053e367b78f6d13f6336453a8f9a9833122c7808ca50c460f0c6588efd15a633046b08d3103da15f46824ebf96da26ac6fe4fb3943e383a6a1cb851bf9296e75789f51a0a330a64ecd0b0c460f0c6588c1b15a22b2c64e81ed1a62358452d8a8d153607e45508cc11e1e04044ab8d511a863a2a52dcc9d03da34c46b08d0b0c460f0c6588f6f1eda3c646788f751dfa330458a8b191a5e32740f68d311ac2342c7ba8623078632c477e8cc11ae634e458c8b1515aa3ebc7b78f6d1e3233c460d8b4515a22b2c52d8fb318e23a3475f8c9d03da34c46b08d0b1eea188c1e18cb11dfa33046b98d39168a3ecc6388e8d12623c647d88b19162a3c046528f6f1eda33c460d8ad1159628a460c82711e9a3e3423380ed18d2317453a8cd9195633f46274ebf986e30cc75f8d0f04e23e9c0808957012a31747458e571a793afe4988b19162a322c7c68f870c3a313260ccd611a16188c1e18cb11dfa33046b98d39162a2b547b78f6d1e3233c460d8b4515a22b2c52d8fa70202255c04a8c5d1d16340c72bccab08ee0e7472b8cc718322d8c1628ebe9f6732740f68d311ac2342c7ba8623078632c477e8cc11ae634e47d78f6f1eda3c646788b451f0a343c13888e31f4d3e164988b19162a322c7c24fb196322c545b5cfa9194132766858f750afa3ebc6b08d310afa342c5a28c9d153607e45508b6b1de1327664e8d0b1eea306c5308ad114be2b2c726839d195614946a84fa99f5230ea780cb451f5a31127d2c1f91a0a3e0c7d24faf9f5e2a347808cc09f5f2d146228d05194a3eb666a89b31e653eae6818d3d1f5328a461b4fa792d23a4471689b31d193e965a288e31c593e064d589111bf93e167c28ead1d62278c4f78b851bfa24446264f85991624c47c28c8b118a24c44d589111bfa30f45c78b8514aa3abc61b89e51eba30ca7c2cc4d13de043c7578c37170e2e1461989a5819a37f44f38e0e9f0f27bc4118eac9f1b322c4628931187a176c4ec8c371d5a3ac461989e5170e383a645c527066a3e8e61b8c3297ab1d4c63489d918793bc67788e2c96d72d647818c9d18362b44565810112ae35445b58d4399563bde5b18cc707393dd654389c515022a6454b8f751dee107416e8d43194a3d345ea8ca5150e2d9c1e18ae5186a34142be81ed1a6235846608f791f3e3e844fd80c31f452f566858f7317aa2d9c1e18cb11a62358466088e31de92f560f6857d1a093bde7ba8a9918363bdc4858bd51ae634e45408a8715c62b9456f8e95194a3d3474689bf1f1634146458c4d0afa24c446281ed1a6235846608d0b1ef233347c48f8d13ca27ec4fa8b3119522c245f18f871d622e1c5d08f5d1efa3e425eacd0d0c36318a77bca8716ce0f0c6588a811dee3dd454b8a99150e2f544d28d0b1982358469881ed0afa3e1463189d71a192f567ba8a991502306c5688acb1b4214ec6258cab17aa3de44718a8716ce0f0c5a28e2d1d2a3294682857d03da3e046984fa3989e2cc27d0cd3118362b445658ceb1956149462e4f9f950e30d4682857d03da34c46b08cc11ef23e247ca89311ae634e45408b451d5e2e7c7168e8d1f163e326a1cb59168a3bb474a8b571c5a238c7b98f791982358469881ed1a8635026accae51ee6333467b89311ede2b8c56f89fb198a3abc0e88d5919ea32d26a1cae5199a33dc4988b9f1982358469881ed0afa19e460d8cf319362b4456583ef0e9a0e1c6a88b6b195620d408e8e711cf6313c59889fb1a86331475781db185a074463f8d6717b60b145f98c3e9f3b2b8c56f8f7c9f372b3c5658b090ef93e6646e8f349f2f237461e4f959ede3db47748c8a9f27135c293833516693e4661d8b2f0db62fbc0e98f8f9da614246d14f879f12342c5718adf08ce276461e861d1f0d3e367c48d0b118a24c46268ae315be3ab423389d9187a18746ac8cf519313e266858ae315be3e227c5cc8b126227bc5438ae315be208c6828ead0afa07b46988d611982342c7bc8f898a4e0cd47c3cd5919ea3262645ca8715ca33dc6668d051a1615f46608c8b03d93bde4df8ef71dea3a34686878318c53e0e6528e9493772a045a28c4519aa34146524f85968a34146528e950f0638b24d2ca871ae634e44b489a503da34c46b08cc11f0a26940f68d3115ca333467b8931150e2d9c1e189c518362b8c5688acb15be26ec6528f4d173e1d3462e8cab106a39c47c18b3113f6331475781d11ab233d464c4f859c5e186c6314f83959e2b2c58487990ef9318e5308c631653263463949bb94c2318c74a8b571a1a26ec3c18c72934b2d642be89a51a813e062928c5c97ab2a1c5ac8b45198235446b08d3103da15f46a089a51ee6040471689d79d2a341465249a5938a2d145308ae518c633346828cf7194a1aec4988e9516ae343471689bb1ab6) (ReplayFast.packedGroup 6 0x36546988f9b186e307c683861504f635726cfce4d03be367a4d2cdd118da3daa78fcf791f122b946858ccd19ee23147ce8ca1186a3e446c18d9d1e3e318c6868e951d1a32947c585db189a37d661b861d169d3c7e60f8f8915ca342c6668cf70fee24c47ce8d7319423e445a289f91f6e3abc7568b2f172e2e745cf8c0714aa276461b8e8d16ae2d3c7168ca519523c7c5af8c4d04b604540bf8ab51aae2cc45fc874f04f631ac6748df49f733e444b48fb912163e444b489a5019238ba7dcce8f0c36318a6aecc551ab93ede5d08cc51d5e30dc0118b4e9e872cc44fd8f42934b186c6314de3831e122c7a68ca51e01331e6608d0516c735842be8d3103d9395e7c88e5716893e0e6868d051f05350e49889f91346350c7574ad1973e38b26aacf191f3a3bc46b08d5498331d5c60c4ef783a23e8a7bacacf15962d226accacf15962d2260ccc191906343474a8ca51a0a15f40f68ae5183235647c88f75136634347468a8d137234c46b08cc11a1633345b383c315422a6c4b48c1b1dee34c46b08f911eea26cc6868e8d151a2d9c1e18aa1153625a460d8ad115962134717874d070e31747458b630be2312c6634ef79ef2238c29283330bd638bc62e8e8b165e3bdc69d4c838c36318a7a1cf431d5d331e28f8caa9eeb3dd460c8f9112d23a3c30d8c629de330d46688cc09f2335cc69c4e799cf2221a4d6c5c51b8d3e8626d838b103a359a7d2cf6f1eda2b9467b8ee9199a3414685857d03da34c46b08cc1162a2c646974d5994663c647ce8cd11982358469881ed0afa34146528e951a1a186c6314c199eea3dbc5718adf183230d46688d5914123e7467a8cc11ac234c40f6857d1a0a3294780848b1f4a32d26accc1915ca33346b98d3919a22d9c1e18c351eea2d146508d59169e30ec61b8fa1194a34142be81ed1a62358466089ad183230d46688ae5199a3dd46ac8ca1169e30dc7d08ca51a0a15f40f68d311ac233046b98d39168a3e447788c1919a22b946668f751ab230ec6508b4f186e3e846528d050afa07b46988b670786331c2928c5c935b3d3409a8271031e3e9c7bc8101198e31726a8c9ef021e3ab2663cd311ac22d9c60d8a6115a2297c56585df195611dc1ce8a93198e2a6c5508b6306663a2a7c8cc3519a22b946668c3b19422d3c61b8fa1194a34142be81ed1a6235846608d7319ee24c45b383c318362e7c66289fb13ea2cc46548b0f18be3de4080809518ba2cbc2ef8be51f21317e5308a5f159e2b2c2458c5f1ce237827d0cae5199a33dc4988cd118362d145688acb1e663c0464e8b6d091604d47d08b9f198a278c4f789fb1bfa31345988c1d0e1a29d4488862d1f363de40618d5119d632aa7d0cb591a1e35040f68d311ac23ebc4718f789ab32b9460c8ccd194233dc6688c351eea28a461b8d591f422d9c67b8c1b16b22d145678acb135a32947998f01193a3afc54d848b154204d46878d4103da34c46b08a750c5a2c247d788491ef218544ab8cc719053e865988fa1142e32945ac8b4515c62b7c7998f01091604d46878d4103da34c46b08faf1ef2033478d8bb11ef53e866b98d3916ce0f0c60d8b4514c2297c6828f4d0afa04d4138818f03da37947d38d311cf635846608f790202255c04a8c5d1d162cbc5f9882917c217b461f4c8396c63a2a4d6cd731a722d146828f4d0afa04d4138818f03da3e9c6988d611982238c7bc4d5995ca33346508a29186e35cc67b8cd1186a306c5a28d5913ca27ac4f789fb13ea3134598862d161226b475f8f3319523e346418f5c935b35cc69c8cf7168a32746528ca91a0a15f40f68d311ac233046418f5d1de135665728ccd1ae634e44b48cf712622d146ac8c1d1e1e3abc7568b87170a2e7c70789e7143e37f46268c711d22208c0fc8e8c9ab32b946668ca119ee24c46688c351ab20d6c4d68d731a7225a467b893116ce0f0c5a28a6114be34c46b08cc11ef2149c7578b87170a2e7c7d08de303f2269474849ad83da15f46828ca5193a2e7c7578f430c5a2cc26accae5199a32845148c371ae634e467b893119a22d9c1e18c1b168a29845688a5f159635644d68d731a7225a45b383c319ee24c45a28a6114be2b3c56585271d5e2e145cf8c9d194a34142be81ed1f42030c6f181f91d223e045a449ad9ef216dc2458f011c9a3e9c652839d078e2e7c6828cab1d5e15f461681ed1b9634c40f88d6118ba1f3c7454d5995ca33346508a29186e33dc4988cd1186a33cc64d8b451982358469881ed0afa34146528e951e663c0454f81f909162a847d28e2d173e2db46ac8eaf166230b40118a3f165e37f44d689ab189a3b9c13d8f9b18fe185408a8d809d7f16ec75f4f8d94c2297c6528d050afa07b46988d6119823de42458d45195e3792641cca1145230dc5ca8bab165e1d3c5f281d31e913c3e5728ccd194228a461b8d731a7233dc6688c35168a30b42938f4316623c3c5308a5f19063294682857d03da34c46b08cc11ef2122c6f08c851a89320e5638b45159e2b2c7998b6d1bfa26b44d5827b0c5a2c244248c831ba93c3e64e8ca51a0a15f40f68d311ac23304778cf791caf16dc2458fa6993b2d1474a8f0103f238b260ccf7518363dbc7b68b4515a22b2c6858f190c4633c41e18cb11832342c31183c319623dd464e8ad31cae32745698f75168a07e47788d0b0c46)))) (q (q (ReplayFast.packedGroup 6 0x3de46ba8c4d1ab23d347c489ef1f163abc7468ad09ab33c7c6ba8ab9189a10747bc80c5152e2a647a18c131a9e342c6688b6707862b946668cf712622d645a28ca51d2a2d5c7168d5b1a8207b46988d5904da31446f18d311e3e11bc68380a91821378e59886011a0e02a45fc8b3c9f6f3ccc6388e91194a3edc2008ae51a16333467b89311f3a334461a8f1f14c2297c7bc848b1bc637945cf81cb18be30ec58e8f0f1f1a355c7574fb7989a3edc7c8848b1bc6356c7464fb79ef23edc09a8edb1e993ede78f8a7518262b946668cf7118a08846688c191f22298452f8acf159637847468e71169221246bb8c1d13da2c3c5988c3b10c23c6c6ca8b871f6d26b65668acf015226b26abc9fb166135d678f841d1ef210047a14c57958e2b3456780a90b8a2cf462b8dc69e87353c6858ae5199a33dc4988f1f1f2225a45a28f43189a35d47a18c4d1a9e342c78f841d018a355c6528f4d13de3e7a6abcf1f083a3de40628f43189a353c6858cd116ce0f0c5728ccd19ee1fdc46289311f3a328460c8b59168a3a545ab8e2d1ab635040f68d311aae3c7c20e8f79152e2a645f48ab91a1633445b383c315ca33347ce8c19159a2b3c627862d161209b430a870118aa2f4c60f82a51bea341a5e9ccaf19ee23146cc8d9d147e30b461d8ccb1baa2f4c3308ab29aaf2cc46ab8f1f083a3de454c8ae51a16333467b88c51f3a328460c8acd159e2b2c05486571692185462a8dc51b8e307c3f38d9d09b630da6abc9f31aae341a6bacf3318e23a446528d050afa07b46988d75026a122c7a68edb1ef135d678f8a75189a2b946858ccd19ee1fdc462893119a22d9c1e18f9d194230647c88acd14c2297c5678acb1bc237947468e711aea356c6f18f791aee2cc44f98d571a0e02a432b8dc710921f9c5878b1c9db73e246ddc9ef173e3aba6bbca75159e2b2c3168d769aaf0a943568d9d1aae136c59b4df5815237127a1cd4f15ca342c6668cf7118a24c47ce8ca11e3e30647c88969168a3d0c540813509163ccc7488f79194a3d345cf8f891b3a360c758861d14aa2cda7a1cd4f15ca342c6668cf7118a3e746b98ca119a23c7c60c8f9112d22d145308a5f1e860314561818f1e6631c47488de11bca3de46528e8d19d237d4682857d03da34c46dd8c2d1f3a2b946858ccd1942307430e8edb169e30ec59f8c371996136c5838b309b77292461b8b4f17f2243c1c5895b19522cc45978bdd1b753d0e6a78ae51a16333467b89311f3a32846688c351e3e3e444b48b4514c2297c7a18d4f15ca342c6668cf7118a33445b383c31f3a3c7c60c8a99152a2a5c20e8f7919e634147a6857d1f3e3e240f689fb1b0634c4598861d091e313c61d8c5d1992030a679cf1f083a3de454a8a991a9e2b946858ccd19ee23146688b6707863e746508c1916b22d146798ca51d2a2d5c7168df5185a3e246a081ed1a623b6c6cc8a49054a30dc6838b4f17f2243c1c5895b19862cc45978abf17ca074c38a856f18c63a7a7a1cf331d2237947268ca503be3d346df8b9f1842317c58e8f8d1e8536ee0e98e9e98c731b46e84edb985a342c6688b6707863e745728ccd194218742478b4f1876317461b8bf71db6136c08e8b31160e332a6a7cae51a16333467b88c5126233445b383c31f3a328478f8c191f222d145308a5f17fe16dc16e8271025a07e464e8f7918e237846528e8d1a9e34147a6857d1f1207b47c38d31189a29d455c8df5182614dc59e80a91a0d37d66ce8d830bb637d278fcf1f18c626e46dd8a8d1982358469881ed0afa3e0c6414c639f223c7c4d98e8d1a1a186c6314f4596123d1278fcdbb1e3e186c63149a59f6233627cdcb750e1a37f269dca871a7533266758eda9f5f280c5008d989ddb2d147768f33150e3302687cb59168a343c6a08ef903da34c46b08cc1150e3eba5b1cef116c6341278fcf9112d234347478e95150e2a046528e8d1a7726fc6634b4388de341a7dccb6d1f0136ee30d8dbb13663ee47c8896918c634347c18e8d1a1e155c0648e2e9b773e444b48dbb1f723e444b48b431a1a3a546528f4d0c3203247174b438c36318a6ddce8f0c36318a7dbc9d5171e366a6cfc1d31ed53ee66858cd116ce0f0c5728ccd19ee23144988f9d194230645668acf18123ee45408aa1153a367c7bc8f891f6e35446c18d951a86304c2758c631f0615f40f68d311a0e37140ba86e51cb231646258e1d1b7610046268d5913de2d0c7568b2f14aa34ec78f8c369f6f367c7bc8fb915023e444b48e8f18c61f146858f9d168a3ccc6528d050afa07b46988f9112d22b946668cf712623e244fc8eaf173e3a446b98b9d19522e5c5af8b9319423edc5978ead118a33445b383c31832360c6ce8bf914aa30dc5a7878718ba096c55a8cc91a753c7e5888eb29aa303344888b4f189a354461b4cc999923a8a6cfcfb91f2225a442680c91c5e320a7dccf911f7226cc7468d0d0c36318a7dccc091a1633445308a5f1f72367c7dc8f791f122b946858ccd19ee23144988cd116ce0f0c7ce8ca118323e4454c8a971e3e304c7cd8c131f122b946858ccd19ee24c47ce8d73194227e444486591f6e3abc7568c4d16622cbc5c98b97173a3e1c0878abb16ae30dc6528ca90e9e09ec5af81d313493e6e6318d0d1d2a3a346528f871a0a31342be85a10a6e1ebc0f68b311e72) (q (ReplayFast.packedGroup 6 0x360a6cfcabb19362e4c5d08b97173a34f463f8d9f198531ee2dd89ab170e2e1463d8e00971f2e7c7544c1991ca21dc6974acb91ca21dc7d14acf854a1ab405d8ce2966b135c0e887d116693d7650f8f5c9c2b287c70a4efb99420cd42938efa94bf27d45ce8cc494c332840b380971f513e5665085ed0b1e3ea2663c73b1b392d0e5a18d309f1b1e1c62e4fa5983a30f26aacb071ee72fbc7694e5790123a2a5a2c2a51b313e4630e8a1f12b63e4258ecb1d19413e465d58e0e963b0ac41228fa8993b32746504d0f93ba380a7cdc9ab1f35327643b88e51f512b9650a81211925353e6368e9e9e3f3c7c6a789c515ca327468780c916392d8e60986571b3a1cec6834c9d8192353c4dc8ae5193a32945b189c51e3e3e445a28e571ee634142be81ed1a6235846608a8d1f4e3c7c0968d4f13722b946b98c9d194a3dbc7b68d5519e23e944988f8d198e33645b28b9d19523e5455c8b97138a298452f8acf15962d7c12d8c6b0d2e31647108ad31f0a304c5a44f959a9e2b9464e8ca51ede3db46aa8cf11f2a3e9446289311f1a30647c08911171e2e146ca8b651d623abc66c8a5513ca32847ae8efa993b353c4e28f1f01923272572c0c91f1a2b946858b311e0231344f98ccd19ee24c47ce8ca11a9e271478f8c9d1cae2c746528f791e9a3e245b28d511d5a2e1c5c2810f1bfa30dc4f38f1b169d3c065728d0b199a33dc7ce8cd11a9e271478f8f0116da3afc7c08c3b18be3de2780cf01194a2b946858ccd19ee24c47c68b311a9e271478f8e57163a3de47a68f81170a2d92780cae51a16333467b8d4f138a3c7c7808c9d09162db47c08f789f1b03246a789b91f1a35cc4e28f1f1ede3db464e8e57163a32946878d5519e22d8c7d28f7312623e546bb8d4f1f1a271478f8c9d194a2c746878f6f1eda35546788e5716c63dcc7ca8fa5118a306448884011b0535de62689ef1d5e2e5c5ce8ca91f222d146828b5f0afa096c0f68d311ac235dc660826d151a32246a58fa69f2b26e4682857d03da34c46b08cc1162a3e527c6cd4f138a3c7c5308ae514be342c6688ccd19ee3e345b38b6d1f0235dc1368c5115262a745fc8c6496cf3e346858cd116ce0f0c5728ccd19ee23144988f9d1942353c4e28f1f183232746528d050afa07b46988b1d1e9a3e246a88d831b2a304c2758d07166e26b467f8d76966f24c47c08b8f170a3abc75889e514aa3d7459b4b1d9f222d1409a82711f4d3e366858ae5199a353c4e289b313723c7c5a28c451ef2122c66a848b194a35545308ae514be3ec46f28c5f1f1a2c726a7cd4f1e86343c5a28fb71f223c7c4b4827101923a4261ccbab1b693c2677f85a11e113bfe26d838b1f453c266ce8d830bb618747d14e4d812e059c18d8faa9e87353c5a28fb71e6632946aa8b631e863dcc7b78f6d19e23e944988c711e3e30647c889691c9a3c2454681f91d222e7c77f8eaf13f6336461c8d049e133dbc7b68d5519e23e9446289310c460f0c6588f911dfa3a347848f6f1eda33c458a8b191f62322c6344f099982358469881ed0afa341277fcf6f1eda0cd43a985271dfd31a666c8f8718d231344ec85a11b3939365a28fb71f223c7c6388e4d1d1a2a745468d4f1e6632946aa8b631e863dcc7b78f6d19e23e944628c191a0a15f40f68d311ac2330478484011aee09b46288bf918c939366048fb71e863c7c5308a5f1596271c72689bd13de3c624decf1f025a2b1c6a78b451f6e3ccc6528b631e863dcc78c89c7194a3dbc7b68d5519e23e944988a6114be208c7c38ea9066a117c2938b93173a359c6b98ca903a63a7c34b8ce91c4226f47ca4e4d9b7e045c0ef8e7114ea18b45848d6d1c993c6678f8a75189a3c6409689bf1a9e2d147db8f33194a35545b18f431ee63dbc7b68cf11f4a231431183c3183234142be8c5703da34c46b08d0719820a9429b8b151632322c6ce4f959632322a78cc62d1e3d3d0e7db8f1f0192395a663cfb1198d3ede6a7862307863c7c60c8f911ede3db45a28a871502107416e80c51a1e3edc62689ef1e863dcc78c8ca51f2a34ec49888c51d1a26ec716857d173e07b47578d310ea635846608b5d1e1233646098d770c2a31544d6846f1a0d3c667b78f6d1a9e3c7c16e80c51a1e3edc6268f431e3233c420e8f7315722a5c54c8a8718322d1474a8b571dda38b45cf8d5b12621e4c72f8cf71f2639fc2fd89d51e3e30646bb862d0c2a31544d68acd19d9275666c89d5182618047ba8b5904da02a45fc8c4e93ab17ec6ce89d51326366a627cc5116792b36152846f1b393d0e5a28ae5199a3bc467b8d61126234c40f6857d1a0a26ec6528d5b1d2a38b27dbcd4f1e3e2a5c54c8a871ede3db47db8f430b4214dc6098acd194a2d646278cd916ba331a566cf4318263edc29b8d4f1e3e2a5c54c8acd159e2b2c7768ced17f22ae40548dc716792d6631183c316b233b46838f109b8f1a3c4bf8c5518b2371c3be87e7161e35ea627cc4f19fe26b27a1cfb71a9e2a1c60c8f43194a3e544628faf1982358469881ed0afa34127a1cd4f1dda358469881ed0afa3c7c16e8f429f6f353c78f82dd083a3dcc7788d611a6207b42be8f439a0a32945a28e95019238b26a7cf1f1f2225a45a28ae51a163e746668cf71262353c7a18fb71a9e2b946858ccd19ee24c461a8f1f1f222d14540841d018a) (ReplayFast.packedGroup 6 0x3f1272fce5f1b1e16dc1388c010d9e3eec4d98ce7193626e46188ddb16e6188c1e18cb1196e15f459f89a9137634146378d311a82358455c8cc1162a2c6c7788e89122232447188bc5093a300c6618be318ce33a43de84011d163652601cc03173a296a6cace311b29397e7dd8623078632c465b857d138a341465280c91e453ef650c86e71ee134a66b18a331a523302631cad915aa318a7ddc98b1f7634c46b08623078632c465b857d1e1e3f146bd8d631bb62cfc4d48b7b1b1e30047de8a751cbe1b3c13882dd190616dc6a08fb716a633047788ba719362c5458d8d291a5e34146528e8919aa2ae43ae8c91178a33841b28c5b0026319459e8d150cae28644fd89e919163ab45c98b9d172e2e846038467198631fc67c85a50c72304272fcfbb1a62358431183c3196232dc2be8e5f01923bd272fccc1150e341465280c91e45338655c89ad191627d46618be318cd322e6458e5f19c13f1631183c31962356477e8cc1151e2a447e1cb3716753ef666e8b3e9f77363c7de8fba9f832c0c57f80929f7f2c0c57f83ec9f7b33bc16e8f129f7703244ea4f9795fe2c0c5e085a51a7612fc1f64c8b974e26a45bd898b1915397e5d389a916f6262c66285db066a397c4f485fb0a463e5a645ca1f0a4e27a47574cff9dc6022a5e2c3350a4e33826f1ca190b423632679cc5b00261d7459e4d8f9b1e34c46b08623078632c465b857d1e1e186c52e4d8f9b1e186c52e49e982820bdc76b89e89eef1a5c6798f769caf115c7544d8f99de33b27bbc69718b634ec6f94c3599de33b2730ce61186a33446608d611a6233bc6378c9b1d2631147bb861b03f229727bbcc3519a233046b08d3119de31bc64d8e9313762d4c7308c4505ba186c52e4f1794563c5a65ac0231f45398661a8cd1198235846988cef18de326c74980c91c55381e6518364983f2f745314b3f967e188c1e18cb1183e310c65b857d1a0a381c5f184211985381e60f8a91151e381c6988d61150e2a3431183c3196232dc2be8f0f166e2cec6828ca516f6310c64d8b1b15b22b4c59f8d7b1ac6376c6268bf9132226544c9861b14ba2ae453a875d18a63984498872505261fdc1388d41174e27bc2108cc317821694635869706ca316c6748c010b6e316400987bd1e322cf463f8c130cae18e46838e4b181a32d47458f77181a1c944f68b0d1c06389c3b682cd0812395c6c74f7783ea3ddc31c8e4b1a662eec03c8da91c4e05ac57b8de3180a13645e28de69eef31746bb8b5319aa3ddc5108a251a353dde58d8b19162a02ec7c38f77191633fa730cbf91c0e34c46b08c1f0c460f0c6588cb70afa3c3c4c5861b14ba2a445478b3716761d746298a75157234144c68c4313922c6c58c8b15167e35ec6b18ddb189a34bc6948e89192234544f982711a82108466185a518d6316c6748c011cc1344e4f98d2f0fee3bfc2698d129ccb39946ea4d5d93e234bc3fb86591dfe344e6c58c79142e28541de8d1299070b740fc8efc959728c45168aca9ccb34d47534cb593de334458d8d6316c23b9c6678fb119b21ab45728cb496c708f41548f3e9cc316dc00987bd1de22cf426987531d16195c68386ad1cc20bbc01a85fb1a562b3c6c18b631bf203346704e619cc22b947324f8388ae0f8c79f4c638b8a2622760cb09193f10b466b4d2996362c6458a8cdb945628bc66d8ddb141234a46678c9e967f188c1e18cb10192307c65b8a87151a2cfa71fce3f1a663b02664c6a917d933ce5878e22967f15f46538f229de32c6458a8d2f1ac62d8458d8ef1199e33c4773ca091969307e7038d311ac2188c1e18cb1196e15f478780c9198234146528f0d0c36307c52e4f43872a3d0c7734df5978e36a260fc2dd03f23d425e9ca7f1b553a2e60d8d6107860ccc2928e8b18ba24ec7cfcbbb1b513b6e2d28ea29aaf32dc2be4f0f988a3e2c4dc89b31a0a33046528a8d19a930466998db7058a378e7218d331c9636dc57b8eb895a32c3403c869c9f173e2c66089bf1a0a32947754f8b950e329c7994d759ab23d445458a891ae935665428a831aeb2cdc59d4c9f95b6327a775ceeb1889342e0558d0a9af73dfc6608c7518853c4611c875d14ea2ae46338c5b002620ac59e82fb1b7d3dde3008f76992f1c743168657192e377a6e3c11b1ac9313e4af8a6319123a5a73ccaff1602347c73c898896b331b45df4ec19a5a26d405b8ec09c0f032470389bb13aa186c6778f1319da0b7452e4f759866008c69e4c9795ea325a4eaccef13aa38aa4ddc9b319de26ea768c63913792dfe5bf8ed09e273c4c7db4acd98ea3eda676cc4513ab3c4c7494e7f956a3bb643785a518d52d5e4378c6a937731d46734d3b96062bf47114e078c36381a62bc5df1d8935b60c08cfa9e332e5c77349bd865626d2634c9a11c05381e6778adf18de326c0fc8e931c5532d65b0858b1d0e2b6c65a4a279442289c7034fb79d262d4a7a1c69b1d5533fe68a8e88935b2ae45c98b9d18ce330a59bc98d18812b7e6778a5d188a31bc64d8e9294bb263452e4f7f98ea3c12571cc011e3d3dbe7b78ae315be3dfa54ec76f16cf28747664d7785ca37f262fc3591a352db65e389b4969f1ea474f4d51943a3c727c4c4db077a36327bcc3f1098234ba7cece610d653b262288ec89e032e0c5c08e0297672ecc7194d0b8eea1ab46714d9588c6))) (q (q (ReplayFast.packedGroup 6 0x363c7738cf11f62358c3fb858b16322c5456c8ad715a6322c7ee8fab1cf63f747e68a7519162b6456b8ad30c5a2c247a48c0b195633f43be4e7b99b22854790883918160ddc6558c4d106a27cc7388b4918260bec6c5881d1d093d266678b19162a33446c78ee719e23eac5d68d631e92308c5b3875d17f2314a7a4cccf161218b45638b19162a33446c78ee719e23eac6908e871e9233446c78ee71f62155462c8fca9e9310b466b4fdd999e33446c78d211d0e3b9c6788ad715a62a345438c2b17e63f742078ac70c5a2c247a48b090c5a2b1c2078a8d150e20d423b811d190a396473d8d7d1bb60a0c3d98be71b7d3d266d58bcd17763d2472687b31f9e321464f4fcf822e36fa7eecfdd17ca2f9c7e74fdd999e33446c78ee71f6233645f98d211d0e162c56a8ad31fba312c5618ad717e62b4c6d58bbb19563f346688d8f1916162c6168fd91f9a190c7e78a8d150e3c427eccfd91d092b0e7eb8e7b10ba2b0c6678ad717e62b4c6d58bbb19563f346458cd11b1e3b9c6788b19162a3bfc7ec4ac39d0a0bec6e54fdd999e33446c78ee71f6233645f98d211d0e2c6458a850909223f745618abf1fae361460085b716c13f7666785090d6e322c6688d8f1dce3ec466c8a1517e634847438cf10b162b545698fdd15da225c61f8c2d1a02124458c8b151fa134067b88e8505f634042108c01192d3f7624885090d2e2fcc7e68b19162a298c6d18fd11f9d3f6e6618abf14c53f666678a1514ea33446c78ee719e2272458c8b150242344c7b88c4d157e08e41f28cf31e4d3f5e61f8aed1b453f56621842119853dc66b98d630fee2a3454384d31ee232a47e9c0c91e453f4613885b71b093f3e2108d73151a2a1c65480c91e453f3669c8ccf1ae633446c78d2119163a1c7738cf11f622c6458a8ad715a62a445478a8d150e387c59d8bb71cda1a5c2848b37106a030c66d8cab18163f2c7d58bf31b562f345dd8fa7114632a455f8897177e2be46d84ddb881e2b1c3168b091bb636c27e5cccf14ea358c56c8ad3175a3c843b78cd916ce18b4584855299c310846704fc99ac6310c5d68b6718460b445e28cc29f8f06745b34cf9975a2a72645ccd1168e363a68accb708de2ce2670cd73151a2a1c65480c91e45318e7a380a903ee31546314d9597ce368a601c15f1b7538c66b1893116322c547184bc5957208e42d28c809c6327bc65a4b4595b22b4c53a877c96c3333c6688d8f1dce33c45468a87192e2d847a68ca511463c8a5b0cd6312622c6458a8b9d1ded325e6b98d631262310c58c8b15151a2a1c6618ca91e9a3c8c5cf8ef69dcf28245a349a5999e35cc5048fb11ac62c6458a8c2b175a3c8466c842d1ba2335c6e689ed1d9a0b446548bdd1ea9336e6228a8d150e3eb26b1cd63199e2c6c58c8b151a5e336c6784f21942a2eb47904e47967a2ac466b4e61960e3752781c6951b453d6655b8f589eff31147788c9b1d253c4e6698ccd0b1526ee4dd8cef1e253db65a68c7d16762cdc6778cec9edf28247b78f8b1b1d333e1da8ccf15c2358c7b68d8f1d0e3482667cd631eda363c6678d2098632a3469c8a871e4935864b48d399ae634e26b1cd631ac234c46188f031efd320e3c18a5c99233a740614ef595a2326279dca091e753bc66378cb71a81355e6ab8cd51a0a32927c5cd271d0a3cbe56d8cf49a4b018c6924f859ada3e147c38f2e9adb0aa411e8f2e9f6b287c7da4d5f9c06078c6af4f7589ae3dd469e8b111ad93bde4fd8cc51dee3aba71fc6511c7d33062ed8d229e9f2e5c7a74f0f8e9e34ba6c7c623078632c46c78b191e1e33044dc8cb70afa3e2c6828ca51de2186c52e80c903f23c32703ce0711c13bc66c78b191e1e330431183c3196226e465b857d1f1626fc77880c91dea186c16e8a5c9e872e5c7a14f0f9e1e35846988c3519de186c52e80c903f231d26bdcc6f16a931d663a8e2a9e1f358469889bb19de3c4c61a861b14ba032416e89d4967f059c66c4d8f9b1e188c1e18cb1196e15f459f8d311ac23c3c30d8a5d151a33046828ca51372271c06481f91e0d3eee3cc8d7c967f2cfc6c78cef18de326c74981f9019238aa59fc61b15bd31d663a8e929cbf28747014fc593de3c626c7c623078632c465b857d1b1e3c3c30d8a5d1f8a397c59f8fbb1af633bc6488c83188634143ae8ab915ae2b4c53a86cf1a6239841388d410842330c5f185a518ce1a5c1b28c5b19be312c6518d331c82390c7238013167a319432b83e51a0e269460985010b6e30046218c9b150e3c3c7e28d6313522dec4628b771f363bc4773875d1572301c0ed88e118fe18e464b4ee79dce27ec5b08525091e2d12773cba70b6e3004621875d1572326c14989311d522e1c5cb8c7f0c72325c1f689dd1c06286446e8ee716c1269662e8bbb195636cc013816b1792392c64b8eb911c22bdc6028ea49dcf149468b4c838c460f0c6588c8319812d8658d8b611dce26946674c919b1e188c1e18cb1196e15f46488a871a0a32940648f229923188c1e18cb11982032477a4cb59f562e847578cc519693a264af88971c4d3bc65a98ca719a9376e5798cd69a5331fc64d4e5f99ba2cfa687cd0f1c45363e6b08d31137633bc78980c913aa0b746b08d31186a186c52e4fbb8c460f0c6588cb70afa3eec6c78e5f1a52358469889ba9b1f26ec6988d611e1e) (ReplayFast.packedGroup 6 0x316c63580c91e453c266678ddd194a3f2460d8cd11b1e3b9c6788f0918023bfa784cccf162a2c646688d8f1dce33c478489c91a26313265ac9f31ac61fdc6688d8b142a2d1a784ccd11fba363a77fc5a1162a2c6477f8d63118a2a345438d831e12244479f4fdd82422d1a6eeccd11b1e2d1c6678cd11a0a15f465b8ddd1fba2ccc6c78ee71f6232d466c8d6316932ed450a87ef166f04847664ddd999e33446c78ee71f6232d466c8d050afa32dc6788d630fee162c4e48b19162a304c32b82fb16723a1477f8b470242344c63c8c4d00b63f1c61b8bb118653f766678cd11b1e3b9c7d88cb519b23f246788d630b162c6458a8fdd199e33446c78ee719e22c6458a8ddd199e33446c78ee71f6232d466c8b15163233c477f8b371a0a15f465b8cb11f92306c56b8ad3027a21ec5f98cbf09a62d246758db3179a2d1c6678a8f19a22a447368c5b162a2c646c78ee719e23bfc58d8a0d142a39bc7b88abf112e298a5a4cd630fee03a4668858b15b22b5456980c304b22d145a48b0d193206740908c790b2a3094606822d1b922ce26eecddd1f553f7674286a91f562d1c7e5c68b1e4137766678cd11b1e3b9c7d88cb519b2358c6ee868b1e4137766688b471b1d2cde6678cd11b1e3b9c7d88cb519b234142be8cb719623f2460d8cf11ac623142c58b19162a302c03c8c99142a3c840908fab1d9a1aa443d8bb11d0a32fc6198eff09a630dc07b8c011b3932d66678fc919a2363c7738cf10b162c6458a8a91151e32d473680c30c5a2c245a28b371d0a37743548fcb1f5537766c78cd10c5a2a3c5488cb51cda030c5848b4516e20c245a38a0d17d92cde6678a8f19a22a4465a8e6d018618b45848b4514ea2b64569855316762cdc70f85551bba2b1c682857d196e3f2460d8d8f1dce33c458c8b151fba333c69c8b0919a234142be8cb71836363c7738cf11a422c6c5468a8718563bdc6be8cd7185a39347a68d6d18a62ccc03c842d15cd3f767d58fdd1f962ccc6008c529f97302c6688d8f1dce3ec42c580791f963262629cd391ac6231458c8b15151a2a1c2478fb51f3630cc6388c371e723a3265ac62d158e3344682857d196e3f2460d8d8f1a42358c149858b196a3a146298c4d161238c477b8fd31b1e34846688d050afa32dc2c58cb51d0a314c6268e311dee2c246138bfb17e21d746ed807916662fe46b88c2d18c53f4e64c8cfd1d0e2ccc09e842d19ae0b6c6448f271fa5314e66e875d17f2314a67ec37716ee123c5da8d169bb732445a24e3199a2363c6908e3115b63a1a718ccd11b1e162c64c83771e913bde6688ef6996b32d45848ac719a23f246c78d211ac624c471887b305d21aa4600818f1e9a27bc78c8b5f17b6376c5848ac719fa137c6be8bf91a9e3f4a6edc5551dee35f2718cccf19a2363c7738e3119e132d665a8fc90f661aa46ed8b09158e25fc0e18cfd195e137c6be4ddb97f2376a65acccf16322c546688d8f1dce33c47e48d63126230042cb818f1e9a32d44fa8d73189a2b1c6c78cd10b162a34543850101923d247918c9918c232a26edc75d18c93bde2078e869c6330040c78e311e993f266688d8f168e3f2477b8ac71b1e34846688ad915a62a445478e87085a29d43168b090aa609b43808e5d195e375466b809d1bb53f2677b862d199e3bdc6688d8f1dce33c46908d6316322c545a38e871f92308c2078fcf1f553f266c78cd11a423a1c77b842d1f9233446c78d211d0e2d1c77b8ac7191626944c78ef7158e2c645468af715f629a45338a651ca63bdc5638b19162a2a345548ab1167a1a3c00981c31a66328c7208b6918b632bc73e858d178a374467082711b9a3a945f38df49ca7335c16d8e55195a32247298c511cb6320459e8ce1154e09c42c68ea517b237d24c7c98f15522ac43ae89531f9a0b6c0368ded1ba2391c3ae8ac716322a343678b3d0d1e328c7208e4b0b1a18e449d8ea506363af2723cce10472391c5e2498f9dee2b1c58c8a8d19ae0b6c6448e5318a2396c3ae8bc512a633843678271167a263c55386391d4a16324d2cccf1a72363c668858b1d0a3b9c6788d63118a2a445478a8d150e387c59d86970aaa124459b8dd119b630b46528d050afa32dc59988b90802149424789a51b0639346b68f4c9f9f2eb47e34ddb8d163d2267ece1718b22fb45a24e4798922cf27e6c75d191231445e28b3d0d9e33826facdf518093f266678cd11b1e2d1c58c8b151dce33c477b8ac71a423a1c6558fab175a28746458d6318862a445478fc9199e28746688d8f1dce33c46b18b19162a2b545698cb7166622e478e8c230ede3f347d54fc98afa34146528cdb131a310459d868b1d9a10b43ae8fc918460b446448c5b19860b6c00982391c8d32ae56a8ad3081e3f363d98dcb0ad608546428cb31ba22bcc6a44c63999e2c646688d8f1dce33c458a8d631f6a30cc61b848f09be2c146b188c5080214946cb873b18c62ce273dcbe31d3d3f766b18b19162a224c7c88fa29def33446c78ef7168d3f4e6b98a8d150e108465480c91e453bde6678cd11b1e3b9c7d88cd9142a33c46b189311886326c58c8b15151a2a1c77b8ccf19a2363c7738fb119b228546458d6316663f4c6678cd11b1e3b9c7d8812119b13f4e0df8f1c9def32dc2be81211a0a32943458ecd170e300477b8ef104e23f4a645cccf19a2)) (q (ReplayFast.packedGroup 6 0x2cbc7798d38999f363c5708adb1932333c5ae8ed0982b0c9406c8dd2979b35246d18471179a2f4a638c9b9137e31c2607cab715c210b47148b0702ce373a4d7c2e114b934de6048c271a6d35c65fd8c271ae13d1655d83251e892a765d6819d15392dd64d18b749e8727bc7a14b4f97c62afc5a74ed9935e3b625bfca7d16fd2c065808a71181d28165028a2518293a1e6908b311d0d33366908ccd1d0d3f26598858a9da333342c54c1197b630426cfcd051b3d39965628e649f2f2ad47cb4bd585522f52760cabb1d812f665ec8ed0959f18045674f8993e63e22630cac118c12dd65ba8fc89aef2dd46bb4c7b943e31ea6a1c3e31a853d5655a8f549e37285c78d4c67957e319a7a7c9ef1e9d298653086789aab1b6c6aa49c198122702777cabd1ddd32a63a789170a72374c6438d4896db2db46d44fad9f5a3112717ca7b14fa26d2797cf171e5e333a7bdcd8f15ba2b847bd4f619e2e162c67a8c3b15c233327adccbb1f6e34146614cbb936634146618ce69a4334846c7cae31b1d3d4e5d08181185d3dae55a8bd71ed53c4e5d08eaa9cbf2df472f4b6b82ee362a669cbad193131c67468c70933726744cd8e029f5332843a786db1f5133466688a0919a633d45708b6b1e2534e66688f129eef33447bb4f259a723c9268cccd119a634642c589ed15fa333467b8f53197606747ad8bb11d9a04845848b309f4f34e47d34cbd99a2188c65e8f611d09333e6688cba99b333646674ee99dd2333a6b0cd611c5d2a4e6688a929bc333446f04e8d9a723a326b9cd73195137be6688dee9be733446f94df199a237c2728ccd11ca138a66688e289bcb33446f24e8f9ac23a3a710ccd11c413c5e6688cd29d2335847484cf199e2333a59fcccf19ee2cfc6974e4d999e33c47268cd91f2a2cba530ca6102ce025c78b4f1f945628bc6b34d5192fa3542668ccd118023c7a668ccd10afa34146528cdb1886186c52e4cd199a2363c5a38d39199e2c6458a8cd11b1e3b9c6788cf91f563c245468a871886186c52e80c91f4e2f8c5fc8a9118622a3c4c68c73167632dc6908e87112e1f24750869718962b5c5998bb5199e34e46688cb7151a2a1c621861b14ba27246b180c91f4e2c6458a8d8f1dce33c467c8fab1e123484743889717f22f8c5488c31151e26346398b3b0f923a8434b8c4b15ae2ccc7d882930b163f1c7ee85f719b22b0467e8e8505d21e646554ad795ae2b4c5dd8bf3027a36aa67cc9951392358c67c8cd1168e363a69fcb411a7d27266678d391886186c52e8cd11b1e3b9c6788fb10b16272458c8b15151a2a1c6268dd719b23f746898e8518823eac65a8c2d15620ba40648fa6996b333c69c8cd10b16363c621861b16322c547738cf1189a3ec46eb8cd918823eac4e48fdd1a263a144f98a5d196e2a345438cb50ec22ce46ee8ccf1a722a446188a8f188626346398b3b04aa363c4f98cd11fba32d46098f0916322c547738cf118823eac5f2858b1392344c74285a5156a297466d8ca51ac624c456c8ad5151a2a1c32188a91e9a2fe40648ea31f4e0d946748d3318aa1ef44c48dc50e9629a46008da91e322f1c7688b5e9bbb2ac417480c91f4d2ac66678b19162a33446c78ee719e23ec46eb8cd918823eac7848be519a2363c7ee8ab51a42358c5a38e87142a1a2c76688971eaa2e54781cce91e0531066688d631f962d1a6ebccd1152230c45478c430c3626346398b3b1e12169455a8d8f1bae31046688b091b1e3c246eb8ab51a42162c64482db1562333c64482db19a22c246c78f091bae2a446188a8f1886186c4c68c73167616947738cf116322c546ee8ccf19120b6c6688b091b1e3c246eb8ab5189a310c30d8a5d1dce33c46908c2b1f0a10b47434f859a72336c6528d6312622a345438cd71b9e304c7c24ddd9f5637742f58b4518263d1c68a4b459a4233445a2842d1d0d2d161b28d211ac633445a38b451d0d2ac6742879919ae10b47434c4197f232027c2cc2d1c9a3e147a64c4f97ca2fc46274a3d9612373a7ddcb091f7532d66b187f71b1632d450c8c4c9e1335cc2108ca919b6310c30d8a5c993f09347534ddd96322c54449895b1f453f263698d769887333c6688d8f1dce33c46218b19162a3f2460d8ddd193e3eac7848cc3168e2e8c6b1836716322c545d682d11b6a36445228c37186628f44ca8ecc9e1333446c78d211e122b6c7434f09999e33446c78ee71f623c2466c8ac71bae2a446ee8ca519b626345478c41167608e45588e7b0d2e31642c58c9916123d225a2c36701d21dbc34585951aa630345a24dd79a42098c7434ab1999e2a446ee8ca519b626345478c41150e33445468f2316de2c6458a8d8f1dce33c464f8fab174a2cec11c8fb11e1233647e48c1b1a42358c110875d178a1694743836519d2322462d834f05b6004c5588c010e42366c6eb8bfd0812392a5a2cc291c9d3d266678c9f19a2363c7738fb11e1233645488ddd194a336c4c68a8f18822cec3168f4918162d1264fcccf19a2363c7738fb11e1233646ee8cd11a423a1c2078ac71522329466d898d151e310459d8c430842330c11c8be50f923a8c6448c5b05b6004c316875d15632b1c59e8ab1193d3c267848ddd1fa93c266c78cd10b163c247428a911bba329466d898d151e310459d8239157e2a345438a7505f61d742d28b3d0026) (ReplayFast.packedGroup 6 0x38745968d9f18723acc7b682db18a2155470c8c590c5a2c2453a8b431b96147c7b685551c2e3b9c5f64b4390922c040548bf918c93ace6df8b011092154c2548eb29b972b8c6c78cf7163233c460c8fc31cda3db464282db18a2396465585551c2e386462c84d7165a3b741e18cb1196e15f46448d9f187234bc619856b0c5a2c2453a8b151da21a742a98c0b160221146e58c1b16862b443548c991a7a3dd45d68a1b0ede30846da4b439dce2fb2610ced50d7130e66c7862d161229d458a8cf71da22c646788c4318722b8c76e83c3196218b45848a75181234c46268cf7163232dc2be8d05194a33c46108f9316c630bc73380a51b7e341c5a18b010e763e942a94c399d0a30642288ec30d3a2fd45fb8bec9b7f02a46df812d18c93db65718d8f1dba0f0c6588fc30c5a2c2453a8ab91cda31344f78d3119ee2c6465b857d1a0a329458a8ed119e23db47428f9318722b8c76e83c3196232dc2be8d05194a3eb47b385ff12fe2fe46324c3993922d8c61c8c431b56043c60e8b230bbe3ab47a28c5d1cce2d0c29280a51b0536ae5718cf716323b741e18cb1196e15f46828ca516c63ca46788f93189a27bc26b8c43021e3ab43c98e671d0202946d58ba11b3e34f46aa86969b572b8c67b8b1918863b741e18cb1161234c465b857d1a0a329467884d71b56363c5848b1519ee3b4458c8cf109ae386462c8d550d3a154c69e8b010bd63d1c6118ae919a636d26d5c5091b56306c47185eb0a4a3c8c69e8c5d150e2fcc36d8d949b5734c476e83c31b563d1c6838b43198d30e667b8b1919e23e4c26b8d2f04f6335c5438d3d17423abc61c8e810f2530e667b8b1919e2135c6978c3304f6335c6118a871a7a17ac61c4dab99ee2c6467884d718462a1c69e8db5196b2eb465c4fc395c62d3463e8c351f853db63908cf7163233c460c8ab9162a2c246ea842d199939b65718d8f189a27bc67b8b191dba0f0c6588cb70afa34146528e951a1a2c547688cf109ae2a1454189c51ab22cec7368e1f1ac63db462280c30d2e208c7498cb519b2367c6d58c23150e34f47ba8eab02821e4c7338e81014a186c5948ab11b1e3b741e18cf719b218b453b8d31162a3b44520887d1b6a2ebc5d68a991dea3172520cd8f19ee2c54768841d1d092ac65588cf716323ba415485eb1b0636746da8a4119812ac620e8e84996b2b8c76e83c3196232dc2be8d05194a2a1459d8a831d2a343465a8d8f1bae33dc58c8cf1166a31344f78b151da22ac417b8e831882134c20e8e8495632b8c76e83c31962313465b857d1a0a32944e28d63104627bc6008eac996b186c5944c419b16285465c4dd7824232e26d5cae31dba0f0c6588a85150632dc2be8d05194a39b459d8e951a1a36ac316861b165136ae4258b1519ee3b046664ad3950a2a0c72e4cab95c62a2c5448e5c9cc73d3c63f4f0f8db63c3a59fcc2719ee2c646788097167d3b7658a8edc9e5f2dcc11e8f809ecb3d947974b47968e363a7b2cd8f1ef62d747b24cb99b1e3dec67b8ee71da23262519cae3146628246828f2f19713b7667b8ee91a71266e7498c451c561e0c52e4f0b9dae35927eeccc31d2631147ee8d591f6d2f665a88cbb9c5a356265cccb90af9332e33c8b1919e13b3e5718ef09d97122c20e8f289e2b3c546c74f7d9efa363a700cae3196d26de7d68a5c933b33d45ae8f169dcb33647e48b5d1e2d27a65448a83194f329c7d64e61945e28e46978cf09cef2b8c3cc8b09162621dc2288ec3190a39dc6be8aeb1cc1297e7568a53189a2e9c52f893105ee33dc4c58e8319b228646c6881516f627a252fcd8f14a614d42338c07145e28a451c8a31189a2e9c52f8cc5170e2e0c5c28b9f17423b944ce89b71f0226ac7008f9b1bfa336460e874711ba37fc7018fc91dc23c5c74283c31d9615f46828ecf15c634145178a2914722c3461d8b2f17de2b5c58e8ec51996257c72a811d16aa330c65d8c6f18fe3a4c5458a8919de38ac72e8d3105d22f6462e8bc71e153b3e64c8ecf184630ec56b8b2e933b28c4626899d135231324cec99d1432380c4cd8edd131a37e24cecd8f1462313466c8dff1f923a1c56d8c991cbe267476e898d1bf13b965c18a31189a33dc4c58cd9143238044c689c31bf637e42c48ee51b1a20547314cfd99b237fc7e44fdd998632ec7498a8b151231147e14fb195c61a5c1b28e231a6629bc7178e1e9ac73bac6ac8b5319aa27265458a891f853cfe245841d1e7d3b2e66c8ecb1bff28bc5148b1318753b2e5718a311f923c5c1e18cb1196d38066268a19170a26ac7008ed70bc63b2c6ff4e01989a26ac50c8b851706398c7348e010b123b2e0e58d8c9c0b3b2c7024ad799f22fbc587824508a23dcc34b87c70a1236946d182e90f6e38ac7498cc31eaa3dac6844a8f938a32ec7d68f2314ba0ba47818b4e9fb7329474a8e2d1c562d4452e8e931fb63562618cc4514b92a464d08a5c950f2c5467b840f19992a3657182b119f2329429c89171e120b6c2aa884b191232cc6a482e91c563c8c7498f6719862b045314f099576373a51dcb8714763aaa67ccbe717ca38ac6618e929dcf2c5467b8adb19992c5667b8b1919e22c4c58b8d2e9633363c5048b479ef63d967688f651999310e5888cfb19e1336e5008a0709752cc66688f3b945a28c47d14d219a422b846678f3b1412))))) (q (q (q (ReplayFast.packedGroup 6 0x12743c98e3b1d022dcc5c88bad19713b666218ed918023aba76cc4d719ee2c646788d3d18662eac17b8cb91436265468e4b919722369c4848ed895d332e467b8c2115d2371c66c8c4d16322e9c4f78e6d0b4a2ad47c68d9517ca298c1b28c5b002633c459a8ab1154e310c1de810f17d6328c5a18bc1138e28546b58ad113ba272c6f34aa795c6328c73683fb138e313467b8b191dba0f0c6788b1509ae34bc6198063142e163455389dd15a231046b58c130d5a333429c8e4f14ca02c459e8d071a622b7a6c0caa11b012b465bd898d13163ba42f188db1c76269c6b24ab199ee2c646788b15156231343308c2115d23e345f28e6d1b2a2ad45318365194633dc6e38cd916862c6462d8bc117d6310c6f3810f13952ac669781971999272e67b8c2115d2371c66c8f8d14ea186c5718d8f19ee2c646788b35189a27bc76e83c3196232dc2be8d05194a3a5458a8ed114ba300475682f71d06310406484d31c5a21347424b4399ee2c646788b35156a39b42d28c4d13de2e9c1fd89c716f626344c58ee909ae27b45548b430b1a30946b585e311b6162471d8e67134e359408d8ead13962c3c6194b4399ee2c646788063161e34ba56fc61b15bd371e7368d95156a2f945318365194616941fd8cf7163233c47d28aa9160e34946974fa59e1e39b46ca8ab517ca298c64482db19ee2c546e7842d19993e366108ae9156a39b467b8b1919e22c5426b8c231bae33645848dab1a7a3cb464482db1e1e373c2168ccc9e1f33dc58c8f0f19e136ae3b78cb895d32b8c76e83c3196232dc2be8d0515d23114749842119852ba65718edd078632c465b857d1a0a10846618e930192186c71581f914b932d665a8db498432b8c7368a5714b237846748edd078632c465b857d1a0a32942108f5b0b4a2ad45ab80c91e4539b65718edd078632c47368c2115d22b8c6108dab1d663b741e18cb1196e15f46828f8d1b1e3e9458a8cf71da2371c7428b1919e22d0c69784d718662ac46108dab1d662f746ca8ad11a7a2e944ad80951b6a3a045e18a3b19b13e364878fdc95d33bc47bf8c9b148327247944fa595c6363c58a8cf71da2371c74284d7163233c45a18c331a5e3b741e18cb11f8634c465b857d1a0a3e947ee8bdd1482336450b838b15a22ba42f188db1f1a2b8c6c78ab109ae33dc58c8cf1168630cc58a8ed11b8e3a1476e83c319623f0c6978cb70afa34147d28fdd17ba290466c8bc3131638dc6958e390716285c6108dab1d6634c46528c4d1c6630740668d631e662b3c6418d0714ea195c6488c990d163b8a7c6cf8d1c652ba66c78ae309ae33dc58c8cf1168630cc58a8ed11b8e3a1476e83c3196234bc65b857d1a0a3e947ee8bdd148233641c58a17189a27cc55884d31b152b466c78ab715922c5467b8ed1163233c426b8b9517562ec469e8c99198e2c3463b8f5899232c3403c8b4119222b425e1cc4d13e62f0c65c4fa5984236ac4878eb29d8318b47604bc39436022c1c584d31b15371e6d5818f1b8d2d0e5718c211b563acc76e83c3196232dc2be8d051686243c7ee4c77978631da6e3cc211d661e0c6e34b43956230846d58eb319ee2c545a18ccd1b1e2f7467b8b191886313458a8ed115b63e941318ae89f4b3d5464c8cd913e60ef450a8cf7163233c426b8d951a7a2e945d685ab07de3e946da4b4395c62f745e08edd078632c45878c211b563acc55b8ac9189a32dc2be8d05194a1a5c6748f6700163eb46418a751c4629bc26c8de11d4e29e453e8b1f1bd13e967d28d6a956333dc58c8cf115622b8c6118cf716323b741e18cb1196e15f46828cf1162a135c5a18fdd17ba290466c8dcb1a7a331c7ac800b19d22eba558cd2f1b1e2b8c76e83c3196233dc65b857d1a0a2c547688ee719322ac43048fdc975f3d546664a4196122cfc69a4b43984633dc58c8cf109ae2d0c66c8b09167e34d45f08d3d05a232e2558cc2319ee2ba46eb8cd895d32f745878ab7167e2ba45ac8ea695d32ba40054b59989a1d2c1c28b591b9d331e67b8b1919e217b42c78d2e9b2b2c5467b8cd3912e3332574cb3f16122adc58a8cf7190a373c2168ccc9a6b2adc13d8f591a6a373a63bc68718ee3d1e53c8a7d1c4936ae61082710c36371a7d2ce81011528f651e8cd898432b8c76e83c3196232dc2be8d05184210847ee4c2195c63b741e18cb11cda35647bf8a8515062dc41b28c21162a33dc4458ccc98432fe47774e97961a2d0474b4dcb907232e25a1c47b19713ace5718edd078632c465b857d1a0a329474a8f231c5a272269bca151a6d2b4e5718ad29edb3a4c7948c451ab139b67368f6d0c36371a51dc2631999371e5718edd078632c465b857d1a0a329474a8d0d14ba26dc4f48c3995162ca459d4f6d99ee3db466c8dd7187233dc7b68cd91bae0bdc6e38a1719722ec43458d1c9b8f313467b8b191eda33644f78cf1166a375c17b8e8302823ba469183bd1ad6285465c4c39980230e24e5cc4d13de2e9c4e689cb1c662e346e38a3a98732b8c67b8b1919e22cd462689ef174e3b741e18cb1196e15f46828ca509ae3abc7c38ead170e2e0c6b1811b02fe043c6218c33142e35ac46d8e33139e359270ec2a91f0d3db65718edd078632c47e18a751cda302465b857d19ee2c6467884d7161218b47b682db0aaa32146448c511cb232ac70b8e1918b2) (q (ReplayFast.packedGroup 6 0x326c4cd4e05986a186c52e81f905ba26ea75aca091ef63a1c7e48adb193126664f68b091c0627ec66c4d5b988224c46ad4ee399ea3c5a76acc41126227bc5cf88d91bfa28fc7574a4b97b604546d24bb795162a245db4a6b94de29ac711498994ae29646f0499d933a3332538ca7114da2622526cbbd17762d42765cedd1eca282454e8d2119ea33c47798f1698633a4c7658c309703134c26d8c789f8b31044988fc49caf2e5c0ed8e5697072f14556cb1519ee28ea74bc0791d2d311e5ee8f59188e3d5274ece9d10952ece2128bb29ba72eac71949d39b06274c6cb4e159b462c946d84a3599ee2c646788e6d1dd2310c70a8a349ba337445568dd299773b741e18cb1196e15f46828ca51d2a32ea697ccf7163233c415882451a5d3e362db890b136d3dd65f28f549a3b2f847ac4bd39c36312c5e94dab99ee39b428084d7163233c45278c4318662eac50f8dab1a3a32e24f8c4d719ee2c646788a4f188630cc5d58e6d143e36ac4ad861d1c26347465c4a4f9b5639b452786b913e232e2527ccf7162a3b445278f751f1a3e746208dab1cda262c2f58401112629146a98b8317022e8c5268a4b0c2e32e450e819d1daa3b8c18f846311fe19d42ca8d9713323ad404688b11c0a338c2968dbc949f3a147ba8f8d1b56293c5228ba5134236ac7c68a4517463dd467b8f9d19b2398476e83c319623db47788b3f16a9293e76e83c3196232dc1f789a11a823bc463a8c9b109a242c7944f759f1a33dc6d58c2b1cda2c646788f751742369c5278cb9143a067476a849d18023ac27c6cbad197132d619c8ac11af93e766d58f9d196a39b46d586b913e232e265accb5170e3e7473686e70b5628646d58d531972292c0ce8ed511b631e27cece6d0dce16ac50c8dab162a33dc76885eb07de3a1465c8bad033a3b5446d8d8b13f627f44d08e259dba0f0c6588cb71a823dfc63a85b714b92cfe5608e6d0a022c1c6d58cf71632310c76e83c319622c547688cf1170e2e4c65c8a1d1daa3334231826314c6322416d8aaf185a2cfc60c8ef11d0a326c2008c011c492abe1318ac1085a373a4f8ca1d13e1372e76986969edb3b741e18cb11de23dfc7b64a459b6a29146c84f7797ee203476949a19dba0f0c6588cb70afa341465288a10e0e1e0479149f1975a067476a4cb58b5632d2712ce6d1b06367448885db1e79310666e8e6c9b1f3b741e18cb117c22f946a6cef116a92ffe5ff85571a9926ee57189ba9f173e2c6c74f7f95c63dfa778cae31de13a265718e88986b2b8c61a4f6795c63d9a7abcae31ead349e6938d8e9cbb2b8c72e4b7195c62dc2742ce851b1d32de5718cb69bd72b8c6f54e2795c6389a64ccc991b1d2ede5718bb69c3f2b8c70f4cef95c633ba672cae319c93ace5dd8d3f00f220d46d64f6d993627247b64cbb99763aca610cb0f1da539b62108e6c9ef333dc58c8f7919e139b65718e6d1842310476e83c3196232dc2be8d05194a3a5409a861b14ba03247164e6d9842155c620cae318423b741e18cb1196e15f46828c4118422adc7368bdd0b4a38946748bf91d4538965718d8f1dba0f0c6588c211cda296452b8c4d19ee2c6465b857d1a0a329474a8b151da233c426b8de1138a031430c8e251d0a03247838e2d14ba27c44d087431eee30b459f8cc719b234f432c8dcb1f3a2aba7bbce6d001629dc2d28c2117ba2f0455b8ac9189a3d6475384d91eee2fe47514c419eb6330c7498c451a9a30840628c829f3b3e746204e258e0e30825bfcb7f1c4930865718c211f1a30d430d8a5d05ba03244ea4f8d95c6363c6108edd078632c465b8b1519ee3b446988f8d1a82355c7428ee71f492a9e0648e2a9f4b363c62689ef138a263458a8cf71da22c64678898b1dd2135c64c868b1f4a34f47ba8dab17422eb455384d719ee2c646788fa51a7a2e846d58f75162a333439f8c4d13de29dc7368edd15762c2460c8799085a37542aa81f71c32316462a8553160209540588c011b863abc1d68e81003e3232553ccd9142a2a9c76f8eab104637e27d2cd8f162a33dc7688c991f4a1a2c62689ef19ee2c646788dd7166a285457483bd1a6e35ac5c38cfe95d331344f7868b1bae33dc58c8cf1166a2a9c50a89c5131a262c77484d7188630cc5d88edf15d237e27d2ccd916123e944858ed91d2603247154aa7942a33dc58c8ee902820bdc7418d1d1ad62ec41de8d2295d330047c34d5795c6271467b8b1919e23e4c6268edd078632c4540898d13163ba46ab8cf7163233c47c98c4d05523e1c57482f71d0633dc58c8cf11f2631344f784d7154e2e446e38cd90bd62ac26e3c2f71d0633dc58c8cf11f2631344f784d71d0234f45c88dc719b12ba676c8e930c3603245744d579aae38d424e8c030c362ba2553ccf7163233c426b8dd71b563364558cd3d1b8f2c247d24b9189a63102740c7931d022e846da8bad19713b665718edd078632c465b857d1a0a10846614ae9988a38ac16e8a5c9f1b33b47c6861b14b93e3616e80c918e930865718edd078632c465b8c211f1a35047bf8ae89e6f2ad44378f3695d32ba40fc861b14b92ba60648c74989308e41318c6518922f1269bc10f1a6d3e367c68ae909ae33dc58c8cf11a7a2e847ba8c4d13de3b6461089c71f1a135c67b8b1919e22ba469e8f7517422e9c5bd898d189a262c7748f530282) (ReplayFast.packedGroup 6 0x2e746de8d311eca0f0c65c82931ef628945108db7136a218c1e58b25058a1d8c5e38e29191a3df45918b2117a63a6c4ea8c5c9f4b3b3c1b28d330d2e29047318d5716f6271c7d18e99074a35340bd8e05173a36f46988a091eca0f0c65c82931ef628945108fa51cc6355c5bd89c71f460c8c74c4fa59f4a306c6db821f0ec604547be8e2916163b4c6c98e9a9d9f29046a68d5716f6398c4e38fa31d3205ec7028b9d17f23a8274cca091eca0f0c6588cb70afa28cc6528cb91d3228247b283c3196232dc65c8ecf1de2350464d8c8f1e7a2e646714e9998ea38ac7838d411d2627fc64d8a27172e31fa7d1cd4d173a398c5208fa3157a3a64674800b1a3b2a7c7534d4d9a9a28cc2108cc29b27307403a8d929a9b355c74980c91c552e7673189c716f6282465c8b9317c22f945138b9d13fe3cf2731cd571cc635345f28d1c9a9b398c6a68a4116f628247b283c3196237a45158ecf1efe266c7ed4a2b9bd2398c6a68a411aae38ac7498f2d1739266e5318abf0f0629726f4cde91cc6266c5f48a4116f6355c5048f65078632c465b8cb90d2e33a462d8117002628bc51589a9019231d47158d411d262e9c5ce8bc114ee2ad46d0875d0472319459e8eb510e228644fd8d0e9457266c5048f650786355c4e28e631bd230b46748a2f1f1632c465b8c4d145635040648c749fb7398c6ab8d1c945728cc6528a09197224c46018e1d1e0d28be5048f7b056209146f74de99bd2398c6a68dbd1a6228247b283c3199628bc5158bf317de2fc462e8c331efa30dc7ed853919d21a546a48c1b18bd37a66ab8e631bd234745e08d4d13362fa47ed869719d22dfc1a78695177a368c6d28d1b0ea2370268ecb7b14123d941e18cb1173a3a4c7158ecf1de2243c5aa4fdb9cc635344cd89c51aae3f6a6f4ce631a9a37a4674899b138a355c7edca330842032430d8fda9bd329045048f7b04ca37a45e48bef17e237bc7be811500de19446964de98d2a398c6a6899b1b7a34c45048f65078632e41498f7b144a28846d18da51496306c3b18def1efa2c2c7618c1d0106364e6c98c5c9a9b2dec6ab8a091eca0f0c6588e05173a3a4c7158ecf11463532731c99b17d229045f08fa31cc62f047028abd1d321a5c674800b0d2a3a9c54a8de900163e8c5048f7b17de34746f74de99b4a37a42598b7e9cc710846ab8a3319863a4c0648e2a933729045bd8d5714123d941e18cb1146632947918f2913123b3c64d8ce91de23a644878cc29d332f847028abd14c529066ab80c91d6535667498c451ab22902759ca33194a3a547168d5913923c8a6ecc5df1841327e55b8c9e9d9f282465c8ba7173e289a62fca0919720a4c5128a2118bd346e60d8dbd1a6228247b283c319720a4c5128a210d52317c62e4fa599d232247d24d579b7a34c45048f65078632e41498a251442355c60d813d18ba0d6468d4d579aae3b3c16e861b14b93b3e6228e931936355c4e28a33194a3bac5f38a091eca0f0c6588cb70afa32e44988b7b180218647bf8b9d174e38145138b9718fe3b3c6228e9314123d941e18d570c322e744858f8b1b7a34c46ec8c5d1d323aca767cc4d1ed63e1c6748c89185a3e9634a8fa49aaf28cc6528d571d9e31147d68e930aae2e72767cecf03f2186c52e4b9d946628247b283c31962326c6618b9d1de12bbe5788aef1c953b3e6ab8a091eca0f0c6588cb70afa3ca47ad8c9b173a3b3c6ab8a091eca0f0c6588cb70afa3d6c13889ae973b276c5048cb9174e2e745134fa594123dec6d18d4917de04546f84d5797ce28247b283c3196232dc2be8e051aae313455a8fa51b7a34c45198ca514123d941e18cb91d3231744cd8fad1e66269c600884d1aee3e2a4cdca091eca0f0c6de8d311d323174674869506ca34cc34b8d57156a31347028bc117ce32e41498f7b144a28844cd86951c0a2f9c5048cb91ef62f245f78bf11bde3df429c888b1a9230b47d182b116563e2c6968e6319363edc7288f289337266c6d18db11c2a3e2c6168fa31c522fac5908a6b1f061d8c1628f7d191a275474d4f83941232e45bf8e6314f2326c6f08e511f6d3e965a78eed1ed63d545df8f7d070a2fc45868fa514ba27247948c9b18fe3e0c7678ac91f4631dc7534f83946632947c18fc49f4b28cc6528e951a1a28247b283c3196232dc2be8fad13d22a2c59d861b165127564478c0b1a3539465ba81f914b9398e5048f65078632c465b857d197224c47318ef09d3333a434a86971c0a2f045f38a091ef62fcc5dd8da31b6238547148beb16462dfc1628bd29d672fcc7028be714123dec7aa8f7d161a34fc03c8eb31d321a542ef8e151ca1355e5198ca5141232e46ab8fad1e66300442689d49aaf355c6de8bf91c0a2f045f38d3114123d941e18f7b1bb231745f98bbb156a3a7c34b8ce90f7a1a546d48da31c2a29ec54d8e291bc22fac5908a6a9aaf3dbc2db861b14b927567c08f8a967f14e41588d48933728247bd869719d21a546d18e15048a38a2702c89712be3df26ecca0919720a4c5128a21001e123c6ec4dbd99de36f46728b7b141232e45d38a27173e381463a4dbd9b7a33bc6378c9b17fd36f66778c6f19363a4c6768e2b1b7a33bc4cd8c6f193626cc0628fb69b7b1e0c52e4ce393fe289a7d1cccb145e28ac2f6858f1f45266e6778c6f1936339c09a8cef18de))) (q (q (ReplayFast.packedGroup 6 0x1b9c6eb8a191dba0f0c6588cb71882362c5b589fb1a823dfc7b68d8f1af629742d28a630eba381a7dbccf7155a336476e83c3196232dc7db89fd13f635047788f7f193629747498d91019238ac0fc8f289f6f262c62085e31dae236c7368cf7155a336450c8edd078632c465b8b7b1352359430d8ba713fe35047788f7f193629746c88fb69e1739b467b8aad19b21b9c6eb8a191dba0f0c6588c4113162d547788b7b135227ec6c585e31e16236a4f8ce6d19ee27c40ce8b46955b2ab47878b1519ee3b4460c8e851cda14044f84aad955a2c5467b8ed118322a1c7424c198f3230645c182db16122c5467b8abb1baa10b46664a87950e2c5467b8ed11cda27c40ce8ee719312ab655d8b8305b62c2458a8cf71b9e10b46664b839dba0f0c6588cb70afa34145c18aad1fba2b1c6558ca515a63eb454b8b83144e3db476e83c3196232dc2be8d05155a3f744fa89db1ab2322426b8d9f174e2b1c55d8cab194a2b4c7d68fc31a6239646288cad162a33dc7688e6d1d0a3e4c5b18a5b093a399c05289af14ea18b46df8d070a6e2fe459e8a6d1cba29e453d8f991b0630f460d873b1cc62f9c51a4a978b6e26ba7ccc49d02823104736898b1f312ab66448ac715762ab45f18bf91d3d289e5638edd078632c465b857d1a0a2e0c6558ca515a63eb46448b1519ee2f7c13889af1fba2ab47aa8ccc958f2e0c0648cba9707322476e83c3196232dc2be8d05194a3a540648421170610846288c89158e289c76e83c3196232dc2be8d05152d289e7498c450c3629725c1ce2b1c5a3a4c6618b830c362972549ca5914ae18642ab8a92958f18b43678a75158e1d7459e4a979cfe330a6c8c2dd019231d24f8c4d713e234f2777c5a51dde2af45ee8be917821a5c674800b1ede36447148a971a753bbe5fc8eee99cf2cc47b24d9197d22a546c84f6f8bda3d626c8cce900161a5c5f78ccb049a2dfa72bc9f91cad369e6988ce496d727f450c8b6a94432aec7dd4a4199d230b434a8da49f1b21347c64a2f9b3a27346cb4d9b96262c5c61b8c329bc3296452b8be91bc1288e620893119422cbc7a98c36997332dc2be4a33962230ea79dcb090c5a35f2678cf3b19e12cc65988cf098873e946214fa99f4a3ea2726cfa51c992b2e5658cf09a2733c47d28d129abb33c47d28d5c9df73e9477d4fab9f5633c26cfcd9f19e1306660c8cf0966b2cd46784b1d9f4a2c727d0cfa119e13e567d28f949f273e4c6784c9d9f4a327261dcfa51875340e6818cf0986730cc6784e099f4a3822505cfa5141538f67d28e3c99433e946504cfb99f633c2705cfa51c1538367d28e0c9a473e946914d679ace33c269ecd3d19e12cbe7d28b2e9de73bcc6784a09847a3c1a78fcf5d19c93ee60448fb89aaf2fbc58784511d85332e2c78ab71d4d3ad65d089f91d5d3ce62ed8f390f5e36725a9c3ef1b693ece2dd8bab1f65264e53b8e229a4333c47798d2119ea3c5a6f3cbc1157a379a7b0cfa51ec133c67d28cf0991f3c545708e289f4b3e944878c8e9f4b3e944e2899316a63ad430d8ccb1aae3c7c5048f65078632c465b857d1466329465c82211446326c6618bdd1b362d4c75a8a2f13262f747d28ac519d2298c7ab4d9b8016031452e8c010e0e323c7758f8b174a2dbc04a8d9b09fa290463f4a239f4a264c30d8e93188a031452e4fa59996355c78f8fa5174a323a7d2cfa51846332c6ab8f1f141232e41b38a231442369c6c887b119ce3dba7d2c61b1996355c78f8a33194a3e945138b1913262d4c75a8a61158a28246a68135132535364c48ce9190a35343908f8b178a2e8c7594fa594ba3ccc7d28ba5191d3ace4c98ccb1aae3c7c5048f65078632c465b857d1466330c7ad8e931f6e3e945d285571c55289e51380c91d652e8e6658d571e3e2e8c5048cb906ce288c51086f30bd636425a9cb531ede339e30d899314663294383818f0f0226da5a9cd5719963e8478f8a0919720d9c5118b5311fa354a5a9cccb1aae17ac78f4c8f8c36264c5198ca51d2a289c7168a5d018a04d47914a278c36264c5198ca50aae09c430c89b694df29bc53682429483264c58c8a61193d3e965bd8a091f4a32e24c9c99314123d941e18cb1199629047788d571e3e289c5d18b55196e35045cd8c8f1efe326c5a989b319ce27240bd8ba518ea3b3c5ab8ce90f7a0d9469986971896386c43784af134e2e4c6728d3119720fec19181f91c9630044268b6d136a36dc52e88fb1bfa3e2c0848bc915ee2dd453f8c1d1efa317403c8db296a7332c5048f65078632c465b8a411a82355c78f8a27174a31d47788f7f19363a4c5a982dd0c362972513ca091eca0f0c6588a411de2326c7498f7f16f632e451389ff16a632dc6a080c918ea186c16e8a5c9a9b35f46e88b05085a3df2520cba71996355c78f8ba1141232e45bd8993144d28be13183391ef93bb677682dd19d22622767cecf1996355c78f8ba1174e282465c8b7b1326289a767ca091eca0f0c6588ef11efe3b3c55c89ae9d9f2ad45aa4fa593fe2dcc51349d193a23aba74ccbe7027a368a6abc9931aad27464e88eaa9f471b6c3a78e289b5f31cc59d4bd39896386c5e98a7f095236ba731c12d1b51355e6ab8b7b1cc6271c7d18e99064628247d28ecf19d228bc7c583651a661a5c5208e631aae2dec4e38fa31d320e946a6817b1c0a) (ReplayFast.packedGroup 6 0x2d3665b8ab51dda03146a080c918e935665a38ae11da2375c7428ab517ca3d5464482db1e0a336434b8c4d1ab22d3464d8d3117da287465b8cb1033a10041e18f171352336a5f6cc6f155a262c62685a1168e28745be8ae1001606745a481211f8e2e245d889a919b634e41e18c5d18b227ec6a08f6f1bde2c3c2ef858f1ee53c16570842d16123c146e74c59955a34bc62685a11c06362c77084db1c1935ee5428a831c3d336e59a8cda9e0b1b6c3a78dee96f333c40908d129baf375c5a38ae11da2306c45486a905d22de47828cef18ea243c6bd4dd78d2a2cfc5708dd7048a37ba6ebc695167e2b846eb4d2d8ec634b259bcaad142a1a2c59b4e1797de09146d14a21824233626ebcd571bdd3c1656d8d311e0a0ddc0648dd71c5632dc749857d084234146614f058d16375c65b857d084235cc74a8f0518622ab45bb8bb50c362d2468b8cd9183a28843cc8b090aaa385c62c8bed0d3a29d46c78a5c9e0b31741e18f171a0a330c7824d8f819238b25bccbe505d21edc35488a915c21a5455a8f5511161a5c1b28c8918b6390c0098b79168e1a2c5f28f5518b6004c64482db156a0ba46c78cef149e08e44f04b7996f23db45f7821f1bde065c6f68eb718aa02a410d8a7517f22cf262ac69511522f947aa86970d520ba45bc8f6d043e2b845f78def032e0d9472187b71912222c6f68eb7108a311c7b38c55022e220c5388e1f150636e27b6cbe517822b846d285390ec638a45f58b7e96f329e45bc8a851c3d31f65f78da4969b2d3463e8e1e9b1f2ab435488a90d2a34c46ab8a2119b228540908b491d9a31745ca83c31b4a14e45984dd796662ddc6eb4a4f99da31d43c18a5c9cc32ab459a8d31169235a462e8d390785375e6188cb116660f0c5da8f171402345a4f0ca750eba0bec59e4ee986ce2ab2697c7f7155939b64628aac98630a4c5564edd8e4a2ab259ac441155926860748aac988724c45564e07828e2ab267bc6bb15592c5653c8a7b1b512ab65568b1519ee3b447038c431d0a03244d04aad962a33dc7688e0718863a145568cd9166a3b741e18cb11de2326c30d8c30988733dc5568cd909ae136c1c58c431865381e7038cf7155a336476e83c3196239b426b8d2f1dd227844f589fd13ee375c7308a4f161e34f46c78f6d1dd2375c26b8a4f1a7a33dc5568cd913ee27f46918d95162a37046748f751999370626b8dd7149e34f47038ee913d633dc5568cd913fa27dc7308d2f1b1e348c6ca8bef161e3b741e18cb1196e15f46828ca500160d3c34a8d571d863a9c6d28da307be177c54f8751136e09c46e04f6d9efe3db47858a5d14ea08e46338cf30d2e161c7b94d91953e3a9a691cedd078632c465b857d1a0a330c7498c451a4629726ebccf7155a336477489f71a5e375c76e83c3196232dc2be8d0509ae310c6198d911726363c69e8bab13e22f7c5ee8cc31d2636ac715885f16a527c658a8cf71da234bc5568cd91dd227dc6c88d8f13e23a144fe80c91c49364667b8aad19b23ba44fe8d2f1dba0f0c6588cb71b2233ec67b8aad19b23ba44fb89fd13d6381c76e83c3196232dc2be8d0518822c547ac800b1ce63b5c7038cfb1eb233dc5568cd91dd227f40058ce9176e33dc5568cd913fa27ac76e83c3196232dc2be8d05194a3a544c68edb01923d025dbc0c91dba0f0c6588cb70afa34146528bb71eae32ec13889b69daf3f746618e93099a311452e875d1dae33326c8cd411de23dfc64d8a5d1d26364479481f9154d348e76e83c3196232dc2be80c5026a3d6a76bc19712a62382774ce6d19ee2ab466c86e71bae2864620898b1dd2362c2f188db1dae348c0648d2f09ae293c69e8cf70842398451c8edd078632c465b857d1a0a2c547688b5509ae293c69e8e6d19ee2ab466c8a191bae1b9c6c58fb71dba0f0c6588cb70afa34147418d9519863a4c5ff8e2a9d07135c5278d3d1cda33dc5568cd91432375c3738d8b1f6e2f846208e61161e3a0c15e898b0bc63b5c2c48e07131a3ba46008f8f1c7627fc4d589111ade2e2c7344b559d0a2b5c6ca8b5513423bc2691cd23175235927c7cbef0bb63ce461e8c1b183a3e3a6b2ce6d19ee2ab466c8a1916f626a46b24d2f9cda33dc5568cd90dce375c50c8c0913f63edc6c54e079cda33dc5568cd90dce375c50c8b151da226344c58ee909ae30b47038e851a5e34f47ce8c4318663de44fd8ba11b16236c2c48e831ba6399c2dd89d11bf53de626b8b1519ee3b447038e851a5e34f45568cd91f3a310c6198bab17523de46168e6d143231044c58b7b1b56384c66385e311b63cd406489fd1c49331e76e83c3162a33dc7688e071d0a3de45568cd91cda30b46588ef11936375c5b58c309c0f30b47368cf7155a33643738dd714323b741e18cb109ae381c5278d3d198e3edc7de8d8b16d631e44f089eb13f6016c7858ce51efe3db46ca8d3114ba3cac6838a750472195c6794e07985a135c67d8c43164e2cac6198ba913e2331c2108f0b1b2a2ad44f88e6d0c3a2ea467b8aad19b21b9c50c8edd078632c465b8c41162a3b444c58e070bc6236c2c48e831dae2ecc7198e67057a2e1c5c68bb11932369c67b8aad19b226344c58ee916ca2f5471d4da7961a35047368cf7155a336450c8edd078631bc6bd8c9b1ab2313c4d480791aca31744fd8da69c0f39b467b8aad19b2)) (q (ReplayFast.packedGroup 6 0x270478b8f2114023b945668c4d1f1232f43c087071142186c52e80c91f4d2b3679089c11e2e3b945988acd1516271c5008f211dca2704280861b14ba03245308a291dc634846008a39197a27dc74a8fad0c3238b2566cde119963d9251cc8a10e0e3e9a545ca011e423b944e086e71e2e140430d8a5d188a03245308d19156e2a2c51c8a2919a23b8c6908acd1d4e30040b88cd51d1a27dc71688a119792a2e7908ee513822cc478b8de119963d92566cbef16621a1c4bc8ed3196630742288cbd09b62e045288acd19e931c66388a8b151236ba638c9b7150a2a0c6d74fcb9f9634824e0ca01138226fc4dc88a10e0e1e046388e8d14ba09d45a849c19e423b9465e84d30c3630044e088e31f5d372e7448c1e94033c847728a011e423b946e58f17189a3e240c78cbc9f132cc42698f89142a3d927c4c9f31f12362c5f6c38b1bc138362698fa11b15280e52c8a5717ba04d40628c6719be3792500ca0114062fec0c78c01138232f447184d31b3133c62f6858f19e12b367eb8c1b1b2d29867908d391f2a3b2a6e5cf211dca35a42808d391b963e545308d209b973c8477285011ad2372c7908ee504e203246b48b31180204d40c780c51e4632f44fb8ccb1ec9372e7718d2093ef346478b86e714322cc47b08de117de291c26d8b8113ee29446b98cf5187a225c60e8dcb1ee9332e5d88fc694c33c8469c8a611dc63b92672ce93188a0324715861b04e22972598c1211ec930c65bb8425186132a63cc8b090f663db46548d49166214242288d549edb3c84207899c9c2f33a434a8c891e42385c6f88b3f13393c7e36d874f19cd35f62078b091afa373c2c389171aaa38a276ec0b11db93c6e30e8f1a9abf3c846af4d0b9e4229840b3809719e234e25b3c37716cd357e131899c94272fac5e08be517de2dfa781cbf31e0526ee3048d7294473484511802314652efe1318bbe939b07443e88de0947f3a547168d5b1b7623647754ee99e9a3d3c5af4e6d975a1a2c064876f1e1a3b3450d8f609caf310c72b4b6b9a5e2daa517ce6d145d3ce67368f3893a739b44e949d198862742789cc431e253ece7d98aac933326645564fb99f722ab25c0cd2f170129167748a449e9f310c7a74f5398863d4a52fcc4314bd38766218e1c9e5f3cbc5564e5f9cbe2ab27dacfb515592d9e5b38aac9aa335445564fcb9f962ab254eca9d1559378e6978de296932d245564fc79f8e2ab27a1cc431e8535de6bb8aac971f310c5c74f019e022ab27c4cd2f1f11305e6978ae49f0f310c7c34f5d9eba2ab27c8cf9115593e067c08aac9a87350c5564f9b9f362ab27d7ce6d1f5d36ee6218dba9d7f3afc5564f1d9e3a2ab2766cecd15593c6e78d8aac9bfb37f45564c5d98ba34c2617cc43185d33166218cc49a0f341c6984e0f9c1e2ab259ace031559351e6218d469ad32cd46b44c319862305a524ce6d14913ac66218eb09d5f310c7574ae398863ab26dacee91b693aae6218eaa9af32cd425d4d539dd2354a68bcc311a2d36767368d9c9b3339b46cc4d979cda365a64acc31192936366978d8c9b1734bc6c54d839cda360a61ece6d187926864d0859498f334bc63c4d6b9a5e35aa649cd2f192533de67b8d789f4b3e9457187be9aff30c465b8b331afe2ddc1ac8f61147e305a4e7cc43155a31344e789cd1d5a3abc08d8f009d232ab465b8b3f0d523a425c4cd2f18862ab462689ef174e2df46b5817f059a3aac7018b87132e3b32703cc43186a300a6bacb4d1ae93c0e44b8f7517ca1aa47814b079a5e27cc1de87d11ad53a465a48b329be72bfc13d8df296df2dbc5b98e909bbf12bc4378dde9e972bf45838f4a98931d746244995955a285462689f316f611ec4ca8ecd13222e1c5c48e0698eb10b47324a479a5e362c5238c9299df30c45c38b851a2d34c66988cee986b3bec3a98cd89e632ab45d389fb1e6133be6778c35019231d261acc3503f20b744dd4cfd97ae319a6f0cd9b1bc23b427e4cfc9162e33f2703caad1c0e284c5078d5e940f2de45a34cfd99b233f461b8ca0986b30d430d8a5c9d53310c7548ead17422ef474283350a4e359a76ecedd19622ce41e18f171406281c6854bbd965e2ef45978a371e3e3eaa5decd0316263b42730c2fb0c5a3a147d08cd89ddf26842808594969b26e44df8eea9e432c4c58b8ce69dc72ab47718f21199d3ad662184b71d6933466688f649e3f2c5c76849939612264a551c8e1154617a26f0ca9119413dfe6188277182d2a465198c369f472c247d18dce9df334bc55689f3142a2df465b8cb109a62cdc57283c317120b3478b8e031df22a4262ccd2f13e60b342698ae49ab32d1c5708ed11bae3a145f28c4d143a2ad47aa8c8905b63c1466c85a113520ddc66d8d39078632c465b8d5918b227f44fd80c91ede35047bf8c7503f2297262ccc4d13520ddc4c5812118b135665568ae1189a2d1c50e8ed11bae3a1455a8be51eaa322416d8f0519b216846ac89a906ee336c69c83c31962262c34b8bc116fa1a546f0898914ee3c7c4fe89fb169a29747778f7e9e3f3c7c6978ae1143a39840908bf3177a362c6168f6c9e3f31645078f1f1c062e9c7778ce49edf002c7b78171199637ba4ffc9ff15993c7e5568c4d001627747708e23161e37bc51c8f6f1e3e383262ccaad189a28742d08cdb16fa2d9c5c48bb118b1) (ReplayFast.packedGroup 6 0x1aa465e4bc98d5235fa5edc65b14962f6c3288bc91a5936d666b8a0f1a41335e5848f21133a335c1318db5084235ca6dacc4d1e423d944ce8cd704c633946da8f4d1ea61dbc5d680c90d163b3450d8de11e2e3c34615845f197a242c4268f5098573d345d089ef18023aba6dace930842330a66bce9319ae36d47498cd719ca30ac626842119863d3422f8a23197a3f5c6b989bf13722d3479f861b14b936d66da8ce5189a3d344f78ba118023aba6dac4211985335e55d8f21133a222c66b8c5b17f2320266bcf211eca2674445876f175a10b455d884b1b9e335c6168c1306be32f42f58db51aa62e4c6148bbf06ca393c606868b134130be3e88c2e9f47074450b8d6a9e532aec34b8c8918b6355416d8f28941f3a4c64d8ca51a163c847b2899d0842330c5f288971eea2ad46748c890d2a0b6c5078fa3183a3c844ce88971eea2f947b28d351c2e2be460d8bb49a6b30747b28cbd1d8a32f4790899d112e3dd464482db19d21a541b28ab517ca3d946268d0b0bbe235c7828ee51a6a2cc45ae8f891aea3d4455689f3142a2a045be8ef91a5e27cc1fd888b047227fc6a08cb709a62b943568b3901622a6c72549ff955a27cc50a8a8116fa27fc62c89911c053be677c8d4119da27fc62c8c6914b93e8e7788f051dca28545988b8916ba30d47d14a0f9d263c844ce8f650842330c44b8f7518b6004c64482db19d22ad45f28ca5189a342c5078a8d179e3c147728b4913e62ccc57c8cbd1a6a134c7c48ef91aea305c3ae823914ea1ab459e865716712a3664d8d0b18de15f46a08d05179d3e8e2288cbc9d8b2ccc2928d1695f31aa470b4bcf9d261084790899d179e330c57c8b311dca2b047628ac11e42267434b8c891aaa0b6c67389171f453b165fc8af095f33a4c7b2842119863c844ce8bcf0d162be4749842119863c844ce8bcf1eaa3d9459b8b9519d2322434a8b5d161e35847624af99dca3c7c5608af90d2e35546738539122e2a3257ccbf915e12d767b28b3717622e5450a8f21133a339c7b085391ad236946168b88941f326c790899d1eca32dc2be8d0b1a0a3bc46528a0f1d263414790899d161e2fbc6b08ed30d2e14245ae88970842330a5aecd051b4a2d7457c84211fba2fe47504a0f99ce14e45e78a0f14823a4c5078cb70afa34147b28f21133a339c2108cc30d162f3c29c8ca51e3e245c5608a8d16ba35d471f8bb11ec129067728a15166e2e545d88f611aea35a45ae8a4117112a366748c890d2a0b6c6d28dcf172a27b47664a0f9d2632dc2be8d051eca3c844ce8ce70842330c5e78b31141e3b9478f8917158238fc5ae869719120b6c7d14e3f99363a4c65b857d1a0a330c5608917194a342c7788d751ec238fc0648d191eba373c65e82db15a62a3271fcc9b1fae14e46858ef1196e15f47908c4d11163dd455a869706ca33a46448f670d2a0b6c7828ee51a6a074458e8b3f1e9e36941748c7f179238fa5e7ce93112e10846614b5d9d26108466187c917f23a826b0cf651e4230b478f82451dca32f44fd8a151662134c6c54bb59666345e5bb81bf176a345a578ce9f15e23a8a6f2ca5714b23792792ccb91d2931d663a89c51e4a03244268d609bfb2cc43738a469a732e7c46c8cc493cf32dc2be8d05194a3a5263ac9b918ea279c1e18f211a723c5c65e823d1df63cbc62689ef1bf9279e6868e95194a34142be8cb1196d37f67578ae3170e2e140878de1019a37f44f38e0e98eb343463a8f4d1a0a15f465b8cb116ba0f0a63acca51d292d6e6858eca997332e46524de7961e379a64dcc9b1d2532e665c8d049863003c6184e65977a340c2608e8497db136c5f64c9f943a2ec430e8e0e9e5337cc6e74ba5980237f2776cab503f23bb2622ca191b153a4e7498c45174a3ca474980c903f238aa5d2c61b14b9361e30d8a5c9e533a4c6228f290c362972794cf2905ba361a69acf171dca3e2465e4b9b9bc23a127ebcf211a712b1661a8e85139a3f226c3ce93019238aa6c4cd891622361a685c9c119ca357c6858f21133a2b147ba4b5d99ca2f744e08d5f1a163c844ce8f55158b311c34b8c8905b6303a672cce50842330c682857d196e32c46b98e951382342c5628f2116ba2e4c7eb8f650d1626742168b0917362c24790899d085a2e4c6858ac51eda34d46e78ce70aaa3dcc60e85df19de2cca5cdcd2117362e943b78b5f0cb6327c126800b12f239946428b5b182618b4192861b1b9e268452e8b3915da08b47168db7008a32fa7ebcc1b172627045848fd713822c24790899d1726342c5cd85eb16be32f4126879918e93f5e7eb8d2096bb10846b989c1158a2d745e78be117be348473685eb197a3d945068a929cdb10845ae8be11a422f7c6b989c11e423d947368bad0ede03244ce8a37085a2912549ce771cd92d767908f65133a1a2c6728421198634142be8cb71382342c562842d16122d744e0842116123c847b2899d085a1a2c6b98d0b175a1dbc0648ecd143629142f58cbd0f321c1c73288a102e23c8a5aecd211eda34d46e78ce70aaa212c5f78f73196630742ef8da31666306c5da8b771a2d3f5e7b68f21133a342c562842d1a6a373c673884b17de32cc7eb4a459856270458484211ae6342c5628a451b6a378478b8b5d1aea2d347868a9305b63754730861b14b927067908ee513822f847e58f649383)))) (q (q (ReplayFast.packedGroup 6 0x30da74ccbf31d31265e4cb8c23156e26247498cb1156e265c6118cb70afa0fec0b88f5b1c9a34146618bdd0b4a298c1b28ce91946347c7b78b2f02422d1a7adccb1156e265c6118cb70afa3d6c0058ce9183e26ca7adce931b2234146614989996232dc2be89891eb633a460f49978842265a65ecf3314b92d6e5978b46932f3a4c6588cb70afa265c5018d051985265e6588cb70afa265c65e8b5a932f32c47498cb70afa31344cb8c2d1c9a34146528cc31ad62a847724997996232dc2be89b3132e16945ee8ab702e23a9c0058ce917f23a8a4cbc98919d239fc6418d0519492ea600589891b232f7455e8d9096b72adc5ad8cb11d2632dc2be8d05198535ae4f98b7b165e2d1c50a8d6b059a0ef46b38ba917622cd44cb8ecc95433b0c0b883fb0b4a27cc6168ab70bda3e542c78b47154228546b58d8b0d5a304c6838e791c52333434b88971ee926ce6588e93196e15f46828cc2997b30b47268b6b14ba329c6828ca51d2a155c0648e2c96b72f742d28b5b131233a45fc8ea296b716945ee8ab702e23a9c0058ce917f23a8a790c9891e423d6a772c98919063c866748e7e990732c465b857d194e320c7914cb199623b0e55d83c297ef2fdc6ec4de19ab63d346dd4df388ae37ca617c9cd185e3aac6f08fa382fe3e8a6f2ccdf1bc937ce1f18d629843076c7584d1d9ece1a1c68e4f1b97623c6a7a3cd7b14d63d1c7104bf597ea30827a6c8d91ac52d7e5af8f4c960b2c1419c8ce91912316c16d8dcf196a37cc5fa85871d8531be6378c9a98eb31d479083c3196232da63ac57d1a093a3e63a8e8e966328642d08d8a95773c8455d8b311dca2d6c2008cbd13662b2c7af49b39e422cc477289b31eda34824d9c9b31a0a15f465b8abb16b6077459c8c131e422cc47728dd11e422cc47728b09190a15ac2aa8b33136634142be8cb715762d6c0ee8b39080232f47908f771bde21147b486a91d9537466e880d913392cce55d8b5b136634142be8cb716663d9415c8d5096b726cc5ad8ce51e9a34142be8cb71576336c78b8fd719ea37847648c9519b6348467a8f6117de3b2478b8de11fae3c845988ee51eda3d7c55d8d1913662d6c6728f4d1a0a15f465b8cb11d8e14242ef8ed29d8f3a642ef8d551d8e15547358ceb1eca26740ce8c15179a2ce460d887b0e7632fc6ce8a2f045a0aa40af8f071376268264acb33117214942478cef192a29246cb89d3136208f452a80f71d5628144f289e30a0e35e44cf89c299eb3f5c55d8cf5136634142be8cb71fae2aec7da8b3319b628dc6688f2116623b946908f6d1ebe3464354899d122e2cfc6438f0899eb32f464f8f649faf336c7eb89b316b633947a68efb1d9228dc6688fd713662d6c6728f4d1df632f47908b311dca34847b68f5f1576346478b8d050afa33d448b8f09109632cc59f8c1b17913b2665e8cdb1e2e3d847b28cf5141a34845f78f2116623b947b68f5f157634643cc8ec908a239dc6ab8e45155639c46428e75182a3c245808af30efa33246544d219576348454e8f649ebf3f5c7908b311dca2aec7d48d21153a3d9266dcabb1352140466d8a1d1ec92cc674989b316b633947a68abb166228643738f5f148e362c0e88de11ad23c5a5adc9b31a0a15f465b8abb1e423d944ce8b5b143a3d347818abb1d963c844ce8ac11e3e3a7455d8ecb15822f94790899d19122fe45784e9d85b63a746be86969e073b9459886e7169227ec5998d8b184e30b461a8105197a3c0c6904e9d912e3dd25a0cb05168201e474e8fba93673a4c64d89b31a16329474a8abb1e4203242108cc319f2357c7728b31143235a43738fd71e2e346466a8ccf112e2d2459b8ccb172a3d845198de11bfa2fe44f589fb15ae2bc4778888b197a1a5c1b28ce919622ccc5f68b810d2a177c6128a511d8636c460d88631dde30347274db19b6211c465f8bd3066628bc5264cd59e4226726afce93136610846618ac115763c844ce8f1f1abe1a5c64482db1af9357e74989b30842330c5608d5f019233e45fc8e9e93672aec6908a9d1ec938ae74a8bd91c5a38ac4d989c919a92aee7908f6515763b947e58a0f1e422aec7728b311eca28544e0899d189a3d345838f731a42358444b8ce7186a074465e8de11e2e26e44df89951ae63bac79f861b14b9339e55d89c11e9a3c847b28ee5142a2cc45c44f7393e62e840828eab02fe35aa6b0cf651e422aec7728b491a0a15f465b8b3313823d346268bf31ac22aec4e08f4d1e423b945988f65142a3dcc6168b889ee73c847b2899d19123dd455d8ee5169234142be8cb7166627047a68b31142a31347b98ce7132a14e40cb8d731caa069c5c48c3503a232f47b18f61137226fc6ba8b4d12a63cfc7278edd14b939567b28abb1e423b9459889c11e9a34142be8b49196e2ccc7b98e551dd231326b0c0071ac2315c682857d1e4226747488a4b16be32f262bcce7161e315a5afcf4316bd35866268f2115763b944f98b311eca28546168d611b16339c26982b119793dce5f98f211dca28544ce8b0f0bbe3dcc76385091cd633ac5e686a9171230d465e4abb9e423d944ce8c4d157610b466b8d211a163db478f8db51a0a15f465b8b091b9e0b6c2aa884b190a39546598ee91aae3dcc65e8c1d0bbe3b12774cd050afa3d34790899d19ce14e45ed8d4916be3ba460d8f431afe) (q (ReplayFast.packedGroup 6 0x363c2578f371d323b0c5bb8359196e17dc7bf8a1518463cb467486951d323b0c1ac8b77134e17dc7bf8697168e30ec5fa8c1d174928565f78b469d2b3a547ad89970afa28546268b89143a2d9c5d88a1b13423c9c6098de494372cbc6828f6f1ace33346618ef11892336437389fb148d2e2650a8c4d1eb6265c2be8b37177a2cbc6828c9919863bc46308c0c9d2b265c2be8e9514b2295c5c48a5914ae265c7ad857d14363d2c7908e7f0d2e3e7c7104f21932e15f46828cc29437265c2be8a1b1e423d6c25783fb132e15f46828ef1198627bc55a85a51cfe3cdc34b836519d23224651861b14ba32e45ac8b73134e39fc64482db19d21a541b28e430d2e2ad45f38adb17e22c344af8da3189e3a5c60d805705d2302c7618eb91efe3d146bb8add13de3b447e48c3b185e2fd460e8cee9aef35dc7424b5999322d640e98e891dfa3f225acc2db13de0fec5ac8f0501623f2468389cd0ec21ab463c4b599bd62bfc57e8dff1a3e373c66c8323185e2e5c63f4a1b9e4a186c52e80c91c592e266268b8914362ad42d28e7f0d2e0d947108ca307f63efc744861b14ba2d6465c4e959a0a330c74a8e7f0d2e2bbc6268b5b1aa22d9c7618b951762340a4d0c9970afa34146614c0d99b2286437389fb148e362c583c1d11acd2cde53a8c4d15721d7452c8a57166e169479382390d2e0d946448c5b1c42328c0098a9b153e3efc59e8e4b154621c41f28af5189e37aa59bc9970afa34146614a15932e3d6c2be8a151eb6324c7938c5b00260d9452b8a590d2e388411c85a5155128566828cc31de22d6c7b78b2f199a312466c8a15166e2c1c5d88d66982728347938c5b002633a434a836519461a5c11c85a515721d7453a8b3d15362a7c3458c131c96347c6068e891c4e268457b8c1b1a912aa655c875d132e15f453a8b3d18022a6c54f865718223bc47e28c7e9927265c2be8d0519852bbe2d28a5714b23a5473f86971c42337c1fd8ddf095e322416d8365194621bc7ad8ef1156a3dbc59789ef16b6333457780b115ea341c6498aa919b1324e50a87610d5a324a74ac9970afa34146528e951b0f03247168d8696df27bc4cb857d1a0a329474a8b6f1c5a3ccc69c89a71daa359a5acce7f19d21a5474c8ec318023e6a50dc9970afa34146614b899e4a0324716861b14b93c764cb857d1a0a330a7cfc86f1cfe33a4257868b0b4a0d941fd8e4b19120b6c65186971de23e7c78e81d31d1237fc66c8a15160e2e244f6c1d11b353c7634a8ab517ce283474c8ec316923c744f68a1b17de33645ac8f051a3e33325f7cdff1876389c5f78af71b493d2e792861b1de62972554cdcf155234947a54ef3819238b27cfc4af17ce3414661886f1cfe33a43de8f9f196e30047cd4f9f9d8604f47cf4d77847a35da6c7cf251b1e186c52e4efd985e347c5cb832318fd3d6e4cb857d1eb6341477e8ef3145a28c46cd8cf1137232e44e48abd0842330a55ecabd175236446748dcb0d0d340e6ec8d029eb710847ad4f2599623c924f3ccb113cd32e66588cb91e6532de6588cb70afa34146528a811e66186c52e4e0199623802778ccb11de2326a55dcabb1d1634c2749c9ad1d25262e4c58ee09d873b0c62e4c73931a31ca4cbccb1196d330e6618e929dfb32c477e4d079d86341a63fcc7f193537ee4c5898d1bf52f766588e93196e15f46828cc29eb73a4c6588cb70afa3d6c5ee8f5b132e2adc7268f9502422d1a55bcab704e203244c44ab7956e2f8468e8e2a97bb34146618bdd1c9a04845ad4bdd97ba3dbc5978c2316b633347aa8c470d2e322416d8c0f02423362578ccd91bfe3a1a7adce9319622adc4cb8e8f196e15f47ad8e4d1a0a32946618bc117ba2bc46588ec317823a3c6168cb70afa17b43218f950b1e2b246388ca71e2a2dac52e8d13112e33345bc84d3189a31e464f8d9b00b6341c0548fc09a273b0c3218f950bda163c78a8bdd178230b468985a1193e2cc463c8c3313e630dc02d8d0701523f046f88ccd19123d52564cf95168d2bc65978f6f16b633345788cb1196e15f46828ca518e22adc5648697163e39947268a151622340c78d8c4d13e6383258fcb1f1f552bc65fc8af09eb73a4c6588ab7132e32dc2be8f5b177a2cbc69e8d05194a330c5e08bdd1a3a329c7b78ea7147633645ad8a15199a2bb45758f59142a2adc68e8bbd15921a1c6888c831d86285469e8bbd13fa0ca46c58c17148e3e846b38c371d0a332c2668df7189a21143568d06990729746418fc719962e546818b0f1e8d320e62689f31c1a063c7424f599eb2300461b8c8304e2063c4c48e851f42238c5c084d314a2367258fcb21163e3d1a732cbbd1cca3a1451b83f11f553c5678a8e8515c23b427e0ca75156e2b2469d84bf0e323f02689cd1318992dae5b58d5d189931c64c68e951392155c09a8e2d0f0631c2753ccb11ede265c55b8bdd1a3a32dc2be8d05194a34f45978bbd15922d6c6668c471eaa3eac61b869719d2322462d800b05b63a9c6078cd9142a320c6f38ec31aa22fdc62e4de7989a29d426c8de6990732c465b857d194e29744fe8a470cb23a144508c829edf2c4c58b8faa9c5732c465b857d194e186c52e4f5b9eb609c40648989996232dc2be89891c553d6e6588ab717c232dc2be8d1d194e186c52e49899a0a32924cbc421132d37fe6508b171bfe) (ReplayFast.packedGroup 6 0x363466c8d8f06462a8c5b68db7085a09ec75d4d8f98fe363c4fc8a5d1e663cbc7d58f149b1f2e5c6168c011d5d3efe5928b2b1b6d309650c86e71b153eae47288771f5536364fd8a191e621b9c4ee8d8d184a0fb2793ce7f1b0d28fe7788a3f04722afc7928be514b2295c2d2875d1e4e1a5c1b28ce91c42328c3de8fbf194634cc4cb857d1a0a32946168f4f18fe0c8c1d28d8f1a3e36dc6b489bd164a33647e48ca1163a3a1461b810f188627bc4e38c0314123ab27dfcfbf189e283454d8a9f1c4e392c57a8aa2947f3bc47928be513522dec52c8a57185a265c2be8ab50b4a28fc34b836519d238846998ca30f7a0fec5de8b1d1f52282c43784af1b1e31fc5cb8f4f13d23f247428f2f197229744fc84b71d5d282e7928d869d0f33646ff8e869ad326a45bd8f31143227bc4e386e71ad236346c583bd106604845058e3d1d56382c6fd8b870b76384274fca1918461b9c6c54bbd94ae29645f28f25147e1a5c71083fb19d21ef41b28ca31a66169455a89a916f630b44cb857d177a21bc2578d8f18fe2e5c7a78fbf137a27a466c4bbd9e4a361a4f4c9fb1e623aac4ee8c070485363e1918db710c62db25e3ccd9137b1b6c3a78e28947f39fc6c34fa3932e15f46828cc29b1331946c44f2b985a265c7ad857d1de23cac611809d112e3e8c6ff8d051d12329434b8e7f147d3e8e66c8ccd18023e8a795cc2d189a3d6c4cb8ef11e9e2ad452c8a570afa3cac34b8e21156a3cac67487bd06ca34cc5f285a518fe0c8c1d289bd1b6e2f1c4318d8f10de36a251fcc4d0c3628fc52e4e959eb6265c74a8c6f17ba35044f48bbd1d3e265c7ad8c6f1a8228cc6ff8f3b1846225c0e98e87194227ec50c86e71b16291c6224f3b932e15f45198d05194a37fc55f8f5b18de350479d89970afa37fc5f28f7517b631fc5cb8c011ab13cee5f88ce919122f6c34a82db18fe3cec7e480c913123a642db8ec31d0a3bec6008f9a9d3f2cbc7b78e9f184628ec6064e9f965e2f7455f8fa119b23a7c64482db1e753a7e66c8bdd157e2f0453a8f3b16120b6c74f8bcb15662fe46b84e9f957e2fe474f4bbd93d2265c7ad8e9518de35045ee8c4d177a37fc5978c7d112e074c74486971802329c7434c7d932e15f46268c7d18fe30047e24bbd93d2265c7ad8e9518de35045ee857d177a265c6378d4117ba2cb46528c7519a62d7c6264b2d97ba2cb4611889703a6333466c8c011f452cb66268bdd157e265c2be8b2d17ba29d46268abf17f62c0c6ad8989169e1a5c6748f670d2a2d8c74c85b71d862d247c54b0397ba2f946268bc1132e15f47e28c7f18fa3dac5818afd16262c5c4f686971c46281c6478f871b763d9c5e88a8f1ac52cb666c8f3b05b615546448b4f165a26246ad8fc4965b3cac7b58d2916592ef66828f6f194a2ef451d8cd91802285a5dec9970afa34146528bbd189a2afc7ad8c6f1a82273c7e28a1718fe33647b58c6d1e7535c655f8c810dde35c27d0c9970afa34146528b2f13f633144c48c010b6e3aa478a8fa11bc62d6c5298f1b1acd33164fd8b9f1e9a33145838eae9f372e5c7cd8e0f9842358a5f8cbe5157e2fe474f4bdb99d21a541b28d330d2e2f945f88bda9ab327ec6508cc5188a3aba7bacabf17f23a7a7a6c8111e9931160e88a909467265c7ad8c6f1a8228cc611889703a6333466c86e713da27ec6224a339eb633745198ca518ea3dd46ac8ccc9eeb31d47ba8ccc94672afc5198c8905b6383c5198ce90d2a0d947248ca30d2e3d9c53a8be5157e2f044cb8c6f1a82309c4fd8c3916062bfc5708b1713da34ec5e88da31b4a1d44684825b0db2301c5c78eab16c62e7c78a82e9131130e65198d591999383e79d8cd89ab333a46ac4a33969e03244c44b8f95c62e3c61a89890b6e3c52653cca113de265c2be8fc5194e31fc61b825b1466352c0e88dbb1311273e6268d5b13122d3c34b8f6716c616dc7424a17989a27bc6538d6703a2285c7578f87170e358c4e78e0e9f4727b462689ef194e2b8c7d18d9a9ab7356c7a649e99d2a186c7474ca7821e1f445714bf1956a2f945e08f6b0d2e33a434a8bf09d1f3a3c4cb857d14ba329c4f48c3896bf31d463e8ccd16be3dd478a8ce91bad31f655a8be517823dac34b836519d234cc34a8bf117b7389c3b18bdb18f92fc67b38bf1161a292c7a38beb1c51313e0648239157e29d452c8a570d2e316c710801308d2122c59e81f910e20f945a88c4f1e5e349a4f6c7d113d93a564cb857d1d2a285466f8e95142a296452b89a713423c9c34b8e211e4e33a434a836519461a5c11c85a517ca2ae43ae8a0d184635c454d8a9f0242392c68f8cd91d0e2fbc57b8af5194228a46c08c3699bf2cbc6828f6f198633345108f25165e3dbc6668d870b4a2ad46118a5914ae39fc34b8c8919be388416d83fb1bbe2bd40908a3c9443312451049a7934e308c508812114ae296479686971c420fec674869519be16945f28a0d1de6377c74c8ec316ee32dc2fb8f7f1a2e2fbc60e8f2919b13bce792861b1de6297263ecc7d1c513ca65848f28934f265c2be8d051985285650a89a71eb62cdc5548c92942b2cbc5a34aa99e4e316c0098a5714b21a5c71083650472169455449a7934e3a5450a8f1c934f2cbc5a34b6f9eb63bc45b7861b14b9285652b8a5918463cb434b8e2107f633a434a85a517ca))) (q (q (ReplayFast.packedGroup 6 0x30247ad8a9d18dd3eee5018f5b1f7630247ad8a9d18dd3eee0828c6119b131be5018c6f18992efe4cb857d1a0a330a604cf5b14062e846048bbf1f7631347478abf1dda3abc6308f131cf61a5c1b28ce918b63d9c3de8117002636fc6ff8c9c9b7f36fc7dc8d0717c61ea46328c0114da3ac45b88b15183607747c58f911b3a29545484fb99dda3ee25dfc9970afa34146614e7b9eb63abc6308f131bfe3bb47478abf019226245f187a91cf62efc19c8fa49e273eec7768e8f1e263a7c4fd8fc919322b6c5784e9f932e15f46828ca51d3e2b8c5f189889e273abc7dd8eed1d1e313478989fb1f92326456d8af09e27265c2be8d05194a3d6c5d08f1313a23a7c6b189891f66352c548825b0a6a31fa757ceed1d1e3d6c757845f1f1a3c52757cfbb1dda3a3c6268c09132e15f46828ca51d5e33647918f151ef61a5c1b28ce918b63d9c3de811700262d8c6df8d070a6e3ee45f187a918ca29b45b88b15183636746c182a51222358a7bdcfbb189a3d6c7918f151d1e3bb47578cd917423dec4cb857d1a0a329455f8f6b18fe3d344c487a9147639ea7c6c9970afa341465280c91f193ee606489889e9b3d347dc8e0e9e473a3c7578cd9157e3c8c64482db1a8a3dec6448cb510ee37c2791cf7b1f763a3c7768eaf19b2265c2be8d05194a31347b58c7f1e462afc19c8b4f13123d347cd8ec3168234fc47288771bdd3c8e7688c989d5f3d6c5d089fb18023aba776cfbb1d1e265c2be8d050eba32947768c4d01923c8c7928b511e5e32f46ff8c4913522dec7988fc919322b6c5784c61804606045484c498472312463089b718c932f62458f149d1f3a3c7ad8cbd185a041422f80230302366c5488cd91e2a2b0465a89e71b0d32f67dd8c4d132e15f45a38dff1a0a3c946528cbd156a38246c38c9d1f1538267dd8c4d13522dec7988fc919322b6c5784e8f8c363a3a64ecc9d19693cc66268f311316382265ecf5b1e5e3ad465e4d879cfe361a7c6cf8d13112d0619c8b409f1b2fec7c64fbb9f762afc7ad8f531baa30b4082845f00462a446cd8cd91e2a32d47b589970afa31fc6008fc49ed728ec7b54dd593de3d6c5d08c011d5d3eee7dd861b1d1d3eee7ad8f53156a3eec4f78f5b174204146008eae9f7731bc616845f00462a446cd8cd91e2a32d473f8f250c3629740648e2c996b1e64584869719120b6c65a8fbb1baa2bac7134c6f93de3d6c5d08c011d5d2a465488ca09407280c4cb8c6f1a82186c74780c904e226224dbce2712fd2efe4458bbe9407265c2be8d051de23c946528cc30192186c5018a5d136e155c7164f5b88423d6c74a8a5917ba3d3c53c899718de35046168f6f132e15f46828ca5157e2f046378d41185a2f9453a8c2d1bc22e144c44a7594ea2fc434b836519d2322462d8d3319461ef4173801315c627ec53789890f5216dc603825b17ae2cac70f8a7b14fa2c544318c049c3f387c5368b3d18ca21c46c28beb14d5301e55f8be5132e31bc6a08bf10d2e32241b28d33194630b457189fb14de26243d48c0118b6004c2db8ce905ce1ef42be8d05194a2f0463f8b971f363ac47618c0717e604f45dd8b7f162a284c5528e1f14da31940498b271b093dbe5978f6f18463e8466c8c2519120b6c7608ccc984b2cbc7b78c23184a3dbc59789970afa34146528b9f1e9a33147588cd914763dac63f81db0a6a358c75f8d6694f3296430d8e8e984b2d3c4c44c23984628ec66c89fb184929be5f289970afa34146528c2d173e3d347588c0714de2e7c4cb857d1a0a32947a68eb104b6222c63f8f9b03b614d47618d631d7e366c7448e971c4d29be5378e1f14f238bc5098c7f03b614d46b18ebf1b3630ec5e34ae386ca328c6998697132e15f455f8c011d5e2b8c5cb8c0718fe096c5eb4e9f973e3d347574bf1932e15f46828ca517e2027444b80c91312352c12d8c7f172e3a7c4fd8e869d3f02746168e9f13a23abc66c8fc91ac608f458e8e84970b27bc60085b71d5e2b8c7c38b85021e358c63d8f8117352f5e7178a6f1c3d3d3e4cb8f5b14b231bc6a08bdd1d2a30b42be8c4d13de3d3c5eb899718de35045f28b4b185a31344f789970afa34146528df31f0e2b8c6b18891134625b467b4b4b96963a3a5ebcd05194a31fc5eb8b4b1d1e37cc7c38eaf15c6358c08d810f1346350c6b38a431e012d2e53a8c2d189a3d3c4f78ab51782265c2be8d0518fe329412d8de11312352c34b83651a66328c6008ae3180e38bc70f8a6d1696347c5938e2917d62c847d84a599d2a29647d18f271eb628fc77889970afa34146528b2f13ce3bb40648f2316a23cbc2458f1494b3296452b8e95185a3d6c4cb857d189a2dbc79582390eba2aa47788f4f18fe33f434b8ce918b63884173801309163622795cc4d185a3cac5978f6f1a7a308c51d8d6b19b134f679589970afa30b46268f5b1de23d3c63f8bd713de34f42d28ab514b2295c531869706ca38846998323074a36dc5928c37021e30045714b6f932e15f46828cc29e4f3d6c51f8ef1132e15f46828ca5165e279c4d48b7b14b2295c6168ab50b4a3c9c2d28f5b147e3bc452c8a57185a265c2be8f4f16de31fc5f1886f1cfe18e434b836519d238846998e490f7a0fec1918f3716da36dc5928af71d753c9e793869706ca33a47108d33194639243de83fb1b0e2fe45f184af1e6e) (ReplayFast.packedGroup 5 0x2efc4e28ef1132e15f46828ca504721d747cb8dff19ba10746248ac501923c1c4d489fb1f923a141548e931de22efc20082a90eba2ae4539869718b6312c0098b3d15322a5432b83e51a0e0a9461e8d9d091e306c2f58ec31b5a2fcc5974e9399fa3a4c6108c7e93533bc456289a90b4a2dec3ae8ab9172627446338b8706ca30046518a5f1b1a2a447e48f5d1d092e4e7788b9317ca31844e84f97977e2fa4778875d14e6337420e8f971e2a31242008cd9186a27ec50c8d8b168e28846664e2d9c5a2f7454289c515062cec4f38e010f062f62541ca85150627147788bbf132e15f455a8d7b0d2e2cec4f38d051a1a32945948d631cae31fc12d8bf918d538065418e0118e615f44eb8d0c9c5b2efc4e28ef11c5a265c2be8d05198639fc67487bd1f76169455a890b10de2f8c6528c4d19122ee44fc89fb14ba3bac55d8be9177e3bc465083651a662f0453b86971a762f8c4cb857d16122abc6168fa9165e2e846008eb103b6119c63f8c370c723efa55dcac51f923a142008abb05523ce44e9861d15212ee65df89c51de2265c2be8d05191238b46618e7f19d21ef434b8fbb156a242c4378be31782329462689a917722dec30d8a5d1dd62e5c5f48ba7177e3bc44c989dd166a287c61d8a9107be35542338c011d512e5e56289d117422e5c5978c7f0c7236a46008c1b027a297c7618c31152132265df8be9174e27147788e2d198639fc67487bd17823eec53b8ab50d2e34ec485886f17c6329462689a916f63c542008abb1912277c4fc89fb1332297466c8eeb05522abc61689bd1e7236746c189d90c3a3ac45d08d6699132efc4e28e2d19862f8c4378e7f19d21ef47dd8ab512163c5455d8c4d080214046448697194a26a45bd861b14ba3bac5988be9177e2e9c77882a9178229dc69d8ed1132628ec4ee8e5f166a326446e8e971b323b0c6778d4696632b1466c8b3102422d1a557cc8905b62abc5828dea98c331845974fbb938a38b44cb857d1a0a32946618fbb17d22efc7788e7f19120b6c5e08a77156a1a5c69d83650b4a242c43789ef14062c244c986611c3a3bc46168c611b9e3a245974e1d98023e1a4f7cbe9177e3bc441189ef132e15f478a8f5b1e863874154899318fe30b475484d9066218e47a28c109f773bac30d8a5c958b2b147784a039de230045628f869eb73bc478a8cd90ea63872716c9970afa275c0648e2d0c3629725d3cba71de33bc45df80c5132e15f44eb8619019238b430d8a5c938b27145df4a8395062efa5f4cbe9177d2a165428bbf88422efc7ad8a031f763024616845f004606046308f151b36333451d888b158232d45fc8c809813)) (q (ReplayFast.packedGroup 2 0x265c2be8cc3177e0b747164cc399862efc77889c5132e15f43ae8d05194a3e5c626841d17d237fc6248ac5180236ec7c38f0697d32efc5f48ef1138a3e5c20e8c4d132e15f46828ca517821d7455c8a731e2a3d0c63f8cfd0d2e34ec6248f5b1c0e3c1a661cd051985337666e80c91311337616e8bbe9f2f) (ReplayFast.packedGroup 0 0x10847168cdd1c5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002100040080060000000000000440000002040400000400000220 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002100040080060000000000000440000002040400000400000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [5,9,34,58,66,73,102,106,161,162,175,186,200,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b36,b51,b53,b80,b81,b87,b93,b100,b102,b121]) rfl
