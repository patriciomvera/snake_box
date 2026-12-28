import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132506252353737)) (leaf 4260161)) (.fork (leaf 4276505) (leaf 141304224751857))) (.fork (.fork (leaf 106113677910161) (leaf 4538755)) (.fork (leaf 105015105871919) (leaf 57072417)))) (.fork (.fork (.fork (leaf 4391265) (leaf 53331750412365)) (.fork (leaf 4374813) (leaf 57596769))) (.fork (.fork (leaf 55220799) (leaf 470356140827)) (.fork (leaf 53778831) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 871577492225609516479219892256)) (leaf 53942691)) (.fork (leaf 911196409186092210184164016208) (leaf 134702322327605))) (.fork (.fork (leaf 141302345441441) (leaf 475322802985)) (.fork (leaf 114912858284177) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 866625127531766708720460480542)) (.fork (leaf 655) (leaf 70927023743041))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4456873)) (.fork (leaf 4260193) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 51129505521691)) (leaf 469282267927)) (.fork (leaf 127008828317795) (leaf 29140078338053))) (.fork (.fork (leaf 51809779796) (leaf 4424117)) (.fork (leaf 35737953558581) (leaf 4489645)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 4227357)) (.fork (leaf 1228113899115946189564484649072) (leaf 137997233135739))) (.fork (.fork (leaf 44964896879) (leaf 871577492225609515379708264480)) (.fork (leaf 98) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4407779)) (leaf 4596271)) (.fork (leaf 96214716899371) (leaf 54155709))) (.fork (.fork (leaf 123708011454609) (leaf 102814740209691)) (.fork (leaf 141304358772929) (leaf 625)))) (.fork (.fork (.fork (leaf 54139323) (leaf 96218610196615)) (.fork (leaf 58384761) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 53205321) (leaf 132506252353743)) (.fork (leaf 439079592649) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 633)) (leaf 51944013910)) (.fork (leaf 68725718556701) (leaf 141304358985967))) (.fork (.fork (leaf 102815008776219) (leaf 55024167)) (.fork (leaf 35738356211759) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4407735) (leaf 31339772813337)) (.fork (leaf 130303739076653) (leaf 4489709))) (.fork (.fork (leaf 66526426882073) (leaf 1188499817268455153417690808416)) (.fork (leaf 464718308107) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 585)) (leaf 30238650343447)) (.fork (leaf 69823216672815) (leaf 70926084087873))) (.fork (.fork (leaf 70927023808577) (leaf 40133315338245)) (.fork (leaf 615) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 119311441764553)) (.fork (leaf 4210975) (leaf 57809787))) (.fork (.fork (leaf 54663675) (leaf 89619526868995)) (.fork (leaf 4440573) (leaf 69823216607263))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 123709085573321)) (leaf 96214716899343)) (.fork (leaf 4522451) (leaf 54893079))) (.fork (.fork (leaf 4407727) (leaf 698225385127853240133640929290)) (.fork (leaf 1129071441495703231432567619656) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 54860307) (leaf 132505178595473)) (.fork (leaf 58399683) (leaf 4489647))) (.fork (.fork (leaf 53332690051161) (leaf 466194883345)) (.fork (leaf 52822711) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 70926889394241)) (.fork (leaf 4588017) (leaf 1005271996146404661023355322390))) (.fork (.fork (leaf 122) (leaf 1158778375661147563935220793428)) (.fork (leaf 58186665) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 43488321625)) (.fork (leaf 55204413) (leaf 124807791796355))) (.fork (.fork (leaf 124802288099427) (leaf 767577834835439091427274178582)) (.fork (leaf 955748349207967563039883952259) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70927023824991)) (leaf 72022507970563)) (.fork (leaf 53795217) (leaf 5014111))) (.fork (.fork (leaf 136903762026649) (leaf 48185458718)) (.fork (leaf 136905372803273) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 4473301)) (.fork (leaf 29138736029701) (leaf 4407683))) (.fork (.fork (leaf 138003407790235) (leaf 4571545)) (.fork (leaf 4497955) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 980510172086854270676569718796)) (leaf 4596271)) (.fork (leaf 35737416622125) (leaf 432904823479))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4211015)) (.fork (leaf 1119166712108040132263515553860) (leaf 4243741)))) (.fork (.fork (.fork (leaf 52828443) (leaf 822053845287149898848545570828)) (.fork (leaf 473577759523) (leaf 55974555))) (.fork (.fork (leaf 4374801) (leaf 470624609051)) (.fork (leaf 1143928535060736335292688089166) (leaf 26940249612297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4260113)) (leaf 1188499817268446144018875940960)) (.fork (leaf 44) (leaf 38521659407))) (.fork (.fork (leaf 53330676293657) (leaf 141303419363565)) (.fork (leaf 1228113899115955198964373258352) (leaf 4522453)))) (.fork (.fork (.fork (leaf 56728311) (leaf 125909315919971)) (.fork (leaf 56482521) (leaf 4211039))) (.fork (.fork (leaf 4440533) (leaf 57826173)) (.fork (leaf 55253571) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4473257)) (leaf 91819355463811)) (.fork (leaf 4473319) (leaf 4465183))) (.fork (.fork (leaf 48453926946) (leaf 4358465)) (.fork (leaf 96217938911367) (leaf 822053844696854088489839919116)))) (.fork (.fork (.fork (leaf 475054334761) (leaf 15976151900248694787)) (.fork (leaf 95111849844781) (leaf 58384753))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4440549)) (.fork (leaf 53332555767885) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 141303419248833)) (leaf 436126442177)) (.fork (leaf 464852542219) (leaf 55810695))) (.fork (.fork (leaf 4563499) (leaf 742796666782183246296282071052)) (.fork (leaf 1059748007188411278803332268172) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 470758843163)) (.fork (leaf 95117218521101) (leaf 4211043))) (.fork (.fork (leaf 56122029) (leaf 478410187567)) (.fork (leaf 132505178546321) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 56924943)) (leaf 1049843277800734667185996464168)) (.fork (leaf 124805644050563) (leaf 138001528610971))) (.fork (.fork (leaf 43756789853) (leaf 136903761928345)) (.fork (leaf 4309361) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 54335955)) (.fork (leaf 55073325) (leaf 140203773255855))) (.fork (.fork (leaf 51407077454) (leaf 463107498759)) (.fork (leaf 43432789811215) (leaf 124806046703747))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70926889590881)) (leaf 88520954929301)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243797))) (.fork (.fork (leaf 4325659) (leaf 138001260044443)) (.fork (leaf 124802288083011) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 154) (leaf 4309293)) (.fork (leaf 70926621089897) (leaf 478275953455))) (.fork (.fork (leaf 22541129293831) (leaf 4424081)) (.fork (leaf 105015105675311) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 136901614280857)) (.fork (leaf 53332555767837) (leaf 42951385169))) (.fork (.fork (leaf 4292987) (leaf 53401953)) (.fork (leaf 136905372803303) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 123705863905425)) (.fork (leaf 138003407855771) (leaf 109411541508227))) (.fork (.fork (leaf 4489679) (leaf 4334095)) (.fork (leaf 120407194820635) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58384705)) (leaf 114908697059469)) (.fork (leaf 4522423) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 132503030833321) (leaf 56859399)) (.fork (leaf 70926889525345) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 74225826193411)) (.fork (leaf 120406926319643) (leaf 132504104607917))) (.fork (.fork (leaf 4342109) (leaf 757673105447744466510940487698)) (.fork (leaf 68725718556749) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 33538661785629)) (leaf 473443525411)) (.fork (leaf 57105189) (leaf 4972590))) (.fork (.fork (leaf 4587983) (leaf 122610110881943)) (.fork (leaf 4227373) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 767577834835439091427274276886)) (.fork (leaf 4211023) (leaf 16084238292916330507))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 70925010083873)) (.fork (leaf 123710025179297) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 132507057823917)) (leaf 4473241)) (.fork (leaf 1049843277800734667185862017064) (leaf 472235418401))) (.fork (.fork (leaf 42145980485) (leaf 5021748)) (.fork (leaf 68727329169461) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4538825) (leaf 87421577486363)) (.fork (leaf 141303956250817) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 35738221977645)) (.fork (leaf 70926889607285) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 841863304062557166928214392852)) (leaf 4571537)) (.fork (leaf 127007083520135) (leaf 136905775440055))) (.fork (.fork (leaf 52228882915343) (leaf 4276579)) (.fork (leaf 139100905971885) (leaf 53221707)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 96218744414255)) (.fork (leaf 4555177) (leaf 4473337))) (.fork (.fork (leaf 4358513) (leaf 4243757)) (.fork (leaf 123705863954577) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 66528305913909)) (leaf 629)) (.fork (leaf 4530727) (leaf 132506789404873))) (.fork (.fork (leaf 141304358510783) (leaf 172)) (.fork (leaf 141302345244833) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4456945)) (.fork (leaf 48929945346057) (leaf 56695539))) (.fork (.fork (leaf 70926889525313) (leaf 62128917192721)) (.fork (leaf 114909770817677) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 138003542139035)) (leaf 55056939)) (.fork (leaf 443643552467) (leaf 62129722662957))) (.fork (.fork (leaf 55941783) (leaf 4555265)) (.fork (leaf 434515632827) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 56351433)) (.fork (leaf 4424129) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 58384665) (leaf 62129856700463)) (.fork (leaf 69827243532351) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 7129)) (leaf 85214231765019)) (.fork (leaf 50601672770) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 62125695672337) (leaf 1010224360840251973481186525208)) (.fork (leaf 56531679) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 58384669)) (.fork (leaf 70927023611969) (leaf 4522393))) (.fork (.fork (leaf 4424177) (leaf 4243813)) (.fork (leaf 911196408632676376074215096368) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 56138415)) (.fork (leaf 22541129293829) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 95111044505613) (leaf 100615582834823)) (.fork (leaf 4227353) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 440690401997)) (.fork (leaf 593) (leaf 55237185))) (.fork (.fork (leaf 70927023349823) (leaf 53188935)) (.fork (leaf 4292939) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 118207768879239)) (leaf 1158785629363639204299945443412)) (.fork (leaf 106113677861009) (leaf 125906229502117))) (.fork (.fork (leaf 4292893) (leaf 127008828055651)) (.fork (leaf 871577492225609516479488393248) (leaf 56154801)))) (.fork (.fork (.fork (leaf 55794309) (leaf 455590388467)) (.fork (leaf 137997098901619) (leaf 4424137))) (.fork (.fork (leaf 4407791) (leaf 4227345)) (.fork (leaf 4587977) (leaf 131405666967751))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1030033818471898054197563752480)) (leaf 131407143362735)) (.fork (leaf 138001260109979) (leaf 467671458581))) (.fork (.fork (leaf 476933612333) (leaf 43085619283)) (.fork (leaf 24740152582149) (leaf 4211019)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1064700371882249584611865968782)) (.fork (leaf 583) (leaf 43891023967))) (.fork (.fork (leaf 7194383321030331514884) (leaf 97318524526737)) (.fork (leaf 58006419) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4407695)) (leaf 4407799)) (.fork (leaf 140204578660475) (leaf 59930430972003))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 8246941245443)) (.fork (leaf 123709622493385) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 4399639) (leaf 792339655980340863884071403552)) (.fork (leaf 931005867408065628105368862776) (leaf 53385567))) (.fork (.fork (leaf 55614063) (leaf 39192829977)) (.fork (leaf 53332690001951) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 96218475782191)) (.fork (leaf 641) (leaf 118210990497927))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384695)) (.fork (leaf 4407759) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 4538837) (leaf 4522391)) (.fork (leaf 4473315) (leaf 139105067032699))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 24740957921293)) (.fork (leaf 99509896388659) (leaf 4588033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 119311441666201)) (leaf 67627683438675)) (.fork (leaf 48051224604) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 54696447) (leaf 117110136316053)) (.fork (leaf 455456154355) (leaf 57990033)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 136903762026697)) (.fork (leaf 68727597867061) (leaf 127008962797667))) (.fork (.fork (leaf 136901614280873) (leaf 55990941)) (.fork (leaf 1247920940039705215139034103928) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4276581)) (leaf 95115071070253)) (.fork (leaf 4235779) (leaf 34638307647519))) (.fork (.fork (leaf 53926305) (leaf 4473289)) (.fork (leaf 132507192074449) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 62128917192781)) (.fork (leaf 4497955) (leaf 47830836387863))) (.fork (.fork (leaf 42334217707533) (leaf 734096635537178628)) (.fork (leaf 639) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 458677773053)) (leaf 101717107974313)) (.fork (leaf 53008689) (leaf 50467438656))) (.fork (.fork (leaf 4456857) (leaf 681)) (.fork (leaf 792339658304644129070137081888) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 4391291) (leaf 55433817)) (.fork (leaf 119307280507029) (leaf 48934106603545))) (.fork (.fork (leaf 123709622493337) (leaf 139105066262651)) (.fork (leaf 56171187) (leaf 57219891))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 671)) (.fork (leaf 136904298930329) (leaf 4555249))) (.fork (.fork (leaf 49796268086) (leaf 4243789)) (.fork (leaf 645) (leaf 4366867)))) (.fork (.fork (.fork (leaf 53598585) (leaf 68725718491165)) (.fork (leaf 1223161534459014884902752075886) (leaf 35736342749209))) (.fork (.fork (leaf 58203051) (leaf 57252663)) (.fork (leaf 45631544647683) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 836910939368709853920291733522)) (leaf 4588001)) (.fork (leaf 132506789404841) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 470893077275) (leaf 132507191861423)) (.fork (leaf 4432411) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 689) (leaf 473980461859)) (.fork (leaf 4456905) (leaf 13745036271621))) (.fork (.fork (leaf 134702591025205) (leaf 141303956119745)) (.fork (leaf 57645927) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 657)) (leaf 134705544077493)) (.fork (leaf 132507192107241) (leaf 69825498701903))) (.fork (.fork (leaf 54352341) (leaf 4522493)) (.fork (leaf 72019286728707) (leaf 4374835)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 41877512257)) (.fork (leaf 53959077) (leaf 85214097530899))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384765)) (.fork (leaf 45501833335) (leaf 68726792429613))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1129071441495734758279226654792)) (leaf 141304224555201)) (.fork (leaf 990414902064898750246514917392) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 42334217805837) (leaf 69825498701855)) (.fork (leaf 437603017411) (leaf 846815668756377456688769843222)))) (.fork (.fork (.fork (leaf 4473219) (leaf 44535523156043)) (.fork (leaf 4506031) (leaf 72019286777859))) (.fork (.fork (leaf 35738356211743) (leaf 44025258081)) (.fork (leaf 4440531) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 95115071037483)) (leaf 4555235)) (.fork (leaf 693292364427837485998026178580) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4571523) (leaf 56711925)) (.fork (leaf 68726792233005) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 476799378221)) (.fork (leaf 130) (leaf 451026428647))) (.fork (.fork (leaf 53330676293661) (leaf 58384657)) (.fork (leaf 4530727) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 437468783299)) (leaf 87421443301511)) (.fork (leaf 575) (leaf 54628696190))) (.fork (.fork (leaf 56679153) (leaf 4276563)) (.fork (leaf 4440461) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53582199)) (.fork (leaf 1158785629363652716749034520660) (leaf 102814740275227))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 54483429)) (.fork (leaf 46732801122309) (leaf 123708011454617))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4227381)) (leaf 1109271653573455062324326301760)) (.fork (leaf 113809185431687) (leaf 119311039013063))) (.fork (.fork (leaf 128108608430249) (leaf 68725987057741)) (.fork (leaf 767577834835439090877182820374) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 123709622067353)) (.fork (leaf 56908557) (leaf 39058595863))) (.fork (.fork (leaf 123709085573265) (leaf 1129071441200555326253214793800)) (.fork (leaf 4587989) (leaf 113810124972175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 127005338427527)) (leaf 70927023743073)) (.fork (leaf 70926889607261) (leaf 132506252353681))) (.fork (.fork (leaf 141304224686273) (leaf 62129722466349)) (.fork (leaf 69826572574767) (leaf 5218508)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4301323)) (.fork (leaf 11545476112387) (leaf 141303956250849))) (.fork (.fork (leaf 53565813) (leaf 4456897)) (.fork (leaf 35736342749201) (leaf 4505991))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 132506789159081)) (.fork (leaf 57613155) (leaf 43433863553039))) (.fork (.fork (leaf 4571561) (leaf 4440517)) (.fork (leaf 4301323) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 85221614641283)) (.fork (leaf 101716973494325) (leaf 4588003))) (.fork (.fork (leaf 42686259806) (leaf 1178595087880760525202285363292)) (.fork (leaf 4325661) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 135805726941411)) (leaf 130304007577645)) (.fork (leaf 55528894341157) (leaf 54319569))) (.fork (.fork (leaf 107213323526147) (leaf 54431396159491)) (.fork (leaf 101716973658265) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 807196751205625974773244248070)) (.fork (leaf 4325697) (leaf 4342045))) (.fork (.fork (leaf 109411004637315) (leaf 56498907)) (.fork (leaf 52229017165851) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53975463)) (leaf 52231030431771)) (.fork (leaf 68727060930605) (leaf 53328528793617))) (.fork (.fork (leaf 100616656707719) (leaf 55777923)) (.fork (leaf 55401045) (leaf 123709622460617)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 57269049)) (.fork (leaf 861672762837928402911926845516) (leaf 101717107974297))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 13745036271623)) (.fork (leaf 136905775440087) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1105924)) (leaf 985462536780692576485103419406)) (.fork (leaf 4276565) (leaf 99513654517813))) (.fork (.fork (leaf 67627952005219) (leaf 467805692693)) (.fork (leaf 106114751783085) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46440415236)) (.fork (leaf 1188499817268455153417153937504) (leaf 4440541))) (.fork (.fork (leaf 53017886822) (leaf 18143619719177)) (.fork (leaf 134702322458677) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 911196409186092209084383756336)) (.fork (leaf 55761537) (leaf 96210421899279))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 114909770817679)) (.fork (leaf 54303183) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 136904835915977)) (.fork (leaf 55530505150469) (leaf 26))) (.fork (.fork (leaf 4227457) (leaf 55417431)) (.fork (leaf 4456961) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 99517815234611)) (leaf 53330676293649)) (.fork (leaf 99515801968661) (leaf 43354087511))) (.fork (.fork (leaf 88520417992845) (leaf 130307497681093)) (.fork (leaf 52883652708) (leaf 4489633)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 106114751766697)) (.fork (leaf 437334549187) (leaf 4292929))) (.fork (.fork (leaf 18143082831881) (leaf 37933755179011)) (.fork (leaf 137997233119347) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4489665)) (leaf 250)) (.fork (leaf 58022805) (leaf 679))) (.fork (.fork (leaf 4407775) (leaf 4440451)) (.fork (leaf 822053845287203943693542785036) (leaf 4358445)))) (.fork (.fork (.fork (leaf 673) (leaf 4506063)) (.fork (leaf 935920755438411884356153589818) (leaf 466060649233))) (.fork (.fork (leaf 453979579121) (leaf 4342033)) (.fork (leaf 1084509830362490931464203714614) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 136904835899561)) (leaf 55958169)) (.fork (leaf 53332689936415) (leaf 124808731320451))) (.fork (.fork (leaf 16079800114231795843) (leaf 4342113)) (.fork (leaf 80814775779332) (leaf 4489713)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 4268551)) (.fork (leaf 16079734143533146123) (leaf 7147429601283))) (.fork (.fork (leaf 132503030849709) (leaf 451160662759)) (.fork (leaf 123710025179351) (leaf 88521357615247))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 871577492225609516479488393296)) (.fork (leaf 4522497) (leaf 66524816023605))) (.fork (.fork (leaf 4571585) (leaf 66528306044981)) (.fork (leaf 4407703) (leaf 58219437)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 472369652513)) (.fork (leaf 91818818592899) (leaf 52642485))) (.fork (.fork (leaf 100617059377319) (leaf 822053845287203942044074016780)) (.fork (leaf 464315605771) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 5 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1158785629363652716749034913876)) (leaf 58384685)) (.fork (leaf 647) (leaf 56335047))) (.fork (.fork (leaf 99509627953203) (leaf 1109271653573446052925511303232)) (.fork (leaf 85214231748619) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 4440493)) (.fork (leaf 464449839883) (leaf 123709622395033))) (.fork (.fork (leaf 40132468775) (leaf 80823165411331)) (.fork (leaf 99509627953173) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4587999)) (leaf 99513654485013)) (.fork (leaf 131403384741935) (leaf 4407687))) (.fork (.fork (leaf 62127843418129) (leaf 4235779)) (.fork (leaf 940910596906454227163330347068) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 601) (leaf 435857973953)) (.fork (leaf 1030033819615609698666218127392) (leaf 132506789388489))) (.fork (.fork (leaf 56548065) (leaf 64328208916533)) (.fork (leaf 443509318355) (leaf 56302275))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 56515293)) (leaf 461765157637)) (.fork (leaf 58384725) (leaf 51132995575837))) (.fork (.fork (leaf 435992208065) (leaf 53002939)) (.fork (leaf 4342093) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 120409073868827) (leaf 463241732871)) (.fork (leaf 76425118900227) (leaf 4391293))) (.fork (.fork (leaf 96210421899303) (leaf 442032743119)) (.fork (leaf 124808194449539) (leaf 58384737))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4555257)) (leaf 599)) (.fork (leaf 53823291506) (leaf 4571553))) (.fork (.fork (leaf 4440523) (leaf 47245819920)) (.fork (leaf 5014110) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 4522401) (leaf 70927023808625)) (.fork (leaf 140204713140347) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 469013799703) (leaf 51272843340)) (.fork (leaf 106114751766673) (leaf 69827109511223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 1228113899115955198962762645616)) (leaf 4210999)) (.fork (leaf 1134023806189555049689116655690) (leaf 4456855))) (.fork (.fork (leaf 4227393) (leaf 140204578398331)) (.fork (leaf 473846227747) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 106113677910169)) (.fork (leaf 52212482138) (leaf 29139004497941))) (.fork (.fork (leaf 136905372803241) (leaf 4522487)) (.fork (leaf 54876693) (leaf 99509359386645))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4292895)) (leaf 4456953)) (.fork (leaf 136905775308983) (leaf 460154348287))) (.fork (.fork (leaf 70925010280529) (leaf 99513654485043)) (.fork (leaf 35736342732817) (leaf 58384671)))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 124801348558915)) (.fork (leaf 123709085196433) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 72022507954179) (leaf 817101480593356630685620125706)) (.fork (leaf 4407783) (leaf 53331750412305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 53332287348761)) (leaf 114912858284231)) (.fork (leaf 134706081079523) (leaf 226))) (.fork (.fork (leaf 119311441764505) (leaf 460288582399)) (.fork (leaf 4309265) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 72018749874179)) (.fork (leaf 85214097530891) (leaf 127004935774343))) (.fork (.fork (leaf 88521357598865) (leaf 1193447346517305449837751713954)) (.fork (leaf 57088803) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 26939175854089)) (.fork (leaf 132503030833297) (leaf 70925010329689))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 42414448713)) (.fork (leaf 54494462076) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 136905641074869)) (.fork (leaf 4276533) (leaf 40266702889))) (.fork (.fork (leaf 113811198697607) (leaf 53328528777233)) (.fork (leaf 4440557) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 455321920243)) (leaf 4358525)) (.fork (leaf 57662313) (leaf 476665144109))) (.fork (.fork (leaf 69826438094895) (leaf 990414902064898750246649135120)) (.fork (leaf 665) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 5218380)) (.fork (leaf 58384693) (leaf 4309323))) (.fork (.fork (leaf 57056031) (leaf 133)) (.fork (leaf 132507192058031) (leaf 69826975031351))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 473711993635)) (leaf 56892171)) (.fork (leaf 45636067449) (leaf 26941189365801))) (.fork (.fork (leaf 96214717030447) (leaf 53746059)) (.fork (leaf 4522421) (leaf 1218209169838954549289179250796)))) (.fork (.fork (.fork (leaf 4506095) (leaf 35737416605713)) (.fork (leaf 101716972740661) (leaf 441898509007))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4276531)) (.fork (leaf 107211175518211) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 54499815)) (leaf 58383297)) (.fork (leaf 95115071037453) (leaf 47782756376))) (.fork (.fork (leaf 57285435) (leaf 26941189365777)) (.fork (leaf 80823433846787) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 54680061)) (.fork (leaf 100617059360903) (leaf 67627683438643))) (.fork (.fork (leaf 17043571204103) (leaf 134702322065461)) (.fork (leaf 965653078595662189055595044870) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4210991)) (.fork (leaf 439213826761) (leaf 53689057392))) (.fork (.fork (leaf 58384741) (leaf 72022508003331)) (.fork (leaf 99517413531813) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4555191)) (.fork (leaf 4506001) (leaf 4358523))) (.fork (.fork (leaf 461496689413) (leaf 4555189)) (.fork (leaf 136904298930377) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 10 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 89619258433539)) (leaf 141303419347153)) (.fork (leaf 54430859288579) (leaf 440556167885))) (.fork (.fork (leaf 119311307448517) (leaf 14844413698051)) (.fork (leaf 635) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 89620063739907)) (.fork (leaf 4227405) (leaf 54712833))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 106115288703145)) (.fork (leaf 58384717) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 55531042086981)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4489725) (leaf 96216999387271))) (.fork (.fork (leaf 139104664330421) (leaf 4588013)) (.fork (leaf 122606352326811) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 1242968575382764907674482425974)) (.fork (leaf 4424105) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 792339658304644129070137147424)) (.fork (leaf 35737953542169) (leaf 4211031))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 106115288703129)) (leaf 653)) (.fork (leaf 53330676293663) (leaf 116008879808643))) (.fork (.fork (leaf 56367819) (leaf 124805778268291)) (.fork (leaf 54532587) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 24740957888517)) (.fork (leaf 458543538941) (leaf 140204578824415))) (.fork (.fork (leaf 107211712913411) (leaf 4522489)) (.fork (leaf 138001394393243) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 54122937)) (.fork (leaf 4432411) (leaf 123708011454623))) (.fork (.fork (leaf 4506083) (leaf 1228113899115955196763739390064)) (.fork (leaf 70926620696633) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 4506097) (leaf 38655893521)) (.fork (leaf 57039645) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4334095) (leaf 1064700371882249584611865968686)) (.fork (leaf 46843117578) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12444e24a3b8642271251cc9c70b5e271251bc9c7059e271251ac6d5138928ce4e28447138d28c64e28797138d28be4e2862b138d28b64e38387138928ae4e280a1138d28a64e287ef138d289e4e28557138d28964e283ed138d288e4e2881b138d28864e2820b0451287e4e28621045128764e2821b138d286e1c989c4943302ac4e24a178ff2271250ac2891389284e34b89c49423152c21d847503de1d140904a0f93aa03f2506c94d12a22562505c2dd084926de4db89b3106a00bc241825b04ce07f40a685991375272632889c511ae234c4e449f58586248448e89171272187c3fd849310f2279c2bc89f507fd281e4f589e508821b3c3f280990926204c4e04a098e5e158c22789fd131e262c24c8383141226cc41a89b7131e07f40a68599052e26ec1c8826705a6120c1db820f0206281a504c25b005e0c5c1078267020623744efc31b13be06aa503c421035527f6380898f13f928160c789911407079c0d54a01932227fe38089fd8ed606aa4fdc87110ee21ec43e85dc93f31f944fbc493102527d63b283549273279416180990c3e169c2498509102624e44f9c1e113d927c626584990706237418b826693df1e5427f822293db1ed44f6886b10da1d4c1ff8069076127b64d886fb01921924034875310e60ffa4f5c54f13cb06cc4f4c6ad03c21ed44f389e910da21cc4f249e993d208f42fa86ad053607843fd806912320ffa4f4c0c907621bec4d8886b0ea6244448983ff0ff6149c14d85f493cf21bc43a89e5905626c43a989e38c921bea4f0c25b062e0e0a4eec9b7035a0234364870d0c0e209c3fb844f13ba0cd426a83bd0b3a186407a8235131e06ac1338483041e262c081831b13bf108432649dd936e0e4416989cd0206083c241826693b721c443b85dd02d1276649d89d293ab0e0437a8455072e24ec08e805509b219844ea49d78e02132c3b5864d13952756425802b09ea274e28488a1043927464388877105626c43a980510df619244e7c35507fd273609783b70a5610844e5c31b131206aa4e4c1e300a5271e3d889c2938b14944e1c60906cd27064e088a1043927062848937043a228c3fd49bf86ee26f647e8612937723fc48089b986ee268c30949b78fb626d63bd89b3906a0ac24d8c58f095526be35f845a935b184422d49ab88b6145c0b849a988b608b40b849a788b602ec0b849a588b61bb40b849a388b60b9c0b849a1809a14524cfc8250a29267601b86369337202c31b49998a3618da4cbc2370c6d26560608636932716dc31b49918c6e14341d0498f8c6e08841d0498d8c6e02bc1d0498b8c6e1ff41d049898c6e1a741d0498788b6062405c498588b60be405c498388b6004c05c498188b6215405c497f8c6e18ec171497d8c6e0e9c171497b8c6e02fc17149798c6e1bc417149778f9614524bac0b90a72116a4b9c0b9049a116a4b8c0b90cb2116a4b7c0b9077e116a4b6c2770a2925ae342851492d30f9c28a4967820a14524b2c73f0a29258e24d851492c306ec28a495f8b9a14524aec32b0a29256e023851492b30c6428a49578a2a00cc11449558a2a0a4411449538a2a102c114495185c61f6431b494f85c614fc31b494d85c6096431b494b86be02e24a4c7bb0171251e05c80a70dd5251605c87f50dd5250e05c85610dd5250605c82850dd524fe05c86930dd524f605c83f90dd524ee05c81110dd524e605c87510dd524de05c84a50dd524d605c863f05c524ce05c80c305c524c6171878b017124be17184f3017124b637c82e2925711a4171492983160b8a493c2fb05c5249600a82e292470b8c085800092430b8c3a38000923f0b8c24f8000923b0b8c0df800092370b8c2e8800092330b8c1978000922f0b8c0248000922b0b8c40f800092270b8c2c3800092230b8c1538000921f0f540b8490d901205c2485c05d02e124261198170920f0e940b8490582e216f422d490385b605c2480c1710736116a47fc171051a116a47ec1710d42116a47dc1710d5e0e8247cc171083a0e8247bc17102560e8247ac1710ece0e82479c363045123c603c822891df1f0c11448ed8a6608a2475c24b045123a632a822891cf18b41d048e5874212a431b48e383960e82470c3a1067218da46fc3a109ae18da46ec3a103e218da46dc3a10a16000246cc3a1043e000246bc8450451235609a822891a71dbc11448d1899e08a2467c7c10451233629782289197092411448c98c9e08a2463c22900b61452462c2290f561452461c51904512306114822f0a2922fe114845d0a2922f611481750a2922ee11482e90a2922e611488630a2922de11480b30a2922d622586ea9167059437548b187161baa457c8210dd522b63758077017122ae29886ea91531bac18380b8914f1bac00f80b8914b1bac15b80b891471bac36180b891431bac21a80b8913f1bac1fe8000913b08a414c85149137048c11448998ebe08a244bc4bf045122560ee8228912717b41144891869a08a2447c0010a3e1baa446c7bf0001222e29680009113166c000488785660002442c6bb0001220e00083cf05c52206000871f05c521fe000848505c521f6000803105c521ee000856f05c521e600086a305c521de000840905c521d6000875905c521ce00084b705c521c600081d705c521be000834305c521b6000805905c521ae00087a905c5) (ReplayFast.packedGroup 6 0x2aa44a3829716f62c843378b6f03b22dd401a8b85169e19bc2f08961011a1b243868b7f063614ac1698391066a1dcc0908b871366096c18b8266970f0ddc53c8aef0eda2a045be4b85870612643974b838c8a1ccc4e14b818e662de44e186730c8926e61b884e30d7226e25bfc5e112c2099c18b825b13660ddc53c8aef0eda29fc5bec0ff0e4a08542a14b7b811a1b243868607104e1fdc4eb844e96f3235c4438889110a21c443681c109420fcc12e81ff0e9a01043b48b779536175a5bacb51169e0234364870d0c0e209c3fb801b0b620e44295833506361dcc090805716471eb45914b738eba2dc65978b62925f24bc52c4b6f96a62d445a78219038e0234364865709aa0cd41c882d3003614ac01a8b6f06352db646b8889110a287c4618b6d0eb62a6c3be832709912dbe04686c90cae109c09087ad10022c8a5b6c8d71112221450f887110da230c1a2875b04ba1df43a683270bae13225b5cac304cd2da6312866e96cf09542d349e193c2099a5b2c66b0c8a1ccc4e14b2394be2a0c3638b2296c72be44f489e70c5d2d8610a87f296bf2af424c84e307060f342d44b5d8e022d6e2e485fc96b30e0c24c4b578cd212524f3ca5d13cd2c864db84fb1641271654989c4938f1fdc41349c586a617c44e28107138d2d5655281a496a721645a8c245169f04bc592cb25136e083a5a6ca3b09592d2e14181c293b30ea416c86310d3e0cfc0a187d5109627625a4c4d501ea0ef45a3c59d0c3127661c084f5005627625a2c01b00692d0e04686c90e1a181c41387f705a616c41c88035066a1dcc1968120968313541de4b3f80862cf6587855c96771b24227870d0ac6181c19a88270ee61a5409086db065a00d259cc7990cf92cde2248588966b201c533857096670e5c08e805496630c0c09849e1934a0ddc39789b313c21262597c4e115f924d649a897f130a05da596c0d10f352cae30580b1095e20ba594c44f0fed2c9e326844e964b040c3974b2380be208c589cb130bd12c8624c872e963f21c44c5898d046a05a424685eb15f92b4e45081810f4202c449d84af0a1220bc55d860b078d2c764db84fb11ba1a543cd8b1d0d2a1e6c0c789b709f623740f38ad30e5d2c7639781ab15a626242fe80d106352b4e24c85c913ae189422785a90fee0f3414b89a513522b4a58dcab30769281e03082f10a221ffc0e8859306d6281a58cc82b0ea52c5e38686c8962b11240b94b138cd20a0a588c33d0c792c3e16e873a961b010c4ab816a961729740b64b09934e26ac569c3770c262af42714afd95fa21bc57c8493127e250c5694b07920a0d1a581c563089e1c042fe85c90fd2213c1e68b030c262af456184e309960ddc1db89a505a60e4414b4b058dfe22fc1204b03934626a41bb829713660e4412d82d3062e0edc1c18499099524de1d485bb02f924e64f289390b4e1fec49b85089603010c3374aff91ae285c3f581c095fb2be424989d501fa1bd422a8397023a015426c825513821d94415893f1286273c5694afb93d61fea57cc6f508aa0e5c08e805509b2095416187e50c3e169c4ec4af792220ffa57ac4930c3e0872579c441157627944ec4af195ca1cea577cab30eda140c40b49e794e61b9a4e7c879139e279a576ca47047e194419e49c1858615e419184930fca187c2d389c095d713843734ae98e66270a573c917123a27b2572c2dd10d12b8e181836c95c311242324adf934219ba56ec64513852b6e33481a895b321a416e885a93eb00e42f586f508aa0e5c08e805509b20c7411a8917123a248449189ed02d2078412a82c3127627e410e861f13ea124c45388130ff527e645088a30a121fec2d389f895af1f942494ad581c20b0c4f2861f0882169c24983c70a1205a4453891515a71fec4f689eb90260782503c47f140e1c540ae89ea940f281c0b481e115a3245448d89ec959f262c4c78acd863606ac3b580d095970ddc13389b304b60c5a564cabd0c252b1e11a8ac59316263c4ef4ac383fa096c18b838309321cba560c3cd09c60dda55fc1ad011a1b243868607104e1fdc22784cb13fa0edc1698391066a13541de859d0c3203d411a88df13ad2af641a8598936726cc0a649b5936a022255dc6cf13d5279604c89e493d31ce44f449c383e6270a55cc0830f9d2ade29e824e956b196c1e14ab381b61c42558c47d03412abe1878026955b210c2d14aab85821b32554c43f02b12a9e3c484f0954b081c30d4aa386fa0252550c7e10a992a7e1368678953b0f7407c4a9b863e00ea54cc8110aed2a5e20a8124952b1d842614a9386a20192548c0c70ded2a3e2338186951b0bd40084a8b90a216b2544c2cd0da52a1e3ca84fe950b084c3144a838886271a540c15f138d29fe3c889c694fb13dc4e34a7b8b1e0d2253cc9c706ca14524bbc977138d29de23c89c694eb06744e34a738616271a538c83f138d29be2cf89c694db1b2c4e34a6b887a271a534c239138d299e4e38641138929964e383ab1389298e4e38183138929864e382f31389297e4e3860d0a2929764e3836f0a29296e28e89c694b3163c4244a578b1e0fc41714a558b8e2712529c3251389294601f89c4949f20544e24a4d8af62712525c29d138929264e280290451235e46b89c4948f27142d28228948b1f8c4e24a438cf62712520c3df138928fe39a89c4947b)) (q (ReplayFast.packedGroup 6 0x22c5b98b7e95df080c0214b7d94f225843b68b7d15dd2eee132804a965328042274a7f8d2a1e6c502842f171629fc5b5829714022ca25e0c4d1093a104404580c50f0621025e1c42f03fa096c0468bc311fa23fc2f3883d077a135419a8563089e1c042fe8bc1052e0e445dd82d2978710bc04686c90e1a181c4138b8b139a0cd426a83bd107a179a5e0c9a9177f184c133872f0d722e062e4837117012ef621781fd04b60c5c1334bbb876e2dbc26549cd96d6132c1db82d30ac60e4422782970e0229fc2fe4b5196a2006a4dbc9b709f52c9659289cc96a72d4c10c4b4f969e14aa5dccb2508412ede1508bb595e208925d9cb2511ba27344a3829715a62ec41a5862f172a209c3fb8b8b176612d457f4bb38b621a1c01a4bb1835a12f44ec887110de27a41f08af90bd6123411a892115f62b9a566c98d13222b324dcc42f13712ebe24c872e97372e6c38e4acf91ba2b3a562cb2511ba2b125ccc8dd131a26445c9831b03560d2c3b58b9913e92eb63f4884f04cd2eae4c5831b0e5e099c0688ba9909e17f43f485c8974f277c4114ba5846a2e8e24685ea974329cc3c989630a6a1b9c5cfc6b5173b0f8c0014b93923624544f681e1123e06043d080b1127612bc4fc882f0c1603824fac87113e9243655685a1121a067a5bfc63d02a20cf25abc72b00952dbe1338ac78e5e0c5c5ac49df871a2c543d24a7f934a2db61bb82670e5e138c2e48b81879a2dee42787e896930cd45a44b838b921cba5b2cb250e1e11dc3418275150e22144388b6517062dec39989c317021914313867316da231c4788a7f089e277c0b48ac7091a17ac5b749df964a26344c889de941b04cc5884a7f8d0621c453f868304ea2a1c442886f091a17ac4ea8b6f02d2245448d891f129e27b43fd81e110260f84317895b13ce17043f8896f0626121c52c8a0c94ff08d4491816915a6251c1a582971677271c5ca4ac393fa2b0c1334b95835a12f44ec887110de2e54246831d0bd6284459d4b95846a245c4908ae715fa1fec0f085eb102600e41f08a110c5d2cee57c89e90c5d2dee5928b83143e2214443847703362d945bd870f0e66270c322867317022db43f5862711e22cec5ca8b53169e2d4439989c30c8a19cc04686c90e1a2e0c50f8885110e11dc0cd8b6516f61c3c5c08b6d15521fac46388f111da29fc59d89e113ad29fe14b8b4304320edc29581c709960c6c5908a5f0cde1cbc133896109320e0c18b825b13660ddc53f86c716ae2dfc19681d9172604825abc03500360e4419a84d50ee6195c09081d90f5a140c02b805f16ae2c025cac9cd13ae2d0c5af829696af2d5c2f44b93884e195a5a2cb5316a208640e3813f077a14dc26a81d9066a2dfc5a2839096772cec0464b9b8c262e4635c860e9707287c442888708ee066c5b288d711122e0c55186270382128408683f304ba0dcc0ff8699045612e446188f1172221c44714b9191ea23e40024b79814a2c7608c82e49703066c3878b8097072c945b2819b0e1e11dc2a8887117062c7446e8733138619143398b6d16f2231c55487eb172208d448b892312f225ec4bf898b131e05a418d81ab15fa251c21085eb052e19345a58038963b22140cd8871163a23c45cd8aff0942097434c88e297372d3c58e88ed11e2231c5c18a1f110a221c23b819b16ca2dec3878551150a21c45cd867316f22aa45c88235122e248c4bc897b12fa25fc4c5816906361cbc133894715fa14ac14b8a090bd60cd401c854b08762d2c4fe8b21093219bc1c1831704b626cc1bb8b9301b20764281847300ae2e541984b9b8c8a1ccc4e14b9981a2152c3cd843b172f0a1c23a858b00f92e561e48ae30d192e4e53c86070ee6209c09087f7166a2a042d88489006a0e243b6825f0e492d2e2a5843b08ea01f42c58287089e1b6c3fb8035104e181c0f780d9024207645a58b3497231a0c13a8a87110a21bc24685eb1722275448a891b123e25344a7895113da1fec0f0881307c218bc4ad89e70b821fc4189848714b225bc4ac4b9182d22dbe57e8b2f15f224444f4862f14ba256c4f385c10fe20c4c2438a59171f25bc4ba8958926b2a8449a4b1d963a19cc322873313852c7623b8b650e1e2db25c1ca1f110a221c23b819b16ca2dec46b8551150a0234364870d0c0e209c5c18b8b096a101c46188c711da1ccc4e186450ce62bfc5928901011a1b243868607104e2c74337896111ba27341698b8f16be0a5c3fb839116de113c2d8833503b200d43b985030bc20484591831b0c9a10840d5872b0c2a2c0459e804a971f19bc4b0808d0d921c3430388270d2a1e6c4eb844f0db6158c3fb8035066a0a5c26a87731306261c32b812103b2140c2f080e316460db418d827f01a206d43b58b010c2a06aa5c1ca1f110a221c23b819b16ca2dec5c14b8d85ba15725afc901134a26a41bb861316be1cba5c5c6950f3623744e58901170a113c3fb8297134a26a41bb86130e5e2e2635c85c9170f183c3f4871d0da1272e0c785fd03ce03444e54b8593760f342d4838311ba275c5bac4990e5d26ee217837109c61ae44dd4b4b83521fc44188b4a96f7235c47984fd1186070425c85f907e52e0e5b288d7033611dc4428a1f10e22e0c57f84a107e609740ff86990972230c47888e297072d940cd870f08ee15445c1867316da231c47888ed16f2) (q (ReplayFast.packedGroup 6 0x230c2f284b9080e1f740ff8bed08020fcc0e08aa9013e08444848ba102d22b4c5d8834b0c5e27d44ad8a730a9610ec23a807d0b160a1c5c0848d046a25e44bd897f13fa2d2c2278b3a97032b4c46b85eb03b62dc4588886912ee2a541c4885b12e21b7c3c9872f006a26ac36d861304ce1c0435c8b810bf930264a3829710e230245fd8c0102d230142468235158a113c3fb88270c0e28325fdc947052e2fec0b4887117fa23a4504848d046a262c18d8a0d0c0e209c3fb844f131e19345dc81aa94132fec0b4895b0bd62dc457e88c70b821fc42438313141130264a38297112e285c46b8a1f10e221ac46183450bca12e4203825d0fba07fc2a487df0d521a6400387b907e6070460488f711f224045c589bb104e0f3430385a907062ebc5cc816915a62ec41a5862f13ea256c2a5843b08ea036403e81d90b16013c143879b159e08d424685eb165e2bf45b880ef05be122c13f8647075e2a24406841116aa1c8c0d888a115561302604c903181210bc5b58947052e21c45698bb1069618bc4fa8a5d12b629cc2a58bf315662c6c0668aaf157210cc360822510d20e2442d8c0b09960edc22785b113fa00d411a848d03b618f44bb87930a0d302e3fb88270c0e1c3415f85e6981305a45c98a7f0696209c4fa86070a961c3415f85e69743251c14b88d710e221bc48a891b123e248c4a6894f172628044f687fb046a0d2c22781e1091a27d43fb88130bd6076c2a5882713aa2c4421d83e108ea18bc03e81ef1422162c090828714b61b6c5d08034980f251c14b887110de245448d891f12462e4c50089ed0ff608d4397834b089e078424689f50fee204c2f5854b104e275421d860707c211d406c862f00fa0764539858b050e1e6c5f78a050c4a1722602c1690bd6231c601c95b16e217043f884870626282457e4c019202251c14b8b990e5e12641c185a916120f32506c70d17cd2ffe360863c97cf2b4c1a589f50a960afc2f34a099222256c52e889714b22e3a5fdcbfd128e2e4c1a589f50a96099c3978297087611d403e858b050e1e6c4748bfb062e0e0c24c8acc97f7096c4d98bfa97fb231c4a3829710e221bc5fe88c7128e21c45d8862f14ba256c5398a09066a13545f38bef17fe11340a98779044a0b7c13f813114192ffe5908ad3069627d42a58947052e179c15f870d0c0e209c3fb89ff089d2f9e569834b13ea152c0ec8657057e179a5fec169122a246c48f8923172627b43fd82350e5e099c1a581e1091a27d440985eb0a96275421d83e108ea18bc03e8a730b160a1c3cd8a050b922ff42a58be7066a135432b82bf0bcd2ff60ec8bef0c4a0c5c12d89b317f7269c1bb4bf9952a125c36f4bf7934e0dda5fac97912f6174a506c97112ea1332504c95b15a60a5c46b89cd0722282421782d3046a20141db848d09962ee42f581db16422dc4337886907121cec59281ab071e080c397832913e22ae4506825a97df2fbc3374bf3928e0a5c569834b13ea152c5d8862f14e610bc5b58bf311ca2fd421789cd066a135432b82bf0bcd2fd60ec8bf10cde2f8441386070e1a0afc2f34bf390e2238a5f8c95b14ba015c23985e7044a0afc2e082e50e1a1fc43cc86070ae6029441387f7089e27f44ff872b13be012c08f8a7a97df015c5da4bed977a0e0c24c872e97d7237404686c90e1a181c41389d7089e1fdc4a3829697d3280422787f7128e0a5a5f3cbe705a6158c1c8844f052e27845004be793220edc5dc81aa97cb2a8c4324be3907a179a5f0c42f177a1a543cd818f00da18945f089a506ee099c39784e3008a0f345ee4be1852e1fdc2278bdf8e022e0c2fe4bdd909e026a5edc08d00ae179c0ec85371079239e26888e710812f6647189030aca12cc0bc4bd7889205ea5eac4d5066a0e4459282d297a720f42f34a818a6e195c2ce84d50c320cd407a8a090469239e0628410936b278414b83bd09aa0cd41c882d3076e2ee45e681c7027e14dc0ec842716422aa446b866f12c2140c4da82790242239c0d5872f04ce27c45818a8104b526d64f08297077a135419a839105a60edc5a789b5168a2d624dac31b0e5e27c412d89b3134e0dda473c9e1052e0e4459282d293bf2974395877902a6277c2e94bb592b629742818473176a010a5e0c9b304b60c5c30388270d2a1e6c0c7806d008a2ab4553809b0c4a213c2e483cd0a8217f42718701157a113c3098563066a17643b98bc102412f164fe844e97a3132c1db88c7011a1b243868607104e235c4a382970fee2d0c55f844f0b6200d4343862f13d22be43ae8aef17a2256c52e850308e62ed45e24bd197a2235c577895b14ba0fbc380876b0bfa2a9c4eb8a5511ce06ac226872b0ef2054c133872f0f4a172416f88690c4a09fc1c4831706da0f5c42d825b136a1c5c07881fd1366022c06f83c50e6e2ad455e8377055a184c53c8a430a0e2dfa5e8c66f11d2275a577ca3714de2bba5a4cb4904692f3e26583b705a6195c26a83350722251c14b4bcd81522d4c1698297076e27842654bcb89aa195c0ec4ac7936a2b1c1334b5996b21cba59fc44d12c22cfa5e4c08b06ee26cc2a04b758b520e0c5ba4bc786ee26cc12d4bc5956611cc0214a0d936628341bb4b738bde29a259fc72b0c2a2cfc0254aef895a18f2540c9b306ee29e45408aef092a1cec3f8838907a221a439286010266) (ReplayFast.packedGroup 6 0x2f8c5fb84b5080e238c0e080eb1216230a5f1cbe3077223344a3829717260d2c4fa854b087611d403e858b050e1e6c502872f0b921fa413a886f122a21c44918235091a17ac48f87fb123627b40f088130d0627541f0862f14e6256c4a7894d0dce21a41c4885b03b62d94543889711ae287c600826716d6213c07583cd18121dd44b789a716120ddc06e89b309c618f412d842f17860c5c5b784071402230c36d88c7006a16546034b6b928e0a5c5c9834b13ea152c21d847500fa162c143879b140a1cbc2e487e904ce213c1e68b6b16ca2a1c4668897128e246c48f894f10e2248c11a848d0bd62e4c0ed868310de1fec48a89ed03c2204c4ea83e10c5e09d4539895b129a1b9c434838910b60a5c1a589f50a9610ec23a807d0b160a1c3cd8a050e5e17243f4884f079a30243ba8a9f17c6091c1dc873b131a15444448a1711ae12d440281c1134e0ddc4d9825b062e0e0c31284991402113c36d87f7104e181c06c81d912de2c245ff866f17e211cc2bf87770c4e2ae45d04b6b885e138c4d3837697ef11d403e858b050e1e6c502872f0b921fa447f8267109e0f341b888fd0d7226ac30948e391fe099c47e8897142e235c25a88050382027c1088909174212641c1831704b626ac4714c01852e24045cc8499070616a458483cc97ff16545ff4be38e5e2e4c1a589f50a9610ec4a38297112e285c46b8be311fa23fc60084b5038213f456e8a17112e235c25a81c11216101c3418275143e233456f88ff04ce23f4437891510e2248c11a848d0bd6247c3fd891b13da078440989d507c218bc539895b129e253437388690712216c16f827f02622e4c0ed8951112e285c46b84b5100a07044b8809f042224242668ba1162212644bb8a950706114c18b89ad17d5300623a807d0b160a1c3cd8a050e5e17243f48267109e0f341b886b91356184a5f1c27510de24544388923046a12342f5891f0ff6246c4f681e110261a0c4ea83e10c5e29cc4ad894f129a1b9c16f827f026225445f18947052e2e4c1a589f50a9610ec23a807d0b160a1c3cd8a050e5e17243f4827510de24544388923046a12342f5891f0ff6246c4f681e110261a0c4ea83e10c5e29cc4ad894f129a1b9c434838910b60b7c13f813103b62d945438897142e235c50f88cd1802099c5fb884f079a30243ba814716d612d4203880503822fa400c8ade97ef251c5c9834b13ea2fdc413854b0c0e1c3415f85e697c725c40f44add891e2b725f5c25b11c7184c55e81fc95bf03ac4614b6b928e0a5c5c9834b13ea152c21d847500fa162c143879b140a1cbc2e487e904ce213c1e6842f177a2dac2718625180e2b7c1bb4bf784ce1cbc14b87f7089e280424c8383062e096c4d98bf6978f269c5e38b6e97d30a5c23a807d0b160a1c3cd8a050b921fa442783cd12a2253c46b8971134e13341bb89b309c6096c55e83170706189424c8a01089e1b6c3fb88270c0e03640ec85030db219bc309859512de2ffe01a8bc317fe2c425e1ca950f261b7a604c5e3085e138c4d3837696cb2d9424789c30c8a1e0433584310ce6066c3878477150a1a0c13a855111122a1c44b8a1711ae287c4388c0916ca123c4e186450f0210c4339819b0e1e11dc542868304ea154444b8a1711ae21c45e18be911fe23bc48581c10942097434c88e297d32fa44808beb16ea2c241e64be997d22f8c5e681c7027e023444b8a1711ae12d440287a70dd20b840e08b5317a22f3c59089e1052e2f6c33788e917aa0ef441e85e6979f2a9c5e681c7011a132c1db82d3179e1d2c2f3883d077a13542138335094e158c4e683910b622af414b8035135209e430981210866239a5e7c4cb076e0b4c04686c90e1a2f3c3a581d900ae179c337883d077a135419a8563072216c414b872f006a26944d4827906ee2f041334bd1811a1b24386887117a2278414b8ac7136a23a459289dd0e5d2c9630388270fee2a9c4388b2505a616c41c883350bb21dcc5ec8ab311ae21c434383ef0c5e022c4f48af90eba29744ad8aef11c615941b981791206139c5bf8b0512ee2a54557822512e221a41c4885b08a6050436f4bd9806a09e409084d1093a10440458709108203145ec49b58d92278414b8b2115522f340e3813f118e21c43378961136a1cbc24c8383150207642818bd3077a1354213833507220b4c1db8bb9169e09e4090811f03561cac30a85d3167a2c025a7c3bd09aa0cd41c882d3076e2d3c5a8866f118e2d1401a831b13e2096c4d9837716fa298c5da49b5958e231c4da883d0bcd2f4604686c90e1a181c41388d709960edc1698bcf03b22f4413c8947052e1fdc1c88abf089e0cd43b98121023e1d1431789e915f21d7457789df13fd2d4e50b889711ae12d40e086e9118e02344a3829716a6071c09f85e7107a0ef429b84d5084e076419a839105a62d441db8b4f09962c845c08057086e20c4337803511d209e418d812114be2a0c3d6872f04ce2c0c2198b05155e017c589833097030edc2658b2117722c9446388e903562cfc3374be3811a10bc4e6833509aa0ef45f14be982d20234364870d0c0e209c133872f17d212641c1831704b626cc4d383769787225c50f88d708ee2d9424789c30c8a19ac4618407178530264a38297181223f447f8b8111fe225c50b88d710e223bc48581c10942097434c88e29703)))) (q (q (ReplayFast.packedGroup 6 0x2f8c0b48683176218bc539895b14ba1b9c16f827f02622e842178947052e2b4c1a589f50a9610ec23a807d0b160a1c3cd818f0aa22a1c397896f12e625d44d384cd06ee138c1e685a9070612645c588270c0e03640ec844d135a300a5c2c42f170a2b0a471cad3069627d44a38297089e1fdc41386070e1a2aa44718be6941b191439989c2935b2b3c1338999909e06ac3f488b78b92079a601c169176218bc539895b14ba1b9c16f827f0d12295c4388235091a17ac0b48bb10c5e29cc4ad8a5d0dce0b7c13f82e50f3202942e087f10f5e21843238ad3069627d42a5843b10d6036460188b703b20ebc2268993132e00844cc8a69057a0cc25c5c7f71716113c1338ba997521c0245bc54b0876036407781d891c71fac4714ba190e22f8c0b48ad3173209d43418947052e225c50b88d7143e12d420388050e6607044e18645174223f447f84fd1216027c48488c3116e03ac58889ad0ef2283430388270fee113c5f489fe935b251c4b88977052e05a4569834b13ea152c21d847500fa162c1438bb10c5e29cc4ad8a5d0dce0b7c434827f07121a2442d8bc3135a00d44d586db0c262af40fe825b16de132c4fe83b714ae16c40fb87f703b2209c60449ad976218bc539895b14ba1b9c434838910b60b7c13f8131152a25dc4a38297099a28345e1860708a600d441389ad0fee184c2d88abd076e07f4265825b16dd2e8625a887117c605a43418551174217ac2468235128e25fc4bd8979142e225c46b81c115522b4c1a589f5052e2dac4bf897b12f2285c44b88d703822aa4569834b13ea251c14b8ac5089e1fdc4138607141a2bfc3138bb316952dae5e389fd089e1fdc413860716d628325d0cbe302d22b4c1a589f50a9610ec4a3829715fa2e8446e890116e207dc0ec8b0901b21cbc1e686070b52209c1c187f709322c025b8cba10e5e251c14b8be302d22b4c1a589f50a9610ec23a807d0b160a1c3cd88dd1396172413a868310e2256c5b882df04fe04c45978971143e235c4808afd122e08d4246889716ca2a1c2f18775080e301446188b7099a2c241e685a90706189424c89d7089e1fdc413860701b228340ec814718012fa64d58bf197d62dba604c60701b12e660d6875d03b62bf42468917046929fe55581c3103a1a1c30e4b4d969a18f25b5caff11c7189c5ca8b4a9603275c2274c018a0619ba5d0c2750d062f8c0b4895b16e20b943cc80a510d20e2439d885b0b821fc42b982df04fe024457e8917128e20144b88b2f0dea2d9454388970bc61dd454f8ad3069627d42a5843b176218bc53982970aa2222446b88a117422494494836903ee091c28481d9157625bc4b989a7178e03641e3837704ce1cbc26586070c1626cc1db8827105e096c3fb84af062e113c2d880b10e021b8c2fe8c010b921fa4312884f079a2c241288bff0cde11cc580804b0ba6267c3a28a7a974309d43418be302d2225c46b8a87080e287c5d080eb1186231c6014ba1978e09d43418be302d2256c5b882df04fe04c45978947100a25c439788690712216c2e087f107ee121c1898a17112e235c25a81c116ca2a1c2f18775080e0a5c569834b13ea152c21d847500fa162c1438bb10c5e29cc52e8a1f174209d43418be302d2256c5b882df04fe04c45978947100a25c4434838910b617043f883f7090e0c4c0488afd0dea285c44b88d7096a07045b28a870bc61dd414b8ad3069627d42a5843b08ea01f42c58287176218bc5398a5d114224ec2848abb12de25cc4ba89a7078e13341bb82670c1626cc417825b095e0c5c05886e311c6006457f8a5912b22dac31e84ad14762fe2471c4cb076e1cbc44b88d716ca2a1c2f18775100a2f8c0b48683176218bc539895b128e0a5c5068607104e1fdc22785b10e022ffc2fe85c90c4a19bc1c789fe9743240c003825d03d62e8400c8aff028e296446188b7099a25bc4d38b8f16d618f458888e309592e860b48947052e2c2413383cd141a213c30387e9104e17243fb85fd180d2b7e12e80071205238e55c837f0c05301e380844e97f305f42ba8c0096d72a545e18453006a14a436d874f131227fa5f1c27510de24544388923046a12342f5891f0ff6246c4f681e110261a0c4ea83e10c5e29cc4ad894f129a1b9c434838910b60b7c13f8131105a2e4c0ed895116ca2a1c5f18a9d16d62334468863d12ee25c40f48bf908552dae4a382970e5e2f8c5c9834b13ea152c13a868316ca2a1c44b8b6b11fe301c13a8683112e285c46b8a1f096a101c39981c11386242c4718adf0c89301e5f68a01089e1fdc41386070e1a0afc60380e50bcd301e3ba8c0711fe225c50b88d7143e20a419b85e30fba07fc5f687490bca0a2c0e0890b013e084448488c301d62e825b5c2970e5e2dac1e68b93069627d42a58b65150e225c53f8b65150e225c2f1877501ca1cbc5c9834b13ea152c14b89a706ee2e644d9825b062e0e0c24c8a01089e1fdc41386070e1a0afc2f34b9984ce24045cc849907062fdc2d44a7f94fe209c303870d057e302407285e6981330243ba4c078c8a1ccc4e14b6b97260d2c4fa854b087611d403e858b050e1e6c50285c90fd216a4427838304ce12645cc4b4d86222d32600c67502f92fde58483cc97c72f8c322873313852f8e39782750d062e4c1a589f50a9610ec4a38297112e285c46b8a1f119a) (ReplayFast.packedGroup 6 0x216c12e87dd0efa0e2423784170b6a07944348193044a22e455784730e162c6c337808b0c4a28fc3f385c90ec617f451380d10dc20c6a5f6cba1153a09d45f181690d062ec43178a7312b629745b28a870dce0b7c13f882d17da2fe448b893b08552fe65f6827510e22f8c0b48683176218bc539895b14ba1b9c16f827f01221a245d088a1046a295c246892506d217ac28486f5157625c44b983c70c1620bc25780b10dc62fe44d589a712e225bc434838910b621c45f1816915a62e644a38297069627d42a5843b08ea01f42c582870d062ec43178a7312b62d945438897142e28343978b8b16ca28344d5897112de000c10a86b510d20e2442d887115a62e641a589f50a9610ec23a8683176218bc5398947052e2a1c44b8a1711ae178c25a88050eea07045a680e50fae2f0c01a89b311fa23fc1088613157a07f412d8b6f09960edc2d88b949367152c21d847500fa162c14386db16122f1c26583b70b621fdc41386070e1a26ca5c5cb8b11fa23fc30982670d720dc41e6884f0fd217242fe8701089e1b6c3fb8b89104e1dd430380e50e1a26ca5c5c42f0a9610ec23a807d0b160a1c3cd885b14e62d941bb84e3079a2e2c41386070e1a0afc4e58b8f01ca179a5c7ca87112e1dd42c6825d000e28341338903109e043c3f48b750b921b6c2fe870093670afc2f34bed928e2fb413a8be302d21a0c5d8862f14e6256c52e86e705be09fc0988ba1052e2b4c1a589f50a9610ec23a807d0b160a1c3cd8b650aa2225c4b88975134e26ac26689b305be09fc0c689ab131e2a7455882fd05ca1e6405285c10fe2121c1898a870bc61dd454f8a59171e090c5fa49b3885e26b44dfc3cd06e2138c35c89be935b1cbc4c7818f0b520e0c24c89ac97db21c411a848d0bd61bd45f1827502d21a0c5d8862f14e6256c52e86e705be09fc3448a5710d20e2442d809102622e845698b99128e0a5c1a589f50a9610ec23a807d0b160a1c5b28a87112e285c4508a0d127625bc4b8897312ea269c4d58509099a1cbc55d83c70c1620bc25780b10dc62fe45f6872f135625c44b78b65141a21a41c4885b10e22f8c0b48ad31732251c14b834b13ea152c21d847500fa162c1438683176218bc539895b150e225c46b85e3100a1dd404387d7169a2f0c01a86db0e0217f42e489b311fa23fc3098267157a07f412d8b6f062e1894337838f13fd26ce4a382970a9610ec23a807d0b160a1c36d8b09134e0ddc4d9825b0e5e1c042fe85c9178e099c4ff8317071e2da25f6cbed11fa23fc30982670d720dc41e6884f0fd217242fe8701089e1b6c3fb88270c0e1c3415f8b8915861dd25f6c42f0e5e05a4569834b13ea152c21d847500fa162c143879b06ee138c1e68b8b104e181c38682bf17da10bc27183cd0f36063c036872f008a09cc558827514e6256c52e86e710d20e2442d8b650592213c38e87e90c1e172435c85fd0c261c0436d8ac316e92fb64e582669713235c41483370fba07fc3a4828b03822d3404f8bc30069272e46e890113962e243094ac381ca179a5baca0d153a2a1c44b88d710e221b43ba858d10520cdc12e87dd03fe1d34162874905162d345e1803515fe190c3118a9b03892c2646e890113ae2c241e68b74972b1fdc41381ef172a048452d807a9743251c14b8be302d22b4c1a589f50a9610ec23a807d0b160a1c3cd827510e21a0c5d8862f14e6256c52e8b650aa222245438897142e235c50f8ba1158623f447f8bed141a300c2368703165e1de427085eb163e12344ff8235089e25e44bd897d12fe1fdc47188270382181c3a4810d01b21f741b981d9105221743ba89ab153e184c1e486b906da0dc413f83cd05be2eac1128a5111de2abc3704c0397422b0c47f88fd128e0a5c5f1816915a60d2c4fa854b087611d403e858b050e1e6c0c782750d062ec43178a7312b6297437382df04fe1a24601899903ee076406c89ab0c0e184c133872f104e1ae43fb8371089e0f345d4499994ae263c39782671356184c35c8371079a2662601c27517c605a43418bb10c5e29cc4ad8a5d0dce0b943cc80a505be09fc0ad836d16ca2b0c5d088ff17da2b4c1a589f50a9610ec4a382970aa22a1c44b8a1711ae300c4bc897b12fa25fc4fe88e3089e07043fb8749104e1f74303882901b21dd40ec8a9f0cc60f244d7893b14fd300e0b48bb10c5e29cc4ad8a5d0dce0b7c13f813111fe23f44a3829712de25c44b989751356133430982670e5e300c35c860706e2209c1e687f7109e113c3f48b5c95872e84217887117c605a45698b99128e0a5c1a589f50a9610ec23a807d0b160a1c3cd818f00da09d43418bb10c5e29cc4ad8a5d035a12f41d48b650aa22a1c44b8a1711ae2834561846d06021c0c59784e103f617ac4f6848d03c208d44bc897b12fa25fc3978045170a113c36d88e30fee070449d896f134e209c250874913f20ddc303825d0fba095427180d9000e20a420084d9079a07643ba80550b522a7c08e838307920e5c24c836d0b762b3c13f817d04ce240c16f82d5109e0944112809b17fe11cc3374ac3974210bc4a3829717c605a4569834b13ea152c21d847500fa162c143879b031e09d43418bb10c5e29cc4ad8a5d0dce0b7c13f86891586269c1bb872f09c60f342d48b8b0706209c24c860701b207640fb8a57131e26b2561c97104ea)) (q (ReplayFast.packedGroup 6 0x27040b48765122a246c48f89cf15aa22b449c48af873a298c3d14b09952a291c37e8a410959275e545888d04c52ba63228ae895ff251c57f888917c601fc4eb808d0d921c343038827052e1fdc227889716121b243868607104e0a5c3fb844f0e0217f447f88fd115e132c1db82d307220cd426a83bd107a2be41cf8bbe94b31d7431e4b6d83fa15025d8c1530d6e1e9257cc5e711e60d6a55fc9770a0e045436f49d7928e2f8c04686c90e1a181c41382970fee113c4eb8b09157d270e4bc897b0385275e5f1808d0d921c343038827052e1fdc2278aff00fe26a40b4868304ea222444b8b0913ad2c7e13f88611325275e04686c90e1a181c41382970fee113c26583b705a616c41c8833509aa0ef441e89d70e0217f44578a8714ba2c7c4e1875d15fa2be448889e90c5e179c4ad8bb10b8225bc4ba8b6d0fe210bc1898487073e29624e1ca5d0bee00d41ab863d12c60894434838910b625c44fe4aff95fe2334322873313852bfe4a38be3011a1b243868607104e0a5c3fb844f16122bfc5f1808d16ca22245438897142e235c438886d09960edc1698391066a13541de883d0bce13f447981c109421d241f9825d0fba07fc3a6882900821dd42fd80e516ed2bfe4a38afe96f72a243384ac582861f5257fcbe3011a1b243868607104e0a5c3fb844f16122f8c04686c90e1a181c41382970fee132c1db85b115fe00d422782750d062b1431789e9135205a455f855105a60e4419a84d5077a2c7c41e865714ba2be43ae89d716f60f345f88b65141a2a1c44b8a1711ae256c11282e50f3202942f38b430c7a0cdc2f181ff085e2f844dc828b09c60374588837714022eda5a1c775153e051c07281d91686189c0e084b5085e2f84271866f17de26841bb4b43811a1b243868607104e1fdc22784cb076e2d0c5ab89fe95ff2f8c046829709960edc1698391066a13541de883d16ca2bfc2f34bf1852e2f8c04686c90e1a181c41387f7089e2c245f1808d0d921c343038827052e1fdc227827509960edc2d88a5d12c62c7c11288690712216c5f8803512e227f654a89770dbe0c542294bf196ca2bfc5f1808d052e132c1db82d307220cd426a83bd107a179a562c947158a2c245f84bb78cde268452e866f08e61db45db4b11962218f2562cac517e2275c5f1808d052e132c1db82d307220cd426a83bd107a1b2432b870d13fa181c41387f70b6200d438085fd0e66179c4e184fd0c8a2e844668bf10d0e2d9413a8551150e225c2f18775153e03940ec8bb105ca1e640528b2e974310bc5b64ac597e2275c50b889711ae070425a8bf10e0217f456288fd177d2fb62fc828a961f2c3c3724b2f96ae27fa562c42f17e21c045b685fc962303743608b1093af23744eb4bb192b62ec24fec29717e22c245f1808d16ca222444b8a1711ae132c1db82d307220cd426a83bd107a27f45f1808d09960edc1698391066a13541de883d0fd6179a4fec1c107e607fc02085e715fe1ddc45f835a935b0f1c55d850896af054c5ab4b1f82a627fa5d8c9e70ef227fa5f8cbe3011a1b243868607104e113c3fb8947052d280631e88d1150e2a7c40087750cde0cdc36081ff05162c425ddc15317752d7e397849916be0e0a4d4cbe3011a1b243868607104e26a42278a01161326ac58488fd11fe2fc25ccc303012126a63fb8947052d2d7e4d48b5e957b296c3a2853496bf2d7c47e88ff0c26099c55e89e1862e07f412d4b5f96be2782584cb09178d2dee38085fd0e5e099c5bd85c8951f294c4324aff950e225c3bb8aff0eea1d2425d8828977f26ac5df4b6d934e2db25f1c27510e21a0c5f18a8d06ae2a3c2468235124605a44ad8ad3173218f45378bb10c5e2c7c01c807f0bee22bc3e48947052e15444448a87112e26b43228733138526b64c7854b087611d403e858b050e1e6c501872f0b9226b41e68a5d14de256c42d838910d2089455786e70aba16cc3f88487062625dc4bd8979123a13944fe839f12ee29bc4ad8a5d123a16cc42d87f107120c4c24388690dce13945628b2e93fb26ec5de83830c4a12644fe844f0db62cbc3fb80350afa209c3ee86070f721c3406c82bf08e61a1c33781c31062179c0ec88ed0baa0ed258fc63d12ee25c436f4b2f8a96113c3fb88270c0e1c3415f85e714b329641ad88c712b12a3e438886f0bd62a3c0b48ad317622cbc5cc862f0c7a256c4f38a6f12ee2c7a547c5eb13aa245448d891f129a253c5c989ed0ff6076c0f0863d102625dc4ae83e10c5e29c43738b1f90d20e2442d89710dbd2f8e5f188cd0c8a1ccc4e14be390e22f8c0b48b1f151e2fb2501ca03031d2c7e488891d163d2a3e4898921163f2e9457e4bed97c605a44388bed09c22cbc2f5848d046a27b40f08b1f03f62a3c5d08ad31732251c14b834b13ea152c21d847500fa162c143879b0d062ec4317895b035a12f41d48b65112e28344d68301079a0dc449d89ab13f2095426c8055023a0e5c2dd817d158a26f454385e30eea039422787f7104e181c38682bf0bcd26f635c89bd17092b164d58ac513fa2f1c5b788fd17d52e162a5843b08ea01f42c582870f3626b421781fd0a820f344dd8bbd09c61cbc5c289b9089e1b6c1bb87f714f2209c303870d057e2dd407285e696eb2d945068251021e29cc52e827511122a1c44b8a1f0eea2dd42c688290bb6) (q (ReplayFast.packedGroup 6 0x10b25fdc30303192cee181815a96270c0c1bd48ad8a8e0b444564b0389761d245024b81897618e24efc62f041209ba5dac62f07020f825bec62f0fca27a25cbc7fb0ace0c8c093486b8ff6159c5cb886a93e319a4006899294d319a43d78a6892b319a42438958968b19a42ad8a5696a319a43554b3d8cd20e8a5a7c66902cd2f4e334857295031a9c5834b058b862c1a5bfc0bd12052bbe4298a3497b30a3c51a49dd880e230a592c857115926d600b88ac958f1d5c4564bc1821a28124d2c3f31409239e3458a04939b12845024bd5896a2812455c13911552f6e3798992964314845344bcf869e29a25e8c72112b12d4e033887e979b140452b4c01831e1e6a602c6c901192c061d482d896e31bd422a4b4b81c20b0a5d9c38101f92f9e20c8be696d71d945f3c35513612aee5598aba93e72ab44f94b0d896225b45438ab30a0602145864abd95162af2547caa3151d2ffe5518004959f2acc40b4b5d956615fa53fcaad05552a7654e83c8935f2a743314ba9950e1e7a4ccca870a1d23be463874e91c72a340164c0395461032561cab70c692e3e551829293972ab42c84b89951601ea5cacaad08512a96552870693672a641984bc39532070a5a6ca9900952e2e545853490ff21fc1d74bf9956e02da513ca8d109928fe54682c691732ab44204b759516098a53ccaad08f52fae556830c96df2acc0664b85956611aa4decab90e8127d655685a0965f2ab40124ba191ca1b825abca870ee922b645686d694bf297c02f49ff9532174a4d0cab300852fbe543816a90f7291c43d49b992ee26e25dbc983155618724e0ca951381281646b81c097eb2a645fa49c39532270a55fca95157d279e54889e693932a544e44b3595462cd2457cab7115d28065458a00960f29245834b8392ca2e0a5efca0517bd2f1e5f48bc695a72b4c19d4acd92ee29c44dc49d195660a824ddc1210ee61c32440c3e309b521ee54a805303ea12b24e9ca5b13a52446549867497272a4c1ed4af792da2a1c1ae82470a1d2bae52e8a9115d52c2638988cb16112c66208870d0bb2181a439ca5706061a22435c527047a0ec4435887310da2c62435caf710d52b16318869f067e2b12579caf303021e8405884af105e182c07082c307022e4a579c16903021e8405884af105e182c1e38af297e30b4c1c84945928a160439749458f7a25125d1c58b140f01f44f1c47513ab10ec57ec54b10ef21dc1a58afd007217ac4ea8b9381fa2e4a4a2c2ff0a0a044c2c5807d08ea10ec2a58877069606043d080b1095e20bc3058945052e044c2c5807d08ea10ec2a580390bd6278c503826b02aa06643e383fb0551281e4078a0695fb05a443b834b03021e8405884af105e182c1e38af290ef00e42f5831d13c5276e4ed85eb091a248443b823493b7276c4898afc93b7247c0b449e393c6276c438882b15f9278e4fc8234977b16a45de83cc923b24745d189e2923b24745f8823493c7278c4888afc93c7246c0b449b193c626c243ec87d10ef21c443b887b06752fc6438887700a124e649c888117e127ae49c89eb110221b44ec493990f22b4c3fd49d9905627b25efc9fb124608d24fcc92313f12b4e5698bdf01721dc41714bdf97be1bac36280b897bf00043c282e295a72b4c5ef800109d20b8a5efc6eb057602e2569c0b902760b8a501c72f04ce213c3f485c9128e280c3cd8695104e181c38686c9011a2b4c441892313f217ac5ef829695a71a5441386070e1a1b240468947128624fc56981ad097a27544ec85eb091a276c11a4ad381fa21f411a8a051326118c3cc850114ae2b4c1a5831d0a9610ec23a807d0b160a1c14b4ad3922a05a4569893890fb21ec43e89bb13a1276e43d887d13b528162d48383128e2e4c39782970696126418e8a050a96172421d87e908ea213c03e82670b16237456649cf95ce0784490891d0af2204c3b289cf0ff526e654a850693e7192c3bb802493a72a8c4bf8979021229f43524abb92da2a1c007873b0a1e091c0214ad59572180a4f2c9e50439250654581ec9383291c06e88cb039d2d8e48b882b10e208d424685eb151624545b18168928b0384161838101fa25144e0891502d225144a0893d078e2b5455d89d2938327044f94bed97da0d625a1c92313f608d448d891513da247c2468b430bd618f44ea896901fa26e42b34be991fe23f45f44a018c0a29843e24b979026131a5d5ca93098926ee4dd876497bf00e42468bdf0a9608d421d8bab0f362e5a566c287159a1e6a588c6070e192c5e0468607162d2e0e54889e697bf00e42a5843b08ea01f42c582870f36237c5ef844f0fee209c303870d0d9202342468235131e2e0c5014bf18dea11541cb811d00aa136445288a9127608745f88508937300f420c8127139e26ee19187fa90d703241d886fb0ea621ac4d84bbd93762ef25f0c5f9066d2d0e0d6875d15fa27540b480fd12462e4c11a8a0d891a076a599cb3309b12e1e1bb86130d722e1a5f8c9e50b4e198412a802b0c3e124c40981e113da24540b44bbf92ee2a5436f49f79562175403749f9922e2bf40b44a05924627ec50282350f360c74143854b0b1610ec03e847497272e4c49c49c1928a250449e82c3138227e43b2821d139e187c4fb87fa927306043d080b1095e0874417860b12712be61f182ee9273279422080e1078e) (ReplayFast.packedGroup 6 0x21ec56489e1158206545b44cbf9426330c57e48b5900a32e445a8c2f15ea32fc6268c51117a28b45ea4cc1998206b46028b11178a251c4e34cc599962782660c4bd174632746358bad178a251c6608101041a269c4d589bf12d2248c5808ac510962ab455389cf12fe25e46628c2f114230cc4b880d3194e2cd439483d301da2d845eb8c1b196a29bc6598473198d330649184bd16022b145d18c9d18d62eb44fc89cf14b224ec4d389ab137e201465c8cc1174632746358bad1972201465d8ae8998330bc6608af49997332c5654cd1939e2b5c4918c38999f251c4e34c3996ce228461c4ccd97922db4665c8fd15912ed64258c33176a33264508c2e998f26f46244cc5938e2c444e78bb515ea284c57e8cc391361fac5ea4cc1997e313462888bd119628b45ea87eb15b932fe65c8805197e32e43d3880511361fac5ea8b2f146628b44878c4f159222fc64c8ac0997f2b7446580dd189e2b245178a2d197b2b0404f8bd511822c1265dc8cb0e26313245accb90f4e20145978523116a2b246268c51158222fc5178b04997311c415a8cb795922b025dcc98f13162ee265ac97b12f226ca659c97b12f21c2c4d94b7996f230f2658c70b174d32be4e38b17962e06b2656c8a9114e248448b8ca515ba22545ab86831957222c5b54be792422b9c48b8875972e21bc43a887917cd2ee646e8bb9164d32a65b089c2994f271c4f14ca59152229c490891719422244651c5cb16d5328646680f716ad31ae5d1898f131631aa64fcba3131e30a46124c9d9802263c45b4c3b83f630ea64dc989164d32662a9847116092c3e3bc8c3a98b30c44625499592a6255c4f7800f15c2254c5398ae5187a26544d3847318b12fe65fc8b0f13a1325e4df8c90992b30d44b8897318ee15d44884c93927621de5b389e49423284443b4b9f92b613845398c43173e2502648cbad16b5323e0778c08991b2a9c5c44c8b94120b7a61ccc3915e9322647689dc98cf24ec1d9835719092fa64d589a717d2319c5e34c879276228c4538c85985e2bd24dfc9ab134e26fa4f4cc3913d1320e53a8c3e990324ec4d6c9ad186e22844f24c7796e22ccc61c893b13d327a463b8b7c98ff24ec43e8ac518fb2ecc4258c2f1142251253dc86f10ea20ac53d4a0f941e21ac437882a98f72dc45998c3912762b5c57a8c7791422d9a507c94313da24fc5078c7710de2e5a63bc94313da24fc49c8a0f17ce21d45cb4c799356269c63c89ab11fa23fc5648b5b13c22da263ccc7915822b244808acb18ed31e62d48b6916b531de5b48b5a9747251c5d14c758e5a2e82639c93b185d2c1e27e8b0698e329545d04c6f860a2c124dfc42f137d31b64c8898d18d72374634cc291659319e56089011591318648a89eb18c221bc43a8a7a98cb30944c88c2898c730044c888b6954b19b45524919939e31844f849a393462b2a489cb6d1792268e4d18ac898c3247c630486b90d6244c2b38579024d244e489891913d9318657d8ad0933f29bc6214b23825a23043b44ad998862b645df4ba7953229745d34b3f95662a6459f48e591ca267c5914b6b80a20ffc3a987fb06462daa5f3c05107fe1d4c2b3803d17cd317e5238a95062212b25ddca991775288e51184b30b9e161262eca23015a1d0c2c248ef8cd20fdc4774ba1944205bc5d04c5b8d2223ba62cc55f11dd2ec652e8a9117612dee4998b7a98af24cc54480f2956b2ad426f4c55956a0522576c8d3152a2bb24c1caab1306025a629caa9059531465238a950bbd313e5238a9500a531365238a950679312e5238a95039d26165238a9509592a86550898508bd312654a897708a5311e54a89770f39311655882fc9887297454886e696172a445854c4194ba2a443d24c3f952229741124c3d952229741124c3b9522297422c489f955226040ef498793022aa42f94a9b92fa2a6c4c3821691b7236c550889f100529ee02883ff0ea615e45b5492f913a19a4189892e952f2a5c4bc8a7a936320ac3a987b51361297e47286690bd2297a5b3c16916ce14224d6c9ad02d12b165628168987305a412a82c2986f05a41e38440986b05f437a86e29867087431784f507c127a610e862f0c3e27a24a2c21d09ea03f25c8c26706ee022c3098b91128a03a422249458d0225125eec26717ba19ba4f0c9e104cd2bce13382c904e5275618d80350c9a1b6a593cb2706352cb6596831a940f0a5c2088a070fee013a5f8c297076e2fc24e3c9c7052d2e8e5d18287052d278e4f181ef024130260ec8c0913a9283611a863d141a2bca5a3c235168e03d2618c50901c2169a617c02b0a112e6e5cd837696db2db40454c2d8bce20f40464afd95fa0afc2f348b78e5e22dc0d549b78e5e19bc4db849896b72d6c3974c2b8e5e01140364c298ed606aa5dccbb90355309e01a83b70b61309601a87010db5230e2fc84b91185308e2fc868e984317e41ac4a3589660bdc51a4c1f8966144a60ec4b304012dce08c8b72983704642aa4c198232219a60bc11909dd264e1f1817f132521fe1f187b310fd30561f180ce98270f8c1514c1185ba09a40784c0f85ba0bb44c94a5785ba028c52b4a05815a0a045024c0d815a0722481c7cd0dde240a583c7cd081e2c1a605c7cd03c92fce3e6856896ab11840b18a56975f118433348f786060f5c0784a098606191c43f4bfd8606))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc652884b174632744e788d119ae2eb45e389bf193e201457a8c2f114e22a46518c3309a6269c4d58cc516d229cc4b388bc99a727e457a8cd7178e334c64f4ccf962e2f9c6528ba3193a273c6678b5917d216a2667cc6b175a26fc64288950bc6328457449f993f229640d68c05199e2c4258bcca5109625125b5cbc517722f1a565c47316f32de45fa4ca39242245c6514c7393f231cc5658b6b162e335c5d78b6b159613e40b083e517ae33425d7cba3193a2eb45b58acb18e62ebc65289f9139e26fc65f8b6b180a333c5884cbf835a251c52c89c7178e08345888c9f197e2ed258bc93d02022c5a5b5cbc517722f1a565cacb18d62d645f485a8959731cc5d78acb16d6336449d8ba3193a2eb44df88a111462a7c5538ca513f2273c4bd892112fa25e45738c2f17662e5c4498b5f035a251c52c89c7178e331464f80930eee1f5c2ca8bd515ba30245b48a1312ba140c5da8949153a07e45c68bc296bf158c19a8b41180a2c445af8c9f0eee30b266ccb6b174632745d68c73175e22844518acb153e2a9c65289f9139e24844bf897915ce33646178bb3137e2e5c449894b180a333c588494b835a251c52c89c70f262c445da8a1317aa2aa4654872915fa2cd431389e299b324f433f8b17938e2c5c52c4b6b978e2f12639ccd715962a9c5d18c9d175a31cc5b58bc7193e055c66c8add1196257c4df8805134e26ac6278a37117933665d78acb16d62f1c64f8157174632745d689bf100a330c5168c4f11962ba25b5cb6b18e62a5427c83e517ae33425b5cbc7178933066528cc1139d31ce6398947138e2dac5d78c73174632745658947138e33644518ae712422e5c54a8a9f154e051c0728c09129633145b48b651952039c4714b6b96222bf25b2c947138e03946048a9f12f625f44bc8ae912c2140c4a48a9d03f22e345e1494988da270c1c68b1513cd252e4bd897d12f2252c4a48b6499b3329466c4c73978e2f125d7cacb194a212c4a28baf19ae31cc5b58cd5194a212c4a28baf19ae2dac5e281611959335664f8aa713f233545b58bc5199d33565888c05035a29646628afd1746327426e8b6912d229bc66a4b6b99ae2f1a639cbc7178a273c5d18c9d175a26fc4028a95194a212c5658cad193e055c6398acb02ae32944258945175e273c57a81b7185e32ec5744c739866290462788cb15d132b6652884b128a2ebc27c83e517ae3342652cca518d62fa42d48b58975f335c4e78baf15ea27e45e38bc5195a2f1c5e28c05199e2c42656c1ad128e29644e38b1115fa32945f38acb0eee334c64f4cd798d62d645f485a8975f2ebc6358b5917d216a25d7cca51096251449d8ba3193a2eb44df880517ce234454a8acb153e2a9c4d389ab13860e345d788e314e6256c45e4b65935e07e45c68bc295972b2c5b28cd7194a32b44508cb518e62eca65acba3193a2d945d68be711a232ac2f189be995b2b2c5b28ca51096335c5d18c9d175a2a9c4e78af5137e178c402894517ce234449d89a7135630bc6568c3312b629cc45e4c198d06172c0e648bd974632745d68cb308e61c2c45e8a4319992d7e5af89c6994b248c5628b01097a251c5e381ad178a3014643c9c71621335e5d18c9d15962d945d68aa713f2248c4df85e319ae06b425e8a5916022b1466c8be7190e32ac46288d5198a2da45378cd4990f2b2c5b28cd7035a12f45e3892316022b1466c8be7109627e452c8ba3193a2eb44df85e3139e2bd46698c9f127633146438c2f194a30cc538895d137e1ba42f18aa71746327460c8891194232d456e4c1991521ba42f18aa717463274490891718322dac4468cb3155e11cc5b488d516ae230444a8b8516362b7433b814f158d33664258bb3128a22846394cd7980a2c446678b65178e2f1266ac4731965334e4e78921122e19fc3c98c2f176a229c4548ca38d06328a60cc88f1242245c45381af16d532d6659870b155e11cc5b488d511da2e14663c433060a1c244894cb392f625e45bc89b2916b17545b74ca595962f9c6528ae896cb31ac5ac8be90b5132ae44988a51146248448b8b5716ca32aa565cacb16b22fa42d4498189fa306a660c4f907ca2ed2565cbc518d62b2c5e28ba3193a31ac5d68aa713f2273c4918aad19822604554893b138e2c4460281ad097a2c045628971134e26ac4df87a7116a29644b4820d176a01c465f8af5185e29bc65985b316a2227a659cc4915722cbc2918ac916da32cc3858b789597327c27c816107ca2f5c6684a53870a294c5824cd199a22e8c64e8bad13f2273c4918947134e26ac4df89c7100a2c4460281ad097a29645808ac5176a29046628acb1666331c52089c7162230140d684bd154e25fc4bc8c4f10f62ae45648ac1003a2db41848cb50506029456d8c19166a22bc65386bd15d2281c62f8257126d2b2e45e88d316d1331e4658ae8998b26ac4d38cc4917b2e8c64e88bd17592f5e1f2816109f20b5c5d18c9d175a2a9c4fc89cf124626044e38b11180a06b425e8a5916022b145da8a41134e26ac4df880517ad306e509889b17a92f5e5eb8c1b198e2e8c64e8bad15962b2447e815114ea2f22565cba3193a2eb4560801d14ea2db2663cc4f11962ba260dcba3193a2eb44e1838d162a30f4385847315d2232c627887b159227845b680d516d12f5e5d18c9d175a23144b688bd989e) (ReplayFast.packedGroup 6 0x321c0a38a2f174632744f08cc8962f2f1c64f49e193c220645b44a4b92762e8c64e8bad149626fa664cbb317ce2e8c64e8bad199226fc54f8a13190e2c5c5d78947145e25745098b6b194e0cb44b88c471952002258bcb1717ce28bc4ae8ca51096273c57a8c2f18322d92664ca13190e2e8c64e8147198a2da25d9cca51766332458b4b65986629c45b24a4b8bc6284c6438ae9194a273c6558b1717ce22546508c2f15e932ae65288a1149632aa57bc27113a128be5098a2f190f251c6434a2f945e23fc4808c6b16b22fdc2d44a2f945e2bdc5744a2f974632744df8bac9137226c4658c4f189a28bc51680dd140a273456f88f315012bde4028af7174632745d68a1313f2232c5838cc3145a32e46274b07974632745d68af7100a24ec4e78af5142627e46528c2f197232ea57bcba3193a2eb44df8ae914262bdc58381470e3227e446988ed100a2a7c5d18c9d175a2f1c64f89451576313c62688e701ba2fda4a2c8051426329442589cf12f625f457a894517ce28dc49e8cd10fa603ec4d7814515c22dac4af8998946f284c4fc8ca5185e2aec65d4b0795d22e8c64e8bc7198a327c5b4893b174632745d68a13160e27e44658a13100a27e465289cf146225845fb887b146e29045b28bb4960f24ec65289cf15ea284c4fc88cb100a30bc3898b09130a2ed451b896716c92bde5d18c9d175a26fc57b8ae891cf13f444d8a2f145a2c1c4734a2b9482261257bcaf7174632745d6893b0dd2201450989f911a623b45238ca5139e2aec65d8c4d189e2dbc6178a2b0e4e2bd444d89dc957706543608bf695ef2e8c64e8bad137e24ec57b4bc38c4e2864581497992f625e45e14af7974632745d68bc7198a327c5b48af715d126561dd898295ef284c4fc88cb139e329440285e316d6258457b8c2f17662bd46558a310c662fdc06e887b189a28dc5218a4115722ed44ca8abb187a065c4d38bc895ef258450989f911962014652884b139e22843898b09130a30cc51b8b649577258458a8ae504e2003c55d8af7159d321e6438afc939306543608ade97871a1c5e14cc1983a2dd266ccae9148e178c4028b570f0219ac66c4a13978a2ee45e34cbf84762cba45cc6431171307e60f83f4999719cc5ab4a4b985e2eca582c55311e620e45258b04975f226c5d74cab97ce23346554a3191362ba446588d7100a13f44798bd5146228b44ee80eb130932ae6558be6975302140a28ae1175127864f083610846332a4b5c96b1595306645388a918312b2e5378aca99b3261451589dc983729bc4dc4b6588e61a1c6594b6b974632745b58b651836335c5d68bc7137e33644fc8161197e327c5098cc315fa2c444a389c699b333645d18c9d16ca335c6628b69175a26fc4028bc716d6234c6608a411392313c43d8c9f01aa06544b282d7199e244a660ccd9174632745b28cd7198a2da44698bad137e20145e38b6b1982327c65c8c731392313456e8a2f01ba23ac5fb4ccf94ea333a475c09f11d62c12639cb651746327466b8bad197226fc3d3880519b231cc66187eb146628b45f589c918a2313c5b4890f117e278464c89a298372f145dc8bc699b32dac66c8c1b12fe2b745d18c9d19ae2eb44df880503aa2d9465e8a131566229445188d718e629044658ca313ae261462f887b197207340758a1f112e27745ea890b12062dfc56f818518ba07ac5778c53149e2b5260dcb9713f125fe5b28cbd14262e8c64e8cd7175a26fc66c8bc716d625b44bf89791986306c3138c9f15520b5c2398b7917ea2984531828315b6300c4a38ca6997b2d9466c8b6b174632746608cbf13f2335c5d68bc7137e327c4028cb9197a2d9466c8b6b197e27e45d18c9d19ae2eb46608bc7193e32e44df8805198628b462788cb15d132f656e88cb189e31345178a2d01ba269c4d58ac9197925264a38cd099b32f145dc8bc6997f32944e78101041a2ed25b2cb6b18e632945d18c9d139e2d9457a8cd7175a2f1c4df87a7197e327c66c89f9020230bc4a48947138e2c444d389ab198a2da457e8cd509ba252a66ac433060a32da4a5c8b913ea148c2a98cb692932dac5b28cd9172e27e25afc07302660a946664caf960212f44a38cae972f0e644b48a6f159533664e78af5194a336449d8c2e99b3335c5e38cbf193e2ba45d18c9d19ae2eb44df8805197232ea65fc9cf1746327466b8bad137e20145b58cc116ca05844fc8ca515ea0f946178b0915d12f5e13088c299a3271c60448bd822e2fcc29d88b913ea148c2a98ade96cb2f145dc8bc69947232c5208c4e999f1c2c5bc4a2793fa289a5b5cb6b199e32d665a8947138d32d65888afc9973269c4d58cb8976f20745db4ccf9276333a5d7ca190c4e2f52667cccf114a22844518b6b194a273c6178bb317ce335c5e38baf199e22844e78ca5185e2ecc5f388a511462dac65a8ca319ae2f1c3bb8c9f028e2e8c64e84d316ca33145b44ca399462ed25d7c9f9175e1ddc64f879319462ed25d7c8a1139e2e8c64e8cd7175a26fc2f18ca5185e2ecc45288a3195623145d78ba3193a335c5d689bf0f4e2f1c639879314e2327c66187eb143227d44868ab9128e329c4b889a71356312456485b315822b6c41c88bc975f328c5da48bd93a62db2667c93b199d334e1f48be4999f2dac58b8be7194a273c667877719a62c5c5f38ccf028e)) (q (ReplayFast.packedGroup 6 0x258c4c98009177e27f45468b1713e62e8c48e89db159a27644388ba512c629cc4b8800913fa2c5c5df89ed128e2ee460680811282296c06b8439154125064b18a7312e224744ed8acd13da25045f0896314e603dc5d189a7170e2cac4a389c7123a276c56689ed151a1e4c58b8777136a28445c486b5173a2d8a4a0cbbf0012216c5ce8a0b1282310a53fca0d12f21c4c53f8a73174630042c685db17e62d2c6268c2b186a27242ba814b17ba24444b38993040929fe53f8b57191e2a7c3bb8147162e26143438aaa930b269c5c389bf18022ec45018021187e30ac4b38bdc954b24744ed8acd13b221c45d28b7112ea25c44a389c716662ee444c89ed1112221c53984e112b6264c4f3800905be2cc40f485ff124a07dc60480e5154a24744ed8acd13da13844ec8c81165621c45d28a8b14e6256c4c98205192a2dc459989470bb62fcc4c28c0d0102256c539899300122e8c4d38b8712e625d44b889c715162ee449c8bbf13fa2a3458b8a1115412616506897911a228ec4c24aa5954a256c53989bf1746269c5c38bad12e230045df8a8d14fe23546158bdd071e22da552ca0d12f2234453f498583462612555cb1517b70e345a68bbb00422f6a4f9c77716ad264e5ce8bb1187e00844c94aa1938e278c5dc83e9001208c403a8c4915422ae44f98aab075a2a945034a1194220fa4606808110522e04553855917ca24345478b90981f2efc004885b173a2ec461f8021181d26d6544880d0aea281c61a83ad0cba26d2654c95b1885311e1d98984999321b44388ba518ee31fc341886a932b23cc4ee4a7f81ca0f645ab4abf94e22afa5facaa70ab22f945278ccc996f007465b494192562502528c451154e2dd2447cbe9135316a45ac488b919a31846508b57185e222c57a89a9119a31845ab8ca1111e30bc2ee88a315e921de0f1823f10ed25e61d9835710ed31a61c789a0970f23fc4808b871802237445b8b5b18d12d864a389c6990b032c0358c84937330bc3db8af493ab23744ea4be786222f9c62f4afb8aea22025c8ca4f172121e65a384bc959b2b3443c8afa98df13844cf4c6993122cb263fc1ad097a2c0463d8c7f1749289e38d885b144e2efa5ecc83317b12d9e5de8b589917323c645899e959719b45034b17984a2c5c46e8c9696fb06543608bf696db2b0400e8b6c93bf277c5be887d174a2dc45998661159622845b38bb518c12b2e63b8c3318c1305e2ba82af11f6305c5a94b17977a2d644ea491996c61384549c2df12ef2cc4266487f988a133253dca7b182a304c266887f04ca311253dc0ef03ee21fa5b1c4e116c523ee2ba88fa9273296c49c8a7b12ba29c44bb8a5d09c2279c2e082df162a2b945ce8b3117322ff43f6885b0d6a32544fe8c49152629a45418a7d123226f4101838f099a24944948b8911ee04dc55a488181de07dc5044b6b92b613844f34c3794b606f45c54b4b9476317a47dc2af1221275661284cb185226244ea4bd984ca282247ac8f511f62f624f2c9e5169630dc57a8c6097cf17146254acd94f62bea435ca7b10d52ee657e8b11128e271a652cca5190e2f145dc8bc699af16cc2e08a711746327466b8bad137e1ba45098a8d159a2ae45c28aaf187932965098ca5176616ac5f34ca5994a273c5da8ae916d62ecc5f388811746327458b8b6b17662f9c4408a13194a273c4b08cd7178e2b2c6178c6912c2284c5468c6f13f229c440c89b900122d844bc4c69993e17dc57a4b1799ae33145d68bc716d226fc0a38b17028e2e8c64e8cd7175a26fc47686e9178e2ba45098a8d18de27e44ae8c69159a00245b0897898df284c6528c67139d2b2e50983b3159627e25b5cbc517722f1a525c47316f1220665289cf11022f145dc8bc691032ecc5f38bb515d22a7c6528ba3193a220457488cd153e284c5468ba3193a192c1d989f912ba29c45258b6b18d6327c5d68831129233144df8b690dd223b463485d513722c6c0048aaf18dd22066178cd7198a2eb45e389bf1102335c5e38a13139e200464f85f715e922065b488ed162e2e8c64e8cd7175a26fc3748ae9119a2a7c3a588311292175458d8aaf12b629cc6594b17962e327a637cb9d18792dae5ac8be90b51292e509864b1002327c5ac8be90b5128be4788ba0996b23cc1c2835a9427284c47f890118d62d645fb85a892d709e45ea4c7191e231c2509ca13190e284c4b58cc51746327465a8b690e32252454f8a2f149625a45b58c6f00122be44404c6f945e292c4b48a6f16d625c45df49c38d0e270c1c68ae1110302144cc4c0b93c2302c5b7496b974632745d689bf174632745d6896b178e33144408b6915d22c5e47686e91746263c4c588cf162e2fdc2a98c6f18522944596488194962e5c517496b94262f1c64f8cc50dd228bc5258969174632745d68ae9196a2da447688cf016a31a44b5800916c222046558b1b155e2fd25cacb95132a29fa655c97b12fa2ac42ea8949010a2a72634c8cf1746263c4c58ab90b060d842118b85199a1cb4634496b945e2dac53789b8996b292c5cb8a2e949728bc5258cb517662f9c2ca8a9f17463274662896b16d12ece49d8bb2996b24ec5098cab19692786219830515bd32ae5d98be7112a2e8c64e8bad15d22ecc5f38ca5139e26fc2f18cab1942321258bc43306662dba525c93b14962c5c5098bb317ce) (q (ReplayFast.packedGroup 6 0x2e0a508cc3502963252579c963181d2e1e3db8c92996f33345218c4f10f632da59ac83b0f0e27c245ac8ed119e22d24ffc38d073211cc5ed811f13fd297e56d84e10cbe257c5048bd913e22a0c01087ad14be2cd44ab865317dd30364ad888105be279a665c8cd01ca332a54cca1717462a6460689a7170d2a664a1893f16c22a644f64a17928624fc5b08a9913b1271e56689d895332c445668c0518fd30365748c0d1532271c5d18c01142e2ee444c8871134e2d844df8b11185630145798ba516e22ccc5088969141a226c58b8a731415226e3f5889a94232e8c6008c2b15e6269c546820d09f2283458b8a110fd62c0a44dc87714222c0e581840111352a665b089c70ac60cd45a08871168e12f45808ac5109630345888c0513be2ba454c8ba3137e269c4b88b9b137e269c4b8806b13492e6e58b8ba3180230ac57988711622301450b8bb91132287c437895f15b228343db8b9b080202745e189e3016a322c1968a0f17ba239458f4ad992be13845378ad895332ba45468ba3137e269c4b88bb9134a2c5c4388b11180a269c5d18c0118562a340b08a0d09c20b5c32f895f137e25d44b888991532322c5ee847316160b7c58a8ae5166209c400784cd17de0e3c4ab8a0313a22ae40a08ca311ca10045e189e29737232c52088d710f6328c5a58b9b09fa241c5e08a231469322e4658ba3180230ac57988d71132287c4768c8b022e0a2c20089c91842230c5e1826113c6138445b8b6f065a2c2c38c8b15191e2f6a645c8cb148221ec6458ca2934b2e8c6008c2b15e62c446028a1711ae2ee444c8a1f10e21fac4d28b03139a308420083c117ae2a7c1cc834117ba302447688cf13c222d25ebcbd717ba26d44af8947177231bc2398a6f162a2b941388aa1001e216c5868c4918122ae424089f4936b2834508889a97af308447688cf09ba27845eb8b6e938f271c6028b611621322e0ca8b9a916f2eb40a988b6963f003c57285b9163e1adc0a98b0a938f271c5744c91992230924e3c871174a2e8c6008947138e2dc4599891d13b631fc56689ed181a2ee464589a7137e324c5c38c2b136a2e8c4d38b87137e303427c8b1712ca21c41068a0d17463004615891d13b62b344f68947138e2ee454d8947138e2bb254dc871041a283438988cb09f22a346408b2b15162e9448e865f15222d8c53984e117c2170416f8b15173a2d3c5cc8ae316760e3435a8a9b192a2edc5a58bf315be045a4dac969141a26d45398a0a936b2c5c539896515da23244da4a0b92ca26d405a88c995ca003c5074969974626fc4ba8971128e271c5388969177e002457c8b9d119202d450748c9962e2d8c5d18c01185623244b48a71177e002457c8a0f153e216c5058c1311320e641a08abd17ba30244f1865f11da27dc00583e906b60a7c605832694230ad42388b9a997f23b426e8b6e97e72fcc29d8cbf14220fa452d89e2976f302464789af176e2d32508c1170902284445e8a89191932fe2408cbe95db2a7c38988cb07320d045ee8c0911da2bb432885d517da2dba645c94710e22e944e38ba316e22ccc48e89db18fe2b344f68563066a2d045a384bd16022b144258c0d1772277c50a8971134e324c6408b871656259464589bf1746269c5c38be1181a25944a389c7174a24745dc8a8d183a30344b28ba3134e2e1c4df897312de25d44b88a6f02c2264c58b82050012165c62489b50b820b7c58a8ae5169e2cc4571800f164a28f461a814b122224942668c5b18a930765068a4116121c4c08b869b183a249c58481170e262a345d182d71281249e493811b09c22c2c58a8b1d115a2dd454486dd15962d4a493cbe112ca249c5358c3508a22dd45538c4d09c22c2a493c96512e625c44c989b5040a2c54572800f17de2494494892712222f6c5288c349917303c5068a410dfa2c2438981170d3630746458b09022e1c4c37e8ba3016a2502645ca0f001e2b8457288ad1915303e5378c0e915b271c553829517b6323c336808f140e018c4564be182a62f82626c965162a2b945ed800f12522fba645ccc916ea114461a4941962e2b7c4a04c5b872a316a592ca6f12ca264c0048c490b2e08142768a8d138e2c9408d8395153613842668aa118aa30d432e845116ea0dd45088c09191e322c4d78c4d17b52c965378a8d12ca316c5f7896514de264c1028a85124a24a449382531222267c6048c35162a08ec32e845117b62c945538cc0989b15145bd4a11811e08ec4564c5592222e4c496873113362f6c3aa8c5495432a9c41b8aa0936b30fc5d88be18042280a62dc96514ba15ac1cc834115d613842e082df15ca25645988bfb18b613344c48c4492830d044a0823b18112a86503866d17b5250608b8a9f068222f46048295011e22b2507c65f133133260a58a6b188530366068cc9180a2d845884cc9999221c45d28c7f17c6283a606cc0d180a2d845884c0d923a276c4ec8c7f159929fe3438a00910f24ac49281e8954b2b945134c1794da305a664ccc9180a2d845884adf856a11c456f4cc9923a276c63f8acd13b221b44388cc910d62e945b88b3319262a9448e89db18fe2b344ec8871174a2e8c4d38b8719022cac5b88b33192626fc4b98971128e271c5dc889913da233407b82751112221c5398a7f123a276c56689d9190229cc07b88cd12e22e8c5dc889913da) (ReplayFast.packedGroup 6 0x321650989cf190a2ed2625ca4318952c5e5108b16949729cc4b283991495251e4a38c2918e22e8a57acc2f15e932165628c8498fb2b1463e487990f2277a4a3c947194d2ed65628bb4993b2da464e4c2f958a30ba619c8791865319e5628c66975b2eb464e4bc9979224144d58ccc9793269c5e449b9958a284c4dc89ce98e3217c6384c69952e26ca4b5c5f712d52fbe4b68bef12ae31a25f2c2eb14360fa452a8be499a729cc61e4a4f9436002c527870519a521ae53a8bb09717083452d8b8a98eb257c2708b0a941f13e450748e991d2293463a48b58e3222d24f5c9eb10d52e8e5d18c071886262c5964c9d974632746218b5b180d21e64258ac5935221e45624bb39766310a43ccbf1066a2d0443c8caf111e2f1243cc8df10f22c025f8c88f0996251c5f848df91be220c6218c0711c2248c5e3898909962c9a491c8e1178e30a24d4c9a917d2248a4d4c9a912452ca65ac892392462ca462149c7923a276c4e34c439276310c54c8b330cc2285c5d188a312362ee45b08b6717be2c445748a91129e232c447880518c22a3427c8c651972313c65d8a2d185e330c57a494f929e2e0c5ce86b515ca003c58a840305be2fec59d8b310b822d445e98a7312be2ba44d589a712de20144a6899112a2263455e89e3152e261c4f7887f133202145ca88f317ee27045218cb1199927be4af89ef18c62562479c8f314a52e564d5888f157232e45ca8c64996315646584b11942e2d845888c0512e2310c48d8a8713f6253c5068b43041a29c45df8009173a2e0a43fc9ab12e210141a0839910fd318e1cc88ee988724ec54c8b330cc2285c6308bb5188629bc54c8b330cc2285c4518c6113f62ee45b08b11180a28345b38bdf13022ba2621c91b12ca285c4a78c4315ca216c0078b1504e22a6459986611746318c4518c6113f625344a8898d17722d845888c0515d22d9c3d386e9134e25c44b78bdf1302223c5068c6d177e27f46248cc5151a319455c8b0508e62d7c5868c08960b2ba416f8b310b8223bc5b48959119e32fc08d8ab1099926e637e89b8981330240388b05090222e45fb4981900a29044658b09185e2bd43db898110f62fda618cc6118622b5a48dc93b1235316651d8c589237285c48d891513da247c4518875114e2a64599866117462f7c5b385e3100a29cc5748a1718c227ec5b08b11180a26ac4478c6d198a269c4b88bb9112a318c4a788cd16ba22544a78963133e2b9442d8bbf13fa2a34632877711152d765068c67196e332c445870b18122a7c3bb8147188231945b48b150d66259c138850316b930c661888a113c922ce46a8cd516ae22cc59748a392762a64599866118f9229e49d8a991666198450b8c61176a1a0c2e58c61114e30bc57a88a3114a1772453c8a71152177254cca1713f62dc45d28c0516c22c425b3ca171746318c5b38c6d137e2eb250bc9ab142d2f9e51d8be6957f257455f4af195e2268250bc93b142d30362708c0c942f285c54c888f16c22e8c5a38a0b16223014574889b12be250c49f8c7f159a27b44388ba516e22ccc6408b2b12e625d44b8880514f630d45488b6315e62b94506800f11960c445a58a3b141e312c43b80b513aa3092505cae916c22c446028943127e31fc56689ed190225cc4b7897512e22ee4436886b14162ba44668871162230145d28b2b1772226440285e3151a332c6048a5f12ba29c40fb827512322d8c52e84e1181a11342e0843913e224bc534899712b1297e5068b4b14be30d2505c8cd10e22c446028ba516e22ccc5958899100a178c505895d181d282e50689791696332c61a8a5f18112d1e574887116c22c446028ba516e22ccc4a1893f18fe2b344f68563066a2d045d18c81165625c45a384bd16022b144258a1f10da2a644028bb913be2854341886b14162d845888c0518fe21b45dc8a9910e22e945b88b3315d2158c19a8b41168e12f45808ac51096277c341886b1902256c50a8943127e2b344f68ba318022cac4d3896f12ea25c444c8a1f100a2a346518a8d128624fc5b08b11180a31fc56689ed10da2ee454c8871174a2dc45998563066a2d045a384bd16022b1442589df0d0621ac32f895b09c2269c4b9896f12ea25c40b08c6f14de170416f8b1515ca2d445898b3117322ff4007885b113e13346248c5b18aa2ebc5b08b11180a158c19a8b4110e22d1c25e8b01158a212c4ef8c8116562e944a1893f18fe2b344f68a9915d225c44b9895b18de2c5453782df17322ff4270897510da1a0c435865f16621334572885b189225bc4d38c5b18aa30d451e800f071a2fec57185c1169e05845468a151746251c0ea888f164a11444ea8b7519222a9c5ed8bbb01de19b46228a0703222d7a5d7cc93175e278c59e8a0917b613445bd4ca3941a291c52088cb1612328c515887b11ea317c6498ab901d62b246158c35146227745608a6b1992231c4768be118b62c5457b8bdc94172bcc5068a471482232c58488f519261edc5188cc310f6317c5fb8c35192229ac5054c25816a0e645be8c2494f7197c4af8a6d0aea0abc47d820515f229ec1cc8a0e9137250c49f8c7f159a27b44388ba519022cac402889b1421297e270857518192cf659e892d0cda24d452f4b1791e227725becc7916fa324244dca8d041a28344b4c8cb169528465398a8b186a28440a58205173a)))) (q (q (ReplayFast.packedGroup 6 0x2ba462c895f11fa2402508cae91652313c5848c77198a2d244d5897312ea25c45088a8d03c6309c47d8c3518b2257c47e8900942324ec4d68b2b12d228424afc65f198a25d44b8895f0d8231e43198a0f16b216e4419838f12ed23f66278b29186a31646628b49184e2c2463b89ab134e257c47e8ac9032a2db463c827d0c66283c5ac800f171a2eea47dc65f12be0abc47d8c17040a2be46098c15133213343198be296132ca45b88b331612324c6278b7116662e1c5208a15112e2f545744b09989e2c245744bd591962f5443d8900970f2ca437e8b86941b2ca443c89db123a24ec63f8c7d159a271c43e89ed174a28344678ad316522dc4599865f127633145a4897512e2257c5388a8d02c2083461389e9142a2efc5378c4916be29140388b7515122bac27082df163a2d4c59884cd133a2d62467cae918f224ec5f88335198a26ac4d3897312de25d44b88a6f165229e44678b711666197c5a4895f15b22bac2708161041a0b7c5ce8c2713d22cc4004827b19aa28542668c49156226f465f8afd15a62ca457585c1166a197c4af84e105be2cc42668bfb17322b9458a8a8d17b22a244968a3d16520e3452e8aa701a62f6c4d989bb072a1eb44778bd0947b2dd451e8c351726292c3aa8c4506822f6a5eccbfb17b222046224bbf94de00245ce8aea94e325c456c4be3933a1e346224879965221e44ed891d12e224ec63f8c7d159a27ac43e89ed174a2dc45998be3151a25e4506895d14e22efc0048b9d13622d8a5f1ccc519362ca449d8c7d10fa2e945b88b3318fe271c4f58be31652246456e88f1198a2d6463f89eb10f22ca4627891d13b631fc56689ed106624ec63e887d174a26b459589c7198a2d244ba8971151629cc4ad8b6b05be2e745cc8b31001232542ff8a3b071e283463c89fd11aa309a5f1cbe31925246659488ff189e24744ed8c7f159a27b46628b59106624ec63e887d174a2dc459989c713d622444d68b2b16922fc419a897512e221e45458be3192632844d88a7312b62dac16f8b9d1732002464a8a3b141a27f461387770b2a1f5c63c838f12322bf40fb8bca90f32ca449d8c7f10f2271c34189ea91ab23fc53c89a7135633544ba897111aa22442ca8b5716de2a1421881e8949719945c949a99652250c49d893f13b230e456649339652250c49f8b4491632ca463d8c770d0627aa53cc6e9186123763d38c30992f089c6184909873e30c2627c80518612e9e2b68c3095a7075461848ff8bc630c251dc8d1147526c64d889ea95af1cf456b4ac586b6128c2fd4b29998a2ca25d6cbad12762b125b6cb6d175922ce5d6864b0b2a22ca65bccb717592fd65fa8bac999b33345d6490197ee2eb265cccb91759335666a8bac96bf2d7c5d64cc59202331257ac93b15e92eb65d6890195a2240447f8bf698831adc62049b1936206e413a8ad293e7225432589f2986b30d449d8ba697ab2ef440288cb14821edc5ea8909189d311e4bc897112ea2cac0f48c9512d32ef44028968947728ec0d18c46977b2ef446e8c9693eb27d44588a78911f0fbc6134ad789f2247a621ca75161d301e5378a589867170446c4b3598662cd24ffcc3313fd2bce6198af2932730cc4c94c7f986631fa5edcc3317b521e66198878992f325c6034b5598662d5252bcc3314ad21ce6198872984f309c6214bcd98662f32593cb2718852d166198b4498f331e46034ba598662e92506cc33141930c66038bbd11ba325a4b5c4eb16b129b63c38b58974f2cac4d64c2982a62d6246dc20316b1286643a89ec997708fc65d4c9b9936310a568c5a911ba2eb248fc9eb187231f448a891f10ea2b4246ecc4311ba326e5a48c9b16b130461c78833182126c64f58acd04ea06e44d84893912628625f3c8cb17cd2366539896518792dde46c8b7691f323e446d4b59980e2d646144b4996b2132a46fcc3311be2fc45a4491192e625c44888936992b245464a4a9195222e9a508c915142133664688cd8967f015c59f48fb94da23ea50cca1912d5332e44a8cca961f256c5874aeb92ca2baa62cc8cb18b126b661889ac987330e456b49e792b6279c6038779111e30a24f3c9e70b822e7435a8687126324c45008933124a30cc4d48b44980f301c621cc43186730cc5258c9d136e31ac6624a4b949624ec6524a43948605444e04b97925e2562525ca4b172e273c49d888f176a26e45e289f894d7256c5358c3a986730cc4478c6a9867223c6198c9f178a2ecc5d68a13151a273c4bd892112fa2b9c48b8ae9190e256c4c78a9f028e1c6443a8949010a270c4cc85b9001e2b8c5728a9d135e1c0c07d899f176a2b144fc498f911e2f146438ae9119e256c6198c9f17662eb45098a8d1242263c5738917163609842ea8333129230a45d189bf162e227444a887503a62ea46554b17962e29245fb4ac5937e2b144c04b1b911e2f1464388ed15d2233c4ad8c33193e2eb44df86e916362dbc55782b9179229d41f78cb2986730cc49d8ca498672ba45d689bf0dd2233c4b2888f178a284c4e78c8711da1374619888f178a321c26e88ed175a26fc37488cf12ca2ab44c78c8519ae2b6c5598cc6990b24ec6424c3393f2078c094865118662e1445a8a73155e25241a08b78998f2e1466389d3128d2ace5378ab314262a345578cd3173a32cc004827b0ab22afc60d89a71379) (q (ReplayFast.packedGroup 6 0x331446d896710da24ec46f8971105622c452c8a6f187d2c3e5948cc511b62d6446f893f128624cc4f685c1159a2c3c6038c7a98732ca44a1893f127630e456689ed12ea25c44f48833071e133432f891e93d32ca449d886d13d21a0c4d44c3f954a30fa480c6c1032a2402536ccc514d921b65068bf1066a2d044368c2c956f313c55b89ab134e290c62c8ac995922db24b5ccc512d521b643688d3174e2fc419a8c7114e625cc4dd8cc5169225c449985b310de30c447f88dd127e250c4f68acd126616cc44a89ab134e25c43bb889307d22bd4459895d18f2312455c8b5f0e0a27d2437cc2712c627f2436c8ff11a624245d38bf1066a31c45398973137622546628b49105621b4437800b15fe26b45948ba712e21e4c57949ad984e1ddc1f489ad151a2ba46508ccb1156308c5bb8b22935b2ca44b88af2974f2ca44698ba717e231c45398cc51692237c49f8943135a22ec52388d7149228945148a5912022dc463d8c0d16662b3464989ed15ba03dc3e889f3184e28045448575101a30d458c878f17552806594868714021ad44ad899292e733144b9898916b125ce5948c4f127e250c4b989ed159a31ec49985c1027a33145ac88df134e26ac669874514b629f42758ac299a7334c4628abd151a32dc4ae8a5899a7054c6694973986233145a48b2711e22d644d589a710560bac4b98aaf09d62e845268ccc92e725cc5ce8cc517622d624b9c6b504621ca44b9895514ca24244698cc516922c9c41582eb11e22d6452d8c71112a2fc419a87451712203449a8b8f15520d6c562814717962cfc63c49739862165c35a8cc516922c9c41582eb16b2296c4d589a712e625bc4ba8971179e28e453e8a2f199a1cb463c874504ca2e242ba892b124a203455a838f12c2304435884cc98e3234c6188b2917e20cd466289ab134e24fc4a1897118e226ec52e8a7319362d646198b2914e6297452d8973127e25bc4a18a7d0f0e2dcc5e78bcd173a3102619cccd0e8a054c61982eb185223a44b18c7919a617045ce8b15168a1ad4004838d171631245dd841f172d326e6628c9a98e329746188b29198a326c6388aaf10be2d644c48aa31356269c49f894310d630c46628c9b18e22abc49d8c7d127e250c43a8c31198a326c6388aaf16b226245518b4914ee254c50d8c2710021a1c5398c3d0ef217045488bd3152d29de61888d312122ca444c8cc5193631c4557885f11e22d645a48bf1066a26ac4d3893f12860e3c4b08a771862325c6388aaf149e309c5398c3d10022bc253bcccd14ee156459f8bcb158a0fa461388010d6626845fc8271092a299c5aa8b4d172d21d641589d9126621d42e0896d19a521ae63c88e9199a156443585c1162a2f4c5a2838d04ca31a2435c93b18fa24fc4a1886b11b130ce49d8c7d127e250c41589d9126630cc43a4a1b992e242450d889910da295442f88f107d22f942fd8bff158a1dfc5bb8c1f11f1236646c8a18972f25bc4ba8b96958724ec4998617027a115c5c48ac30796199462b4b4d84ca0e645a6838d014a2cdc5708b39171224945f74c29927631f4662893f128630a46188b29134e26ac5958b2914e6297452d8973127e25bc4a18a7d16422f3c4398b9d16d52cae6668a730e8a33145a4893b16562a0c5ac8b2704ca2ec41758b9d162a23a435a80e717b631e455e89ff100228fa595ca7314ba296c4b9896f179e2e745b54c29926627b42e08875185223624d6c8df135a29645958ae918ce313c47f88d3165225e459988d111be12f45f883351356269c49f8943196e332c4b48bcb126e256c38581fb19a6170416f8afb1689319e5398b2912b6250c49f8c67159a27b46628b490836309c3438a8d13261ad450084e119522e7435a8c37105621c45458ba513ca24b449284e119520b7c5988b1512b620ac4448885122a3014343897112ea2fc40f48bdb15a20cd45de8a9f106220044dd839f0dd232d45e58c7917ee1b0445a49e597e20cd45a08c2c951720ac57f84e119520b7c2098a8b124a2cc45cc895b16e22ccc48a8c4713c9265648080eb132925e662788ff11a62ca46188943127e24ec61c8acd13da2fc419a897919962f2c07788d1134e26ac65b8559112a2a1c4b7897514ba256c5b585c1162a24bc5ed8959153e231c66c4b2b941a2fc419a8b41185926b66068a0d16522dc44a1893f18f62b344f6893b15ba29cc5998a8b17e20cd45a089ad1656256c2708993040a32546168c31174e2ca4469890917e20cd4539895b13261ad455e89bb16d62c542e088cd14ba26a44488a1f150e33145a4896f12ea002c4978aff12b2324c46380f70cba27740d389f3184e29fc3438a89125a20344e28bdb16322a7c3c78cb5120127ce47f89f295bb234c64b8b3313522fc419a8cc5169226ac4d3897512e22b744ad84e116d6170416f8b9d16621ad40f4888713ce24c45cf8c27143a296c4dd800b07d22fd2606ca0d17e20cd45a08c2d11fe234c5948943127e31ec56689ed14e62ba45468a8717e20cd449d8ccb179603bc4ad8b6b181a264c58a802301ce2f6c4188a3e91a730145064c899862291c4698c88941b2ca46278a0d10f2276c48e893b18fe31f456689c710fa27b45d28b71166628446498b09197232ec5744b099652313c5b88b33161231dc6628b49135625cc4ba8971150e309c56b88fb186a) (ReplayFast.packedGroup 4 0x320c594893f12862c545aa88331615320e2018847071e320c6188a0d11a624246278ae917e20cd45a08c2d198a2d244c48b2711e2259c4658a21148e20ac44c89dd01d62b2453a82eb10662a5443688df097a26ac49d897512e2310c16f8b9d17322cc407384cd0cbe24a449281f711c623dc5e58ac515520f2c488898317ce31646138ab907de272a621cae912ce237c25e89ab134e310c53589369907320c59982df166230e2564cc4f12ce2ba446589ab134e33345218ac918952ade662837916b124de49b8ab71999259e43688df127625c44b38a5712ca2ca452b882b12ce21b446f896314b231ec63b868313d525964b288b114b229bc5138ae5176122c6415886d116125966628b5894af2ca44b3886d11be24fc49d894312e2295c4f68acd18f629645378963144d259e5948967134e26ac46f893f128625c44b289331892054c6628b58989325944b38cc513362c2c35b8b58926724cc4f685c10b660fac5668c7b14b229bc62489fd137a29b461e499b98f233145ac8a0d0d6e2e742df82df166220ac4b28bf1066a2d044ba897115d2197c2668c2d11a629e46188bf1066a11345e5899b198a2d244c48b271356269c17588b511d22ae466a8ccd111e22ba4b3ccc512ea25c44b38b5911b60e3c3bc8b0f187e31d432f8a92987f))) (q (ReplayFast.packedGroup 2 0x2dbc0a389eb133631d2627ca0d189e30c45f88335168230b44a1893f10da2b344ec8899143e259c57488cb148e26ac4d38ccd1592290c4ca486d941a2fc419a8b41185a2ba44b3886d12762eb45da4b49986228345748bf1066a2d046168cc51692262459388f112ce232c5108a47105622644ee80eb1592) (q (ReplayFast.packedGroup 1 0x2d245ac4a0d941a29e45f88335168230b44a1893f10da2b344ec8899143e27b44b38ae9119631e44768c8904c22dbc4b58c4e96df2dbc480896696df) (ReplayFast.packedGroup 0 0xa0d12c2313c55b8943127e21b456689ed198a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001200080082001000010000000440040000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001200080082001000010000000440040000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  exact peel_all [9,34,58,90,102,106,136,156,169,175,187,201,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b45,b51,b53,b68,b78,b84,b87,b93,b100,b102,b117,b121]) rfl
