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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 472235418401)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 134702591025205) (leaf 72018481422339)) (leaf 5218380))) (.fork (.fork (.fork (leaf 50223069) (leaf 990405230067978467210733617168)) (leaf 4440573)) (.fork (leaf 35737416622125) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 57596769)) (leaf 54303183)) (.fork (.fork (leaf 53205321) (leaf 70927023824991)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 46574649350)) (leaf 101717107974313)) (.fork (leaf 423508435741) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 26941189365801)) (leaf 4424161)) (.fork (.fork (leaf 53565813) (leaf 58039191)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4424189) (leaf 443375084243)) (leaf 413038174977)) (.fork (leaf 22541129293829) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 70926620958809)) (leaf 98)) (.fork (.fork (leaf 575) (leaf 657)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 50976825) (leaf 1242968575382764907675556167798)) (leaf 123709890928845)) (.fork (leaf 123709085196433) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 29 11 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 4243797)) (leaf 437603017411)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57219891)) (leaf 4522465))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 109411541508227)) (leaf 53332555767885)) (.fork (leaf 96214716899371) (leaf 48502539)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 54712833)) (leaf 48857825)) (.fork (.fork (leaf 58203051) (leaf 1129071441495734758279226654792)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 51681423) (leaf 53221707)) (leaf 48588161060)) (.fork (leaf 655) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 846815668756404478836625522758)) (leaf 35736342732817)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4588033)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 66524279136309)) (leaf 461765157637)) (.fork (leaf 47834326425623) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 43891023967)) (leaf 105015105675311)) (.fork (.fork (leaf 140204578660475) (leaf 55531042086981)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 48453926946) (leaf 827006209981051255601953849414)) (leaf 69823350956087)) (.fork (leaf 101716973494325) (leaf 122609976631495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC false 11 23 1 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 47782756376)) (leaf 69827243729007)) (.fork (.fork (leaf 57056031) (leaf 5021876)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 52828443) (leaf 119311441764563)) (leaf 639)) (.fork (leaf 113809185431687) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4424137)) (leaf 136905372803303)) (.fork (.fork (leaf 461496689413) (leaf 66528305913909)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 412903940865)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 96216999387271)) (leaf 50370543)) (.fork (.fork (leaf 424985010975) (leaf 66524279119897)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1257824460501553204927940493436)) (leaf 396124676821)) (.fork (leaf 120406926319643) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 140204578824415)) (leaf 34638307680279)) (.fork (.fork (leaf 48051224604) (leaf 585)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 53926305) (leaf 891386950410702958152473182248)) (leaf 1163737994057491022557568221270)) (.fork (leaf 140204713140347) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC false 19 39 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC false 19 5 (by decide))⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 69825498701903)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 50599947) (leaf 106115557138605)) (leaf 4268551))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 66526963769429)) (leaf 46843117578)) (.fork (leaf 4473319) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 52078248024)) (leaf 132507192058031)) (.fork (.fork (leaf 53795217) (leaf 123709085573321)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 405118362349) (leaf 128107668906181)) (leaf 4325755)) (.fork (leaf 861672762837928402911926845516) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1084492905179650891422031331382)) (leaf 421897626393)) (.fork (.fork (leaf 52232775720983) (leaf 47380054034)) (leaf 4555191))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 1267728283084220674327277469824)) (leaf 58383297)) (.fork (leaf 631) (leaf 390084141765)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 708149458509379421723259224078)) (leaf 123710025179297)) (.fork (leaf 1079557465668652625655670014100) (leaf 4555265))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 56875785)) (leaf 4473301)) (.fork (leaf 57039645) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC false 25 51 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4505987)) (leaf 141302345244833)) (.fork (.fork (leaf 109411004637315) (leaf 125908377215173)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1049828770395719859609753681960)) (leaf 53554823278)) (.fork (leaf 44531361882121) (leaf 408205746933)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 123709622395033)) (leaf 58186665)) (.fork (.fork (leaf 469013799703) (leaf 455321920243)) (leaf 56859399))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141303956299993)) (leaf 53942691)) (.fork (leaf 405386830573) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 460154348287)) (leaf 49633173)) (.fork (.fork (leaf 22541129293831) (leaf 50780193)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57990033)) (leaf 4210999)) (.fork (leaf 4432411) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 49485699)) (leaf 55253571)) (.fork (.fork (leaf 140203907735727) (leaf 1030033818471898054197563752480)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 140204578889967)) (leaf 112707257376845)) (.fork (leaf 4424105) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(incC false 16 33 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 124808731320451)) (leaf 106114751783085)) (.fork (.fork (leaf 4424097) (leaf 51484791)) (leaf 58384669))) (.fork (.fork (.fork (leaf 673) (leaf 112705378295821)) (leaf 955748349207967563039883952259)) (.fork (leaf 127007083520135) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 95118829920301)) (leaf 4497955)) (.fork (.fork (leaf 54762930304) (leaf 1105924)) (leaf 4424117))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 469148033815)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4211023) (leaf 49649559))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 414783218435)) (leaf 122606352326811)) (.fork (.fork (leaf 49665945) (leaf 4506057)) (leaf 50944053))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4489713)) (leaf 114912858317001)) (.fork (leaf 48929945346057) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 57809787)) (leaf 138001394393243)) (.fork (.fork (leaf 411561599739) (leaf 140204577906811)) (leaf 4424141))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4563499)) (leaf 4456865)) (.fork (leaf 138003407855771) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC false 20 40 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC false 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4211027)) (leaf 455456154355)) (.fork (.fork (leaf 136905372803241) (leaf 4260209)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4506095) (leaf 4588003)) (leaf 48699171)) (.fork (leaf 124805644050563) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4211043)) (leaf 645)) (.fork (.fork (leaf 70927023349823) (leaf 99517815234611)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 454113813233)) (leaf 131407143362735)) (.fork (leaf 85214097530891) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136905775440055)) (leaf 4522421)) (.fork (.fork (leaf 130307497500845) (leaf 61029271330831)) (leaf 54335955))) (.fork (.fork (.fork (leaf 53598585) (leaf 66528037642341)) (leaf 141304224555201)) (.fork (leaf 123709085556881) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 132506789388489)) (leaf 35736342749201)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 114912724082765)) (leaf 4235779))) (.fork (.fork (.fork (leaf 52418793) (leaf 85221748859011)) (leaf 26939175854089)) (.fork (leaf 55530505150469) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 53328528793617)) (leaf 4309265)) (.fork (.fork (leaf 55614063) (leaf 443777786579)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 4522401) (leaf 56154801)) (leaf 72022507970563)) (.fork (leaf 439213826761) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4440541)) (leaf 4210987)) (.fork (.fork (leaf 136905641205941) (leaf 53332287348761)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 476933612333) (leaf 673482905652448238364382052364)) (leaf 4555235)) (.fork (leaf 4210975) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1138976170883411369896697168012)) (leaf 44533509398537)) (.fork (.fork (leaf 4473237) (leaf 132506252353737)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4563499) (leaf 425119245087)) (leaf 85214231765019)) (.fork (leaf 4506031) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 47830836387863)) (leaf 136905775440087)) (.fork (leaf 112713566101581) (leaf 52074687))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4358443)) (leaf 807196751205625974773244248070)) (.fork (leaf 70926889525345) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 38521659407)) (leaf 35738356211759)) (.fork (.fork (leaf 40132468775) (leaf 97318389293101)) (leaf 53582199))) (.fork (.fork (.fork (leaf 50198970428) (leaf 409682322167)) (leaf 69827243532351)) (.fork (leaf 51353703) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 132504104607917)) (leaf 49305453)) (.fork (.fork (leaf 4358513) (leaf 135805726941411)) (leaf 428072395559))) (.fork (.fork (.fork (leaf 50419701) (leaf 4538849)) (leaf 4456927)) (.fork (leaf 1188499817268455153417153937504) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 51337317)) (leaf 114912858284177)) (.fork (.fork (leaf 4424177) (leaf 4211031)) (leaf 48317141))) (.fork (.fork (.fork (leaf 4538837) (leaf 62127843434573)) (leaf 131407277777123)) (.fork (leaf 53332555767837) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4522393)) (leaf 70926889607285)) (.fork (.fork (leaf 52254933) (leaf 53975463)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 55941783) (leaf 58219437)) (leaf 18144022437905)) (.fork (leaf 935920755438411884356153589818) (leaf 141303419363537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 70926889607277)) (leaf 397601252055)) (.fork (.fork (leaf 35738356211743) (leaf 141304358904033)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 35736342749209)) (leaf 99509896388659)) (.fork (leaf 50763807) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 137997233135739)) (leaf 57645927)) (.fork (.fork (leaf 50812965) (leaf 56515293)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4456857) (leaf 67627817787491)) (leaf 50010051)) (.fork (leaf 53959077) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 96210421899279)) (leaf 4309361)) (.fork (.fork (leaf 4489697) (leaf 4465183)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 438945358537)) (leaf 1188499817268446144018875940960)) (.fork (leaf 70927023825015) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 49059663)) (leaf 51320931)) (.fork (.fork (leaf 4522451) (leaf 4456849)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4374827) (leaf 123708011454617)) (leaf 402299445987)) (.fork (leaf 593) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 7 (by decide)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC false 21 10 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4243755)) (leaf 52883652708)) (.fork (.fork (leaf 70926889525313) (leaf 53025075)) (leaf 4227357))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 411293131515)) (leaf 439079592649)) (.fork (leaf 1143928535577249675705230868558) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 56695539)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 124802288099427) (leaf 1228113899115955198962762645616)) (leaf 4309291))) (.fork (.fork (.fork (leaf 57285435) (leaf 51675545682)) (leaf 52231030431771)) (.fork (leaf 70927023611969) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1143923699357457876775989264462)) (leaf 55401045)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4440525)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 42817151055) (leaf 50616333)) (leaf 469282267927)) (.fork (leaf 29138736029701) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 85214097530899)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 138003542139035)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 136904835915945)) (leaf 132506789159081)) (.fork (leaf 4555201) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4407687)) (leaf 132507057627309)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 46173003905)) (leaf 55433817))) (.fork (.fork (.fork (leaf 402433680099) (leaf 70926621089889)) (leaf 114912724066449)) (.fork (leaf 55761537) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 42280214599)) (leaf 46732801122309)) (.fork (.fork (leaf 4587981) (leaf 127005338427527)) (leaf 48142047))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4424089)) (leaf 4596271)) (.fork (leaf 101716972740661) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 42951385169)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 412769706753) (leaf 54843921)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 119311307448473)) (leaf 70927023743073)) (.fork (leaf 68727597867061) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 140203773255855)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53008689) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4292987) (leaf 990414902064898750246649167888)) (leaf 118211393167559)) (.fork (leaf 4432411) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1134023806189564056888371396682)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 112706183635021) (leaf 4440501)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 601) (leaf 26)) (leaf 43432789811215)) (.fork (leaf 45636067449) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 52058301)) (leaf 50796579)) (.fork (.fork (leaf 4227457) (leaf 437468783299)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 435992208065) (leaf 72019286745091)) (leaf 473443525411)) (.fork (leaf 100617059360903) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 679)) (leaf 4227373)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4260167)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4489645)) (leaf 53330676293649)) (.fork (leaf 4374813) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 478275953455)) (leaf 53332690001951)) (.fork (.fork (leaf 99515801968661) (leaf 103916265447477)) (leaf 681))) (.fork (.fork (.fork (leaf 4407775) (leaf 70927023808609)) (leaf 96218475782191)) (.fork (leaf 130) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 116008879808643)) (leaf 80823433846787)) (.fork (.fork (leaf 4440533) (leaf 1010224360840251973481320742936)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 57072417)) (leaf 120407194820635)) (.fork (leaf 53823291506) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 1158785629216065251710269030484)) (leaf 4587977)) (.fork (.fork (leaf 4522423) (leaf 4407695)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4587983) (leaf 62126769446957)) (leaf 95115071070253)) (.fork (leaf 473577759523) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53689057392)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 72022507954179) (leaf 464584073995)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4292893) (leaf 22541666164743)) (leaf 405252596461)) (.fork (leaf 128108608643271) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 39058595863)) (leaf 45501833335)) (.fork (.fork (leaf 117111747322053) (leaf 841863304062557166928214392852)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 122) (leaf 4407755)) (leaf 74225826193411)) (.fork (leaf 47797941) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 58384719)) (leaf 35737953558581)) (.fork (.fork (leaf 18143082831881) (leaf 112707257475149)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 55237185)) (leaf 123705863954577)) (.fork (leaf 4235779) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4292929)) (leaf 53778831)) (.fork (.fork (leaf 4489679) (leaf 89619258433539)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 625)) (leaf 30238650343447)) (.fork (leaf 16079734143533146123) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 475188568873)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4374801) (leaf 22541666164741)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 48682785) (leaf 127008828350631)) (leaf 4342043)) (.fork (leaf 408071512821) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4260111)) (leaf 47978187)) (.fork (.fork (leaf 44) (leaf 4489665)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 4440523) (leaf 69826975031351)) (leaf 871577492225609516479488393296)) (.fork (leaf 4506001) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 467671458581)) (leaf 80814775779332)) (.fork (.fork (leaf 53332690051161) (leaf 53331750412305)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4506029) (leaf 45099130993)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4588017) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 67627683438643)) (leaf 137997233119347)) (.fork (.fork (leaf 57662313) (leaf 106115288703129)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 404984128237)) (leaf 103915996749877)) (.fork (leaf 4424129) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4555249)) (leaf 5014110)) (.fork (.fork (leaf 42334217707533) (leaf 58384705)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 54696447) (leaf 4211019)) (leaf 55958169)) (.fork (leaf 141303956250817) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 881482221023039860632889884708)) (leaf 107211175518211)) (.fork (leaf 57105189) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 4538769) (leaf 1049843277800703140339202981928)) (leaf 455590388467)) (.fork (leaf 136905372803273) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 51132995575837)) (leaf 665)) (.fork (.fork (leaf 4342109) (leaf 97318390292525)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 451026428647)) (leaf 4587989)) (.fork (leaf 4407767) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 13745036271621)) (leaf 4407759)) (.fork (.fork (leaf 53330676293661) (leaf 414246281987)) (leaf 4538755))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 792320313167227029817276104736)) (leaf 653)) (.fork (leaf 56482521) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 70926084087873)) (leaf 54532587)) (.fork (.fork (leaf 397735486167) (leaf 4268551)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1143928535577249675704961974350)) (leaf 51944013910)) (.fork (leaf 132503030833297) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 141303956250849)) (leaf 4440531)) (.fork (.fork (leaf 4530727) (leaf 33538661785629)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 127005338443943)) (leaf 91819355463811)) (.fork (leaf 55073325) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC false 20 40 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4473299)) (leaf 68727329169461)) (.fork (.fork (leaf 44964896879) (leaf 12644987756547)) (leaf 54680061))) (.fork (.fork (.fork (leaf 51304545) (leaf 52642485)) (leaf 4456961)) (.fork (leaf 135804653084887) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 132506252353741)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4334095) (leaf 132507057823917)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 130306155323469)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4465183)) (leaf 114912724033613)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 99509896421429)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140202833862863)) (leaf 140200686117039)) (.fork (leaf 1158785629363652716749034520660) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 441898509007)) (leaf 123710025179351)) (.fork (.fork (leaf 95115071037453) (leaf 4407779)) (leaf 55777923))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 139104664461493)) (leaf 54122937)) (.fork (leaf 4325725) (leaf 416125559561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54893079)) (leaf 414380516099)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4505991)) (leaf 51894441))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4358523)) (leaf 35737953542169)) (.fork (leaf 443643552467) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 102814740275227)) (leaf 4407703)) (.fork (.fork (leaf 106115691372719) (leaf 48497367)) (leaf 55024167))) (.fork (.fork (.fork (leaf 395990442709) (leaf 114912724066501)) (leaf 52435179)) (.fork (leaf 140204578824383) (leaf 51878055))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 54155709)) (leaf 51138609226)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53762445)) (leaf 56351433))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4522453)) (leaf 822024830477183337389646970892)) (.fork (leaf 464449839883) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 70927023743041)) (leaf 139103322218701)) (.fork (.fork (leaf 127008828317795) (leaf 4227381)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 400822870753) (leaf 15971647750865510403)) (leaf 70926889394241)) (.fork (leaf 95111849844781) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(incC false 20 40 7 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4972590)) (leaf 69826572574767)) (.fork (.fork (leaf 53017886822) (leaf 4366867)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1163730740281207899548793618518)) (leaf 4260161)) (.fork (leaf 1005271995260933923337441165334) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 4211039)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 931005867666333557036501762104)) (leaf 4227441))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 16084304263614980227)) (leaf 411158897403)) (.fork (leaf 583) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 70925010329689)) (leaf 68726792233005)) (.fork (.fork (leaf 4292909) (leaf 125909316690019)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 56679153) (leaf 4374835)) (leaf 96214716899343)) (.fork (leaf 437334549187) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 47596229)) (leaf 443509318355)) (.fork (leaf 53332689936415) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1109271653573455062323789299776)) (leaf 414514750211)) (.fork (leaf 105015105871919) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 52238547)) (leaf 473846227747)) (.fork (.fork (leaf 52617515) (leaf 50870140998)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 58384753)) (leaf 4407783)) (.fork (leaf 138001260109979) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4407683)) (leaf 4301323)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 633)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58384671)) (leaf 134705544077493)) (.fork (leaf 4473335) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 138001528610971)) (leaf 72019286728707)) (.fork (.fork (leaf 132503030849709) (leaf 54091759734)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 53420589164) (leaf 76424849481731)) (leaf 436126442177)) (.fork (leaf 426461586213) (leaf 51140685)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 127004935774343)) (leaf 134702322458677)) (.fork (.fork (leaf 464852542219) (leaf 473711993635)) (leaf 4342113))) (.fork (.fork (.fork (leaf 43756789853) (leaf 96211495673871)) (leaf 467402990357)) (.fork (leaf 58384761) (leaf 851768033450251791294456725528))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(monoC false 29 9 (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(endC h 20 false (by decide)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC false 28 57 9 (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 50467438656)) (leaf 123709622493385)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 68726792429613)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4489711)) (leaf 4325661)) (.fork (leaf 66527500738601) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 52232641470487)) (leaf 52229017165851)) (.fork (.fork (leaf 132506789404841) (leaf 1188490447982663666200514658400)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 54352341) (leaf 141304224686305)) (leaf 250)) (.fork (leaf 1030033819615609698666218127392) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 118210990497927)) (leaf 39033266823171)) (.fork (.fork (leaf 58384665) (leaf 120406926254107)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 123705863954585)) (leaf 931005867666333555936184696888)) (.fork (leaf 52212482138) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 99517816152117)) (leaf 4260193)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 50042823)) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 58384741) (leaf 34636696870927)) (leaf 473980461859)) (.fork (leaf 91818818592899) (leaf 4456855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1247918824308831417896466317432)) (leaf 635)) (.fork (.fork (leaf 56122029) (leaf 48158433)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 467537224469) (leaf 85222151577731)) (leaf 4530727)) (.fork (leaf 58022805) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 46977351692)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 113811198697607) (leaf 119311441666201)) (leaf 172))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 42334217674757)) (leaf 56892171)) (.fork (leaf 70926621089897) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4571553)) (leaf 615)) (.fork (.fork (leaf 56548065) (leaf 57629541)) (leaf 49436541))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53286355050)) (leaf 423374201629)) (.fork (leaf 137997098901619) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 55974555)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 58384725) (leaf 56924943)) (leaf 415857091337))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 131405666967751)) (leaf 136901614280857)) (.fork (leaf 4473315) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(monoC false 7 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 27 8 (by decide))⟩,(monoC false 14 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 23 9 (by decide))⟩,(incC false 21 43 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 911196409186092210184164016176)) (leaf 124802288083011)) (.fork (.fork (leaf 17043571204103) (leaf 4260135)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 475054334761) (leaf 44531361898505)) (leaf 130304007577645)) (.fork (leaf 48731943) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 53385567)) (leaf 132505178546321)) (.fork (.fork (leaf 106113677861009) (leaf 70926889590881)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4260159)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 48715557)) (leaf 139100905971885)) (.fork (.fork (leaf 453979579121) (leaf 408339981045)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 4243741)) (leaf 88520954929301)) (.fork (leaf 4227417) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 1109252612881106658073752371264)) (leaf 58006419)) (.fork (leaf 911196409186092210184164016208) (leaf 4473289))) (.fork (.fork (.fork (leaf 4506083) (leaf 1247920940039705221737177874552)) (leaf 135805190037671)) (.fork (leaf 85214231748619) (leaf 400420168417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 99513654517813)) (leaf 402165211875)) (.fork (.fork (leaf 138003407790235) (leaf 68727732084829)) (leaf 4456945))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4473337)) (leaf 127008023060679)) (.fork (leaf 68727060930605) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4489729)) (leaf 99517413531813)) (.fork (.fork (leaf 48322293) (leaf 118207768879239)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 123709085556937)) (leaf 111610833232003)) (.fork (leaf 931005867408065628105368862776) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 62129722662957)) (leaf 4227449)) (.fork (.fork (leaf 88521357598865) (leaf 4260223)) (leaf 57269049))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4489633)) (leaf 87421443301511)) (.fork (leaf 136904298930329) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 123709085573325)) (leaf 124808194449539)) (.fork (.fork (leaf 47421063) (leaf 402030977763)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4366867)) (leaf 911196409186092209084383756336)) (.fork (leaf 4497955) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(incC false 12 24 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(incC false 12 24 3 (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 688339999733882083300511727622)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4588021) (leaf 62125695688749)) (leaf 4301323))) (.fork (.fork (.fork (leaf 460020114175) (leaf 911196409186092210183895384112)) (leaf 136904298930377)) (.fork (leaf 693292364427837485998026178580) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 72019286777859)) (leaf 99509627953173)) (.fork (.fork (leaf 4276505) (leaf 4260113)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 56367819) (leaf 48338679)) (leaf 4456953)) (.fork (leaf 401896743651) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 945862961526514563876414799934)) (leaf 132507192074449)) (.fork (.fork (leaf 54663675) (leaf 426595820325)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1138976170440675999679115264076)) (leaf 985462536780692576485103419406)) (.fork (leaf 413172409089) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1238016210762704572061983604852)) (leaf 56171187)) (.fork (.fork (leaf 70926889607261) (leaf 95115071037483)) (leaf 53746059))) (.fork (.fork (.fork (leaf 49993665) (leaf 577)) (leaf 53331750412365)) (.fork (leaf 4276533) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC false 8 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC false 17 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 132506252353681)) (leaf 131407143526567)) (.fork (.fork (leaf 51173457) (leaf 35736342732825)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 47961801) (leaf 124807791796355)) (leaf 1138976170883411369896697167948)) (.fork (leaf 403507553001) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 29139004497941)) (leaf 4456887)) (.fork (.fork (leaf 42686259806) (leaf 141303419248833)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4407727) (leaf 4555237)) (leaf 47601309)) (.fork (leaf 51124299) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 49256295)) (leaf 24740152582149)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 69827109511223)) (leaf 5218911))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 127007486189767)) (leaf 4456879)) (.fork (leaf 4325697) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 16084238292916330507)) (leaf 52822711)) (.fork (.fork (leaf 4292907) (leaf 4292895)) (leaf 4522493))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 649)) (leaf 56138415)) (.fork (leaf 49527799858) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(monoC false 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(monoC false 13 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 432904823479)) (leaf 56531679)) (.fork (.fork (leaf 135805190037703) (leaf 69823216607263)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136904835670185)) (leaf 58384685)) (.fork (leaf 641) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4260151)) (leaf 54876693)) (.fork (.fork (leaf 48895803) (leaf 7129)) (leaf 141303419363565))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 461630923525)) (leaf 49930502200)) (.fork (leaf 52615425) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66524816023605)) (leaf 461362455301)) (.fork (.fork (leaf 51407077454) (leaf 737863646672391243276268879882)) (leaf 400554402529))) (.fork (.fork (.fork (leaf 4227393) (leaf 107212249784323)) (leaf 50993211)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 466060649233)) (leaf 49239909)) (.fork (leaf 53330676293663) (leaf 4440451))) (.fork (.fork (.fork (leaf 4571585) (leaf 55040553)) (leaf 53152120936)) (.fork (leaf 1163737994057491022556762914902) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC false 11 3 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 59930430972003)) (leaf 4424149)) (.fork (.fork (leaf 4407791) (leaf 69825364418639)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 139105067032699)) (leaf 1084509830362490931464203714614)) (.fork (leaf 69823216672815) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4342045)) (leaf 54494462076)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 112713163448397)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 48934106488855)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 34638307647519)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 643)) (leaf 51533949))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 846815668756377456688769843222)) (leaf 67627683438675)) (.fork (leaf 4456905) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 7147429601283)) (leaf 40669405231)) (.fork (.fork (leaf 64328477483107) (leaf 4243805)) (leaf 49272681))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 50960439)) (leaf 4210991)) (.fork (leaf 4555177) (leaf 51517563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 13 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 134702322327605)) (leaf 51861669)) (.fork (.fork (leaf 69827243728991) (leaf 56302275)) (leaf 4309293))) (.fork (.fork (.fork (leaf 54139323) (leaf 131403384938543)) (leaf 464315605771)) (.fork (leaf 52232641437767) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 4391293)) (leaf 47235773)) (.fork (.fork (leaf 647) (leaf 54499815)) (leaf 53002939))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 4292891)) (leaf 1153833264669796396540917596242)) (.fork (leaf 99517816021045) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 43433863553039)) (leaf 141304358772929)) (.fork (.fork (leaf 130303739125805) (leaf 29139004465157)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 97318390276241)) (leaf 4407799)) (.fork (leaf 95117218521101) (leaf 431025546033)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 762606125262424593148619816980)) (leaf 69823350956063)) (.fork (.fork (leaf 50601672770) (leaf 4473257)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4571561) (leaf 112706183602251)) (leaf 4440493)) (.fork (leaf 1223161534459014884902752075886) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 226)) (leaf 123710025162959)) (.fork (.fork (leaf 136901614280873) (leaf 88521357615247)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 40266702889)) (leaf 106114751766673)) (.fork (leaf 4489725) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 127008962797667)) (leaf 4506061)) (.fork (.fork (leaf 100617059377319) (leaf 423642669853)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 767577834835439091427274276902)) (leaf 1109271653573455062324326301760)) (.fork (leaf 119307280507029) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4571565)) (leaf 434515632827)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53332555702301)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4506097) (leaf 118209782145159)) (leaf 4473241)) (.fork (leaf 58384693) (leaf 49076049)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 101717107974297)) (leaf 57088803)) (.fork (.fork (leaf 4276565) (leaf 4276581)) (leaf 4211015))) (.fork (.fork (.fork (leaf 465926415121) (leaf 400688636641)) (leaf 671)) (.fork (leaf 55204413) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC false 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 23 47 6 (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 131404458745903)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 42682916941) (leaf 124806046703747)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 35738356146207)) (leaf 4358525)) (.fork (leaf 57613155) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4489647)) (leaf 408474215157)) (.fork (.fork (leaf 68725718556701) (leaf 871577492225609516479219892256)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53331750395921)) (leaf 599)) (.fork (leaf 4227429) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 123708011454623)) (leaf 96217938911367)) (.fork (.fork (leaf 623) (leaf 1158785629363652716749034913876)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 87421577420827)) (leaf 4210959)) (.fork (leaf 76425118900227) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 48722395174)) (leaf 4555181)) (.fork (leaf 131403384741935) (leaf 56711925))) (.fork (.fork (.fork (leaf 55220799) (leaf 58384737)) (leaf 25839664226311)) (.fork (leaf 101716973658265) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32fe1d28bb9176a2ebc5ec87f514e2181457f8cab0e3632fc2984cd1995e32a42c488e314a6033c3028a8d190133564ad86ff0b36331c61f8c3b0c16129466a8c73156e31dc61f82a103721d141b58c7b09660cb41dd85eb09be0af40b18cd099ab0c6c01f840b057a0cb40b18cd396c2328620a8ca1046533462aa8232998f24b461f8cc6999f08446208ccd851208ca665cc41199324b4663c9a90465331657b8afd16022c0c3cf4cc394a633063028a8c997f268422f4bd999520e9406787f50eba18143468a8d17b232f61408cb49977191c30584a516c2102c1964cb98aaa08ca65bc9e70d020b5265aca15196a2bc457989810a62023426b4cb598e2248c0888837011a260457c85309967100c019895910da05fc658cc5906ed32be3738ca9848232b645d8281142a32ac6568af315f232a2656ccad05ea1efc45d8373050229c40468bb10a6132b608884d7124631c4578898117522eac2988a710d5e0dcc3df4cab95ea2bec654caa918e22604653c8371245329659f8a7699470c6c20584a4993f31dc11c80c311b624e43e98aa514da166c64f84370ca6139c3a987ed02a20bbc61f8233065a17ac15e8c3b02c61054650c5551079327e63b84b3077632340b182bd0bd60cb264ec2631055326e57b8afd0f3e078264ccbdb1925325624e891d0b4612dc5ed817d00de19644298c94992f24b432389a9107a322a64acac5006e19d4649c68d16520b42648caf715fa2aa4638898100d2248c41b8c8f88be14c2646c19509be1aec2aa8c8b882a30e41194c89850601aa643ca11190532163568c838faa11f2640cc8116520b42640c68d17ae0b445958a7098ff123c63ecb830fcd31ee5c28b8718f3123c62f87e698ef290463ac9c518e72adc1c74c718e6a1872637c3930b5531b646885aa98d727242d54c698fbe16aa633c5ab0d3a07b2632c5ab05c207b2631c5ab01f607b2630c5ab121e07b262fc5ab07a207b262ec6170d35316e12c869a98b310d434d4c5795461a6a62ac95d103d314e2fd881e98a308dc40f4c4f882e207a626c04b103d312e542881e98931c5440f4c4786da207a622c545103d310e3bc881e9883207c34784c0987f207c16984c0987b207c07484c09877207c53984c09873207c44f84c0986f16ac10380f6986b16ac1f480f6986716ac00d80f6986316ac56a80f6985f207c41483cc985b207c26383cc9857207c08183cc9853207c48b83cc984f28c434d4c2581ee1b242d54c2381ee0c2c2d54c2181ee212c2d54c1f81ee13a42d54c1d86861a6a60dc8850d35306628f869a982f059434d4c1592de1a6a609c60d0d353046125869a981f1e3434d4c0d88521a6a605c05f0d353026206869a980f1a6c02182dc980b1a6c38782dc98071a6c45482dc98031a6c29d82dc97ff1a6c0c082dc97fb1a6c31682dc97f71a6c13782dc97f31a6c3d682dc97ef1a6c50182dc97eb0f3405b881e97e70f3451f881e97e30f34369881e97df0f3418c881e97db11a407b4beb943e03da5f4c6b901ed2f9e07b80df12192f9607b8a6b12192f8e07b86fd12192f8607b835112192f7e07b889312192f7607b852d12192f6e07b817112192f6607b897f12192f5e07b861912192f5607b882d07992f4e07b810707992f4607b891b07992f3e1d1869a979b0f342c380f697970f340e780f697930f344ec80f6978f043c1e64bc592420f325e1c5c307992f0610483cc977f0fac1e64bbd803a0f325ddc3cd02d600025dcc3cd12ee00025dbc3cd0c2200025dac3cd049e00025d9c3cd0f2200025d8c3cd085a00025d7c3cd00c200025d6c3cd153a00025d5c3cd0e5600025d4c3cd06fe00025d3c50503d92e960a381ec974708bc0f64ba1882207b25cfc04503d92e7654081ec97371c4c0f64b9986ca07b25cbc07b03d92e5650381ec97270b9c0f64b91904a07b25c7c4c503d92e360f68ae90b552e2e0f6877f0b552e261e281ec970f07b425e85aa970b07b41ad85aa970707b445285aa970307b445e84c096ff07b42a784c096fb07b40c884c096f707b44d284c096f311cc16e4b7781460b725baca2b05b92dce36182dc96e30c1c16e4b6f908e0b725b6c2cf09812dae40784c096d3130430d881e96cf097c2604b65898210ec40f4b638982195440f4b6189820a5440f4b5f95860b725aec19d05b92d6e4d682dc96b3192c16e4b57944e0b725aac6bf05b92d4e18082dc96a3210416e4b4f85ba01e434d4b4d85ba281434d4b4b8d3e0b725a4c2dd05c61a6a5a3c2dd0b5a1a6a5a2c2dd03e21a6a5a1c2dd07a61a6a5a0c2dd15ce1a6a59fc2dd01da1a6a59ec59512192cee0ed890c967327ac4864b378956243259ac90d014203da599c6c112192cc648683fb01ed2cbe486802b01ed2cb6486839901ed2cae48688d501ed2ca6486857901ed2c9e486817500012c9616e836f0d352c8e0c582dc9643266c16e4b1f8c6e0b7258ec27d05b92c6e3db82dc9633115c16e4b1780021a9c4864b1588d60002589ca2300012c4635e8000961f1d1c0004b0d87220002585c8cf00012c2600084fd07992c1e000894b07992c1600085ed07992c0e000804107992c06000870d07992bfe00088a707992bf6000853907992bee000898d07992be6000862b07992bde000826d07992bd6000844b07992bce000807707992bc60008a010799) (q (ReplayFast.packedGroup 6 0xd741a988f7120a012448a842b132222c43f185f29c9f38c422a8dff1bf62f9c5d58baf195a0bbc408841919b61b8c2be85d70522062469282ed014a26d40d2834914ca03f411681f30e2139360cb83f50489392e3eb80eb0c462aba724c59b14d9391e41e859a9c8b058c4ad4e43832e0fd41de4deb94da1dcc02488a313ca2a5c6f5868a9c83232424288f30042045c35a8193084a21ec4ef85e5026a02cc0e98389067604141218c050aa2226c50d84af09ba0b1c1f687709c7f030c46d89391a5631642cd88f70dfe38f60248437114626dc0c4807f1ac223642158e1f81022a8470f87b29c7730a46158c2d0d46282c2298a7b05d2002a71cc60b12b538de57b8c3b187a38d617781e10bfa1ed46ff4e31965207fc4fb80eb17b6188c3468aaf1b361f5c2794e3398ee19f45b0889513e238cc44a89f1042231dc33e8b61051238c44ad4e3392b608cc7188c390f8e046c20a4e318c161e2464b88011c1b166c3b38a6d09f60dac6308c651c1931ae21782c514ce0d2c12886850a12292c6258c6b0fb20fbc1c583c7125538be6c984da9c5b2bc46b681309c5718045af897b0f5e38a61298a1d1695334604283df0d2629d4133873909023342713caa91301389649c88da9c4716440f74e218d0e04ca6dfcdbf1541387e431834e9c3b10fc4154e1b9be2380a70cc3c712d1385e28d815e9c2b016c60381e29c27346447e4e119a5207a2707cc6318ce383624787e71b3a198a705c7b91b6305e40a24dff9bfe2bd46fd860517be2f8c6d84e099716113a703c927168e0bea702cc5f18ca123c1b58c7309660c6c1dd840b09be1294305864697af13243be81f897b332a45ec875d14e22f5c3464e0380b621b2700cb5f19c6297c1294dff9bf6181464a8159123a168c25b817d00de19641898c8113422aa45ef8be3195636c26feccaf14e137ee48e85a3096e05f4037865906260e9452987f50eba32626fccba90a6137de30287f505a137d62c48d9b195232626dccdb915dd37ce6c182ed12ea34940c14df19baa25a26f7c9e90ff1375e5ac8d65165a11846eb879e9bdb0fd41e44deb870a37a61ea8de782f226126f2cd3912a1378e6c989ab0d0e2a52647cd4f121132ae57f8c8f1955378668982f7108610fa640c3a50e3610843028a530fea1d746404ddf8cc224226eecbaf176a32d26edcbcf18ba134c1ac88789bb3175416c4dd7962226e26eac3c715dd371e6078bcf185a30a44fa8dc712cd374e4318a549ba325446ab80be9b9f057c28d86209b9b1dec6e5c3f5090537263008c829b8f29544318ae49b8b16442dd4dc38e0e21e26e0c833190536fe1a78dbd90c608b26ddc6fb1b730f1c00a4db795de0f1c56e4cbf809a1ed448e85a3096e05f4037865908320bbc5d78bb517722eec65a81e105020c4c1d28bdb19860b443fa8cbf0c0a2cbc5468a7099872ca4595868d14e21d746614db594a618126d9c12f074a32a43fa85890eba1814279868d03c22cbc5d68db194e232d4657ca8d050133462f18cd1128207446574cd199a207841408daf975a2ecc65a4dad987630fc6d5c415046626a408d4da9891e0cb46398da78636102a6d2cd9d0fcd328661d8c3f1941368e150831b08161294305895a9b4313ec331848e9b3f08e406188db12721f4c5528a6d0b36191c66384df077612cc21b865309ce1d4c3f6815105de2d8c64b4d9d956e1d12639cc73037131d663a80b89b37238c6574ca9819e32a2656c9651959320e14b8c829b3302ac51a4d978d9a0c326cac84d09d9364e094893c9b23177c1114d8f880600ca6c6cac10eb1362e1d088e09b13160c0e54d8793ae19ca6c2c2af0fe1360e24c80ca9b03293c3724d7f866e21d26bec51102a935ee20d804e9af32a2c38c4d7786e222d26bac99d0c7535ce13f87ba9ae3116c0444d6f821a247a6b6c5bf040935ae1f280189ad32b443b54d67876623b26b2c9e70d01358e16088049ac3162c6434d5f83aa321a6aec9e3190d356e33c8c869ab30ae46434d578ffe321a6aacc8708f61a6a613cc27190d354e2ed8c869aa3087c6434d4f87fe321a6a6cabd190d352e3aa8c869a93237c6434d478b02321a6a2c1c7190d350e1788c869a83321c4178c849a7f321c2658c849a7b321c0848c849a77321c2de8c849a73321c1008c849a6f321c1f08c849a6b321c00b8c849a67321c5668c849a63321c3b48c849a5f321c1d78c849a5b321c4758c849a57321c3ed869a9a53321c243869a9a4f1cd40414d258d4a321a691c7350a520f32690c7871909347e2118c849a3b01546424d1b9522321268cc71f1909345e1ba8c849a2b321401a82dc96bf2d7c6424d13990a1d6c16e4d1194a23212687c877190934362898c849a17055c6424d0992c23212683c6031909341620e8c849a07321c3b68c849a03321c1da8c8499ff23bc6424cfd990a163c6434cfb990a201c6434cf9990e129c6424cf7990a03646434cf5990a298c6434cf3990a1bcc6434cf1990a14946434cef990a2a646434ced990a0acc16e4ceb990a1fdc16e4ce9990a0b346434ce7896a3212672c0e31909338e5378c8499c30d546424cdf912e321266eca4f0dca03c266dc6e30afa175c14889750311336664a815899af0f1c2af4c7798ee31cc55b803f0bd60c6c19682a103721d1463d4c89908632145af8b5b1911) (ReplayFast.packedGroup 6 0xb1437c86130d6627bc4018a5f1b122d045878b0b15ee38bc71a8c1118b2003c0a587fb153e23943e784f7108a00a40e08db11bd631646088af3167e29dc34a82a30b622e245b08c77057a391464688951c6627c408d8e3f0f8e31646088b3f18c2319424787e712b636743c4866314b613ec474876710ba129405f860b192e26a447b8233009212c424888a308da39347014e3f86d629b42cd8773107a01242aa88a3046612c423681970fd20d241228e029bd72a943e9893911b6030c72881e1175a2ecc5db8bbb17de2fd46208cb514e20bbc2d083d70466256c1408a890bfa2a3419a87b5038a325410d851510222f9c1b58deb13e2046c4d4860b094a1d9c70784fa9bd70d4c3988477031234940728e4102fe0bb44ba82690c661a8c45884bf0fc62bac1188541020136c662c8b611006362457b8415187630f469582ef03c236c45b0895b082a30f40f08e3116c231dc15e8163191a225452f8d891bd62d844018a5f0cfe38fc64b860b094a1d9c70784fa9bd717f43da827b1bf620ac6568c2710222f9c6f5836a9b6338c455284550fa6106449c86e311b615f406185d70bfa0a443da88d90d4206246fd8d61195a020440889971b6237ca71acaf115e62cfc53b881514861ec46b38b2915ea0bac5868695054616c433f8b89170233ac5af84b9063a2b4c5bd8cff1a0a34045b0882700fa36146b8820b076e164c4f7880314be2d045878b0b15ee21b471a82c50df2184c5ff8c03180a301c54782f9031e003c2d0810502961a8c22986330c8a2a7c02b87cf0a32211433b80290ebe070442b848d0362255422483670e120ba42d28aeb122a12fc4c88269008e0e2419280b30cd20e5c0918a290ab631ac36e8d311a820f5c07285e511e6277c010887b022e10940c986b49c6b226c25782c71c662a943e9893911b6030c71a87d31272236c0618af715e22eb45d781e105de17f43da8dfb195a2044718845504f6106441586e319b630342be85d70522062469280a5136a0d2441a8197041e1354145846d065231bc1f74e359c6e105471a8c770cfa38e406185970042045c35a82c50df2184c396864f060a085c2bb82a516be2c345878af71352046c4f88e7519a22d7c6758af715ea2f446a08d2f1a7634f453886dd07ae04142d08c6b03260684212809f10f6139415b874b080e273c3678a490ada08c43d481851c760bbc54485fd066a1ed40e28c951bfe086c0f08bb3196a0a045468be70a2a0dac40883531a4a1cc423b81889ceb03943b883ed09ba286c4d3842510f639d40618239177630bc0f089951bfe21a43da8999009a20ac3718c27181a15f4082800f0bae277c05380390e621b3c0b9856d03be1ea40248e3b130e0d9c3194e7585de256c6688a89066a071410d8a2f07062f9c1b5852f0d12172c144878910021d9c70784fa9c6b08cc61f8c411c6939664f08d911cb233745c48861174a01945cd8d8716ce1f2c5b48d971a32342447e8d8f1cea2fc40f08e610f6a39dc5f881e11cc21ed44018af71822316472f8c5918222fc40f08af715e62cfc53b8695054616c433f8b89171a12e418e817714be36246f28c111cc2200c33f8c77065a0af4722819505fa2b6c72e8e6b02a2399412d80e105960eec1b584df1946191a72ecc5918222cfc69482d90f062bbc53284a90bde25a4443805b084e228c0c78e5d181137961778c3f0466256c63b832d057a39142aa84df1a522f9c1b58a6d0b361dcc66380490c16228c252805b0816181c4b4831b14ca12a4639850115de123c16c8d551356379272fcaa51cbe1bec254896902fe016a73bc86d1ce20bbc2fe80c311b624e43e98aa518ee19f471c8be706d629b42cd89c3199139d66058af715e62cfc53b82d709161c046758b0d16be297c4018af1102a290c3d88d6716522bd4175882700fa39645b38b6916822c3c25c831d077e361405d869719ba21841bd8d870f96346447e8d8f08da065c1a483c91cea34d40f44e75832e0d241e486989ce716443974e71809a1b8c2be85d7185230bc61f823312b631dc196867d1c72331c2cd8da7154a39be1488e5f03120d3c532822d1cdb29fc6a087109b4f225453689f106d608446308289091e1e246398da7100139ae5af89991a963272734c4b702fa01ba733c3f5032d399662c87ed0ea6139c0bf856100b606244b48e6385da12a437d8aa099473184247895b18e6328c3054e618cc237fa72fc04d0dc615f42eb87d3052224e40c488db018617f417782ed185610c272ecd55184e093272dcbd5185e30d40f94e599b0a205452180bb09720c741bd8ad316f62dfc5c08cff10c234246c387ca9caf046c4f84e3d98b20eec61d8d2b05de17f406188db12721f4c5528be706d629b425987731c7938365b08c77057a391464688951c6627c408d8e0d18b230441dd85fd0186236c49c8be706d629b4259859b0ee610dc41e8049136e15544518189046612c46248c551c0625a4176842b09521bec2184e0d85de30fc119895b0aaa26a4305883d1c1a129272ace310f6a09ec6fd8be7105632b41b58c271bd62042729cd8f13a139463e9893911b6030c11c8c77057a39145af8e4f0f6a266402685fd10561b8c1778c270afa30a46158c2d185e30fc08285d702fe2f9c3518a0b08a6265411989bd014e0a44319836b0aaa01cc3988189107a))) (q (q (ReplayFast.packedGroup 6 0x2f9c1b58deb1c7d369e60182ee9ce32d0462c814b18222bdc5798b3f14ee0b5c245870116ce2da434a82a30b6219fc5c48b8d15e2205452187b11106359c5948af505d6209c03e8d851ae2082c1db8593116e12e418e83bf13de2c3c67585091ce2363c47e8cf3133e35cc04b8557117e299425484c300260e2c72d899518922fc467587d914961a1444682510ab628a409183970cd21b6c54184511b62310a738cb4118b2052c5798b3f14ee082c1db8593058a1be42848979070230446c98af705ae122c3808b670d2a0a8c2d8867f17122e34578881514861ec44418d6716522bd4175882700fa361452384b9063a2b4c4f78b5f161a2c3c5858ceb1ce231646088d931ae6134404b8cff032e155c5b6834914ca17dc12284c308e2016c72d812315b2063c2318995072e114c44d86a30cd212bc36d82c71506165c22880210b66045c0f386b506ba0a1c03987210cb6057442b87fb158e308c1eb4e7190ce366421382450692065c610809698a7314c63b82bd1c8a3a0417785fd17ce0dac72f84df12b632ec18d8c7318c6123a629caf715e62cfc53b82d709161c045b38b690d2a0a8c2d88b89171a2fc40f08e610f6a35c440a8a43116e12e418e86b3077e2d045878ceb18a6363c62488fd1c5e08cc6798cfb10da267c6b985e11ce21ed402686e30afa175c59f8c29185e256c63b832d0cfa182c663859b1b4e2a943e982911272062446d8e6d0186103c11c83491332065c107882b07de303404b4e7185de17f406188db12721f4c5528c770cfa2f9c71c836b19923922629ce610f6a2d0463b82bd1c8a314c1968b41187e39c4737895b10da2a94717811512b236645f3836b14da166c663860b094a102c18d8c7518e602fc2478d571aaa31744a881410a020d24532856f0b4e1f644fd4c5385de17f45f3836b1c5a137c32385550466314c4ad8cbb0c160c6c63a867d18e621b42478e2f022a355462e89591b3202fc6ab89fb1cfe2542706ca8d0a2a204271ecb6118ee0af47228c8d170e39843da8e3310da38f470684149d0f31dc5b08e610f6a0134371857d0bae029c3988c3b187e10541198e8716c230ec20a8c2f18522e1c73087b5009a1b8c2be85d71c1a2a9414881891d0a39b2743c86d0cfa38e44d4811b13e20d4c5f3836a9d0b08b4532817f1d070d3c12a4e81977230fc6ee8be714e208cc140836b0aaa2a3426f8e5f047218d464c85151022336c5528a6d0ee622240244c9989920f0c40988a1088606ac51c8ac5193139fe2d38e7d90c61402716c0c311b624e43e98aa514da0eec3b984b3009210dc4c3806311220d3c1a48a6501fa08b472d8e4f8186236c72789389c6b363c3354e778dfe23dc73b4e7b95ee2fc40f08e610f6a31dc15e8e45065a30440268af51cf6313c4ad82330aaa137c71a8bb91bba2f9c538828106d62a3472f82390c6a13241e188131142110c0d58a39158a38b45368aa519b6204464c85149c6b0bbc2fe8e5f17ce0daa73dcc1116d22fc40f08e610f6a2bdc73d8c591b2630a40bf8d3d0f2939ee17785fd1cf631646088d931c6a0d24122817f00b539ee1b58e5f09be256c65d831b18e6318c2474e798ca605442738e5d8ea61fb264cc49d0cea00dc64c4e2d9a5231646c9859b0ee6331c024860b11461294205831b18e6123c6aa89ab06ee181c4b48a65095214045778e2c9bcb008c0244e5f8186236c49c87d3154a29b41dd8773096639de0248437136e10ac0c44e3b8ca6139a69ec05b1ceb386437d4d3191b6166c49c86ff0fa610dc55289b7112a062447b842b009131ae6198ca300da3324602c8f70091300e73087b50bfa030c46d89390fa62a945f88c7718860af45718e450692155444884df17ce0dac53687730092228c0314e4d881631d405f4e3f94da1dcc0244e6f985e30a402686e30afa39bc2eb4deb98b2364c4518377048a057c1a482c3039a1884696c06d0aca2fb40664e5193d221f2727c9b703120bb47364db1985230b435184531a5203d42d985a10b6e079c322835d0e4201cc0ae865b0ff60c5c4724e3595c6222c5f88be117ca348c55a8c429c5b254469c82d89cb30d0449d867f10ca27bc5798b3f14ee205452187610d2a0a8c2d88af11ac62ca446e84951ace1ec44418af5104e0bac03e8d851afa0b5c24587010d2e02ec25c831d077e0dec4018a5f1b122d045af85d90dda2c345878ceb15ee39641a0893b0cfe21944f78af3167e29dc40a8a4314761a5415185b115e2358c59488dd092a359c3d8888315ea209c7168d8505d6082c1db8593058a1be43098d7d09720c74359874f15a6200c52f8d8916822d7c2ec86ed161a33ac57b8d8b141e2964455827117122d845bd8b8118ee33fc6808d051a12394c7178e3517e207846d88bf103c22d8463b82bd1c8a32345c08b41161e33ac57b8c1118b2003c0a584a1153e1f3c42280290382393c71e84151c1a2a9472884f711ca0e9c3fd83d702ba34b439086450b41393e3da8e55154a393a6d8c86d0cfa38cc71c8aa50fa6393c49c87b511b6013406186e30bfa15f417785d7187630fc0538be7082a08cc398836b1352395c1a94e3591fe3344549815d15e62cfc53b8695054616c433f8b8915e2205452187b11ace2ca457a82eb161a2e046758b5f09720c745698b7b19fe34246828d01104e361410583b70b26) (ReplayFast.packedGroup 6 0x24b411985551352137c1dd87730966012421b89871d122bdc17786ed17e2078473087b50bfa030c46d89390fa62a946c98e3d16ce2da42ea8e929d133a544368e3f12b6182c25287671c1e13ea629ce4d10ca2c3410e8b0b16be2bcc59f8a7709720c7430a825313de200c33f8e0118a639145f881e11cc21ed457b82ef0bfa030c46d89390fa62a94586821d16162d7c5798b3f10ca29dc25c831d0c2a094c6c486ed1d122d8464683bb17ce0dac53684b30b361dcc21b8049136e06244c382ed04aa22441a7834914ca222c11687b31c9e2f5474682330aaa20f420a8d2b18b635847474e8998ee2fc40f08e610f6a2bdc17785fd0186236c49c87d3154a2bc46b18b2915e6219459f8a77102a290c46e84951afa2c3410e8b0b16be12e418e861504a6362434a82a30b620b5c24587010d2e1e3c05d8761149a22dc22386b3077e0dec5698b411276176444186ed15ea33745c48b6717ce0dac536859b1d1231dc73087b50bfa030c46d89390fa62a941b58a6d0b36358c6c880651b9e3a12744ce8917e2078457b82ef17ce0dac73087b50bfa35f45788e391746278411a8d851a5a39146c983bb1cfe137c6278cb89a5b12cc21b8e869c732fc40f08af705de2da45f3836b1cc235b46be8b5f161a2c3c6758af515e238e46358e4518b230446c982cb04b61ed42fe8d7d15ee2bc46b88d2d190a27846b98b9f0bc208d46c2813f0f96365c68c8d091566363c71684df0aaa08cc258895b012e399465d819702a20c6c1a4899918e60914415848f0336109a71cce391c8a364c73087b50bfa030c46d89390fa62a945f3836b14da2fc46c58dcf189e08cc2aa84df0ee601244518c031886024c2dc8de700d938e64f082351b0a04fc3e58d1911fa06bc67f8cef0e4d3a267448b99174604544f0886d046a19f46c28e391ce231246644e8998ee030c46d89390fa62a94536859b16d235f45a08b0f19d62bdc5788e8913c208d46c28e71027e363c70987ca9c7f35f40328e3f02293a5663b867d1c713a4e06188db127226dc0c482ed154222441a48ae3188539f64d5806d12a239f43d14e9187ea0c0a747c02d01013a365f88ab517c6348a745c98704a93a2663b8b9d022a3a12743c0c311b624e470689b717aa07cc0c480fd069222440bf8e869d0b21b433e8e39138633226e7c36b0f6a17f473f84b3086e373a73fcda71c8a316460883bb0046137c0248555114608cc624805b048a0d240cb8c21012d373e60880c311b624e44db818902fe0bb412a88910692065c6108096990b35c46424e4d95e6219459f8a77161a08745858b5f09720c7430a8253100619fc6c48e010dda39144ad8bf103c239843da804d190e331c30584a5187e30ec1198555107a10545b0832d08160c6c6398c63091d38fe5ce89e09cdf29b45524d2d97462e9c6424c87985e30ac61486e30afa175c05387310b362f9c1b5835314da23dc552804905220624736822d14ca261c7414c058b361bfc21b8c2f185630a40618e4f11b608b449c8a650fa60d3c5528255112a261c6024c8588ba1ef46428167190d36c66c2822a98a735b45788d6316522bcc4328b3f14ee205452188dd092a35f4586821d16162d7c25c831d0c2a094c3d8893b0bb2220c57a8d67104e3964197898f06c21bac6294c6b95b6369e17e8e35832a39167228c77057939ee682861e9ce32d0471684df0c8e256c65d860b063631d433e8c7310da123c71781151aaa31744ac8d99017e355c4a8850114ca169c6a880f29c1b030c72788db045a24e4532817f136e0d3c0c48e8785da0952729c64709be31646088d93081e091472784370dfe166c3b98cc9009212c4451805a98a72bc45798b3f14ee205452187b11106359c5948af505d612e418e86b30e9e2b4c4018a5f0cfe36245a08b5f06821bb45868ceb15ee2fc40f08e610f6a01346298b6116f62e0467f8d091ca638bc71e8aa50fa624e446d80c3047217f431a82ef19322ee46ee8e8714e20a0466d8e0c98a72fc40f08e610f6a01345788af3167e29dc40a8a430f62220c6b38b2915ea0bac413807d1b0a0b5c24587011006297c33f8d890dda2bdc5b38c5315ee2bcc59f8a7705ae122c3808b6716d22bc440a8a430f62220c6b38b2915ea0bac25c831d0e9e0efc4018a5f0cfe36245a083410dda2c3c6758d931822003c738834111061bb42ea8e7a9ce339c467d8d091c6a23f2738cb4118b2052c57b8af3167e29dc16b848b0e022d9c5b48695054616c433f8b89171a2fc40f08e610f6a2bc440a8a430f62220c6b38b2915ea0bac413807d1b0a35c452388b709720c741df8ad313de082c4018a5f1b122c3c67588b11ce2313c1198da71b1e024c23388fd0c6633cc4cf8b9f05521dbc0ec880b111a1e4c1c0809f09ca1d2c4e780bd18d630bc4ca841304ea36c2635c2ef0bfa030c46d89390fa62a9444a8c77065a310c15e8ae3002639141a48a650aaa11042c284df18d60dac53687731a5a01226d3c23312b630445b48bf103c239843da86ed15ee369c5c68b5f0dda2c346758af718ee0cb415e8e450aaa137c7378aa5112a27c410882890f12296c5658e3f09a233fc68c8e4d18b2364c6198c611946123c6638c7311ee1b5402480bf1146230c1bb8dcf00d939361b58a6d0b361dcc66380490c1637ac25288c31c9938fe5c688671b32)) (q (ReplayFast.packedGroup 6 0x200c33f8e0111060d046b18af705de38f406188db12721f4c55288951cb22d845c38c8d1cbe0dac6308c65091e1f9c4ad8d9d0cc613ec3b384a50c16325c2cd8e769cb3358c1a08883043a2cfc4328af314ee12e418e8e4d161a2c2c5af861504a6200c33f8e0105ae122c3808af716ce0bbc71e8e5919460dac72f84df12b632ec18d8c7318c6123a72cc64709be397c5f3836a9d1304544364cd386261d7271ec5fd1c7a1ed45f88e6103c1328e651832c9c9b39144328b0d043a2c2c5af8af3167e29dc25c831d0c2a094c401867f1b1238043768e4d175e2eec61d8c3f03c237fc3da804d190e334c4ad8bbb03c22ebc6ff87b5009a321c663860b094a0cb4205831b18e6318c2474e4d9c9a2bcc59f886514ee082c1db8593058a1be43098af11ac62ca440a8a4311ba1254586821d16162d7c25c831d0c2a094c4f788030cfe36247008695054616c416b848b0e021a5c3c780bb0ec222dc51d86b3077e0dec0bb8ad3168224ec2ec888306821bb46b28ceb15ee0bbc7448d771cb238f406188db12721f4c5528c0316c22dec5c08b8719fe340471c836b14da166c64b8b8712b6182c25287671c1e13ea601c34111062bdc1778e3d1aee1bb46b28af515e233745c48c0302622d9c0cc88b11aee030c46d89390fa62a945f3836b14da166c6f380c311b624e43e98aa506d629b42cd88ff1aee35f45af8b0d161e2c2c6758af51b26304462c817f001e052c3198e85153e137c3e783bb0ee621142598049005210dc3cd81c1136e150c3f18189046215040808aeb10d6141c1768cc90d4612fc1348ba11822003c62c88ff16be2c345858ceb15ea362c5d18ba7173a32147498bef17ea168439383d712b60cb4720860b01ca12946a08d3b08160c6c6398e7d091d2e864f08d91174a2e845cd846d190a065c749834917de2fd4114840f088209142d0872707ae393c54a8e410fc22a5c0728aab1a4a2f6c01e4de79c7e21b474a86471992137c1dd84b31bcd3a267228af705de39345798b3f10ca29dc5788d631652205452188dd092a35f4586821d16162d7c25c831d0c2a094c4f788030cfe362470082d709161c04359874f077e2d0449d85d911060d043768e7f1d12030c64e88db16c22e1c49c8c8d0fa60eec5528e3310da39941b58dcf096629b4448834f086e1dcc1a48a65136e01244f68a5503120bb44c38c6f17fe300443c8bcd101932765798b3f10ca29dc16b848b0e022d0425c831d1616087430a8e011ac62c345af82531b1219fc4018e4d0dda0d0444183bf1cfe2f9c605836b15e62cfc4328a770d2a0a8c2d88b0d043a2c2c5af84b9063a1854129867f171239344018af11ac62ca440a8a4311ba125470086ed193a3644032846d10da065c74a83490c8e224426f8dce993b31dc1b58af715e62cfc4328a7705ae122c3808b670d2a0a8c2d88b0d043a2c2c5af84b9063a1854129867f17122bd4401869719ba27bc6c48af11ac62ca440a8a4311ba12547008761149a1acc5a0893b0bb21bb464e83491122373c26f86471d2a21b471f8e2f046a363c7384c9d967e21947268d63032e30841454e8998163a22735cd2b1ac2236470f4e398186236c49c87d3154a22544f88bdd17c22f946198c3518c2319424787e712b6367433184fb0ece12943058c970b3623dc37f8049086e26dc7278189081e08b41a48a65111606942f4834f0f46261c176806d15562a84204803d188e349411980a513522f1408d8d23187a105271ec5fd18161ed464a8af51c7a38e2749caf705de194c27387530fda05446088b6916be2c3c67581e11d2637fc6c7899911fa33ec4c18e6b193a309c6108a970516390c2cf4de78f36141c2a14c039afa3614507822b17422782729cc110962311c2368e671ca538f63da8e3d1bda31166fd8cad191e2042747c2c314d131be0cb846d051636446378e8f1c5e0454622839b13a1399661a8c6118ca32e424787e712b6325c627cd9d0c16198c25284fb0ecd39c66c28e709b9f030c46d89390fa62a9453683bb0ee612cc0248437136e373c0c44cb98186236c49c87d3154a22542cd88f70dfe012421b89b71c9e06241168a65069e373e1768e8a9c1b24b4629c7890f8d39fe7228af705de30447448e7f16c22e1c6468c53186a31846328e0d091e1f9c4ad84371b3a1bfc331859b09f6325c3b38d2c98a7314c1b54e7f95ee2d9c5878ceb1cfe2da46088c3518c23834247832d12b610dc6398ca30dfe166c4968cc90f8e12c43c4846d14b6065c56583490daa373c7294e7f86d605fc74284df18a534b6252860a9d132bd42fe87b5192a3a2471cc1e1175a2ecc5db8cb514e238f41408349151a0f2428a8c8f10213a167228b6918b230446c98555046612c44ad846d1976065c63a8349048a373c02d4c53877612cc21b8c529b9f363c24888fd1a3202fa744cc0b1d113a3e0cb820f07de11b271ec19718420a2a744cdfb195a204474483490792323a744c19718420a2a647cd29191d314e60880c311b624e40bf89b703120bb412a88910692065c610828a9c9b39145788d6316522bcc4328b3f14ee205452188dd092a2c3410e8b0b16be12e418e861504a627bc401867f1c020b5c24587010ec21acc5a0893b0bb22bdc5f881e11cc21ed472682ef0bfa030c46d89390fa62a946298d7718aa2f9c1b58a6d0b36) (ReplayFast.packedGroup 6 0x176410e8e5917ee2d7c6378e851c5318a429b8e2898df33ac5858b0d1c720c7444c8d8716be2c3c57b8e6519d62c2c5868e39063a22645af8af718de2c2c57b862f0a6e0a8c2b8852b0542380418d8b6717ce0dac72f84df1976256a637cb4b16ee2d9a732cd831006094c0b6848b05be2bb46908b66993b1f9c5cdc8cd0fb934ee6758b0b161a176410e8e5916be2c3c69d8d831006094c30a816d0a560c7424582a311320b7c3178b4b16ee2e6c57b8b6697372dec5bf80049cfb0374716c179079d34ee72c821d0bb2220c1a086ed1ac634ec7168b6119d62c2c5868b5f15ee08fc32b84cf1cfa08fc32b84cf16be2c345858af70c5e14dc1518bfb0a56094c7008d891736309471e4b9b85de2ebc5dd81e11bfe321c02687b49cfb2d2c50e82530c5231ec27d8767094a39f46128e3c9cfb0bbc5d78bbb187630fc0f084150466256c6ff8be70c161ed41b589a91c7e0132716ce2d16ee33ac5858b0d0bb2087472c8af71c720c7444c8b669c7f046c37189f10afa39fe1a985d70e62029a746cdcb11213a0e371857d0bae029c39883530b3623dc5368049154a1f4c1488127031209dc7418e6c9b9f307c6128c089ca734946b080a506c6379e5438c059b02396a716cb0d043a2c2c5af8ceb0bb239645a5862f054614ac1298d891c0214dc2b88d3b11060d043768d6315ee38b44378c0505de2ebc5dd81e1065a37fc6d187b5198e321c0264e2d961633ac5af85d91cb22d2c226831d0afe2ca46b18af315e212545c0c4cf0cae08fa602cc251c7934ee6758b0b161a176410e8e5917ee2d7c06188db12721f4c5528d3b1d0a18a429b8253143a2d2a69dcceb16162c342ec821d1cb22fdc69d832d180a256c06188db12721f4c552889513e230ec5bb841502361f1c3c48a5b159613ec61f8b5f143a094c31485710cc62e042478c6106d532e61e386fa989f2e1c6308c65091e1f9c627895a9d0b22544f88b6119162e1c5fd859b14da0dac6308c65091e1f9c4ad8c03919a1e24726c7dd14b625244744c8b84221f1c144811b19152fee63d84fb0ece12945b08c9717f3182c4ad4c7b8ae2122433188cd18f53a0e1168a6515623a0a602cb0d043a2c2c5af8ceb0bb22d2c31782a30a56094c6c48e010a6e15c43768da3198e30125fbcb5f16f219fc5e5cb4b04a618bc3e1852a9a7739645af821d0bb22c2c6758af71a76380430a852b063a0a8c44c862f16962ddc5b34d3b9a76133c32b823e9a7739645af8b29043a24ec2ec888306821bb46b18b0d161633ac57b8af515e62bc44198c831c56290c46e87611432125471c831d103222640048cdd171234ec5e58bf717f22fec4ad8e4d1b0a283c60180c311b624e43e98aa516be362450e89ef169614dc2b88e850186236c49c87d3154a22544f88211012a01746be8c3518c2123c196866309f62b2c52d80d30f121f1c144892d0b3632e447b86ff1aee012421b89e11c9e3644032822d10da08cc53288a3188e181c7014e8586d629b42cd892d0f8e1e247428a5b0186236c49c87d3154a29b42cd892d05420c6c32389a909be0eec3b984b3009210dc119832d081638b2601c2530a560a8c3178b4b16ee2d9a726cceb16162c3471c831d11322d7c57b8e4d16be362450e89ef169614dc2b88c0306d63a146f34e4d84a614ac151862f16962ddc5b34d3b99d62c2c5868b5f15ee34ec6758b0b161a20cc6418e2b148628643b08a4d16be2bdc57a8d89143a27bc5a5844d04e614dc18e848b0ae2206444c8adf19ba39346c28a0f1d0e0a8418d80c311b624e43e98aa50c8e137c1dd8e5306d629b4259859b0ee610dc49680490f8e26a4119895b065a1e242058e2d14b53936150831b1c9a0dac73b80c311b624e43e98aa514da166c49687c715ee2bc432384df077612cc21b879b0a8626a4119850712b60cb46e782350f12102c448834f10020d24532888b045a393c5ea8e8d1cfe38fc4364d3b84a61854295831d054622643178b4b16ee2d9a63cc4890cc6233463c4e418f4a3044196840b063631cc2478d551bc626ac6ae8e9382be254416186d69c3f34ac70f4c859af61e62735ca091cd52e8e7308c44974331ac6d38e350596096c06188db1092194c21b84b30776008c35d8049082a030c46d88490ac206245048a791cd53a166d1832c9bcf030c46d89390fa62a94536859b125a35f432389a909be0eec3b984b3009210dc3cd89b70a86062417689870466141c6e78891069e0d2453289ed14aa203443c4e3996be18542268e28970339dc06188db12721f4c5528a6d1992166a601cc311c993a1e6d1832c9c5b200456584fb0cc6123c7168b8d1afa35dc62389e100ca21b460889ab1bd538b67168e871b1e21b40328e2e9ca735f406188db12721f4c552889513e2084404a8c3518c2123c196895b0cc6017427d8acb14b6034c3c487c7051224b465c8d7713c20194436823318aa394a73bcda306593a06400886c9c9b030c46d89390fa62a9444a89f117c22f9461a8c61091e0cb44ad866309f62b2c52d87890f8e333c496859b19721bfc21b879b1c9e150c2078349111621ac6914e599c8a39645dd81e1161a08745858b5f15e62cfc4328a7709720c7430a825310062ebc6ff87b5009a39344418af51c023a0272cce451c9a2c3410e8b0b16be2bcc59f886514ee12e418e861504a6)))) (q (q (q (ReplayFast.packedGroup 6 0x137c1dd88490ca610dc2598be706d53b8e0708c6b07760dac26f8ca30c8d3b866ca87d89dbf030c46d88490ca610dc25989871b4e012276ec653109209da624cc7518920cb276dcd2d12b53b6654b89e50ac937a66f4868a9a7b16646088d3c9d1b02fc2478c730da93a9e7538c7318c6123a5fcc767094a2fe2763ce611bfe05240318d2918163b1a753c31b1c25398e2478c730635387e6c985d500b535666ac87511c3d38861b580c311b638840bf856904ee2124329843709660eec26f86471d2a21b45b78e449c43030c46d89390fa62a941b58a6d0b3624b43e38ce3163e2d7c31482531b122d3c7108b6f1cc6212413b8ea718221a1c69e82331d82137c1dd84b3086e3a2425489690baa016a753c86d065a256c3c4880108160c6c6398c63091d388606188db12720dac7108c6b04b621243298561086e062425983bb1c6a3a9a710c2771c423a3418d8c7318c6123a746c32d08161294305895a9c8731cc721848e9daf1ee46a14d3d92ae1fa469e80629cc731ac12d86530ac210dc0c484b305da0eec26f86471d823a54119886d09621fa4608805b1cea2a82744c0c311b624e44db818905da1bec41185f104aa393c2fa8c049dab034465c82549c431f4c5528a6d0b3624b44d48ec89d27187c4154de39aaa30444d58e931bc53a5e6e586e89bdb37b42414ba18652018a724cccb0b352dee44a89f1199e15c47428b7b1d0e0dac6658e48972b361c6c483b103123634326860f0a8602fc08589cd157d3b166c48ec517062e1406b82bf17262e5476784a50ae20a8418d8ceb1742030c46d89390fa62a9444a89f1042202546198c35186e31943f3832d12b6233402e848909f62b2c52d80d30f121f1c496859b11ee1bfc02484370ca6393c424840f04ee0d244638e97090638825d0c36b174209dc76a8b6911fa363c744860b12b53a2606188db12721f4c5528a6d0b3624b43e386471992137c2cc83bb0ee6256c25980490f1210dc4638801136e3a240c48d931822316402d8e6312d13b5657b8b669d8b15c406188db12721f4c5528e850186236c6c489390fa62a947628ed50186236c76584370ca6212413b856912721f4c552889513e208446758c33186e2dec1448ed716d2348411988fd0b32255c6c783151d1a018a76bcaf716cd3b561b58a6d0b3624b43e3895b065a1e2452d8acb09f6198c631848e9d8b3a1c32384df0776030c46d89390fa62a94762836b14da12cc2cd8437125a194c4d488491d9209da769cc651da31f9c196895b119a37963c484891bc93b3e2b882a10636102c1964ecd89be384c3234ba18186236c4248653086e12cc1dd84df0c8e3a547448c59174232ec4ad4ecb9d0e191c26f83bb0dfe12cc2cd836b125a2dec3e34ec98ad234a4605823312ae070c4e180631d8f39f40f44ea785da105462d8d611d4d3b1606188db127230d461b8b7b0f8e24b42cd86ff086e194c4db8e4f109206242f882770952034417685691d87145c603815a991b22240244da79b4e008a63bcc770cf939167228c8c98d731ac1654e359c6a1aea760ce450aa93afe1bb8ebd9be20b6275dce4516c232345f3836b1c623ae422a881118022a945368e851d7618a47004ebb8ee622240244eb9847218d464c8af715ea32b428a8dfb0f6a17f41778bb91bfa37726d5cc3d188236aa63cc57118f13ade305895a993b32744a44dad96c236b2650ce4516c2328271fcb61187a310474d8415046611544d48e3f197d3ad652d8acb06593ace61d841512b60cb408d8eb195961f1c52d87889d5f38a45504ead8c8e137a755c2ef1d5317f43da4ea7805a387a752cd5518ba357c4a88df3063e3a8e1e385f09d43353c4f28c130d8a242474fc8c51d3b146c0014e9b97662eb465a8281176e07fc4fb80eb17b6188c6618aaf0fae04ba65fcaf7197d3a666c68757173a0882642c82b037e10fa585cb5f161a2c3c5858af715e62de433f8c8504a536fe4ab80629d2f030c46d8939136e062417688c710da3a5c7178d811b1e36fc7274e978186236c49c89b703120bb4463886d1c5e04546c78d99154222441a786fb0692299425480fd045a0994727806d083e396a709c32d1893256c2058d2c9c7b2c3c5858af715e6380452f8c858c2a14ac18e82a312fa016464285529ccb10cc08a4e29895a388c4fe4b7b98c238e6247832d12b6198c3c48de589f62fde5658a5a9cf310dc73c4e59952e387269dc78912b531be6378d3b1b0e33ac5858b0d0bb2087472c8bf716be220c1a08d63161e08fc32b84cf1bca078471884551c722dec7148e85154a30046c1880317fd38e66758b0b161a38e418e88991b0e2d7c5878af71cca33ac5858b0d1c720c7444c8af71c7a2ddc5b34e3d99d62c2c11f8657099e37940f08be706d638c422a8c01154a29b42cd8b5f15ee2d2c29b85711b460bbc6128e3c9abb0cb4205831b18e6123c6aa8c431aba25446cc8e4383363872738ce6f18012ffe576825305be189c0b64e2996be38a26d1ccc71b460cb2600c2390c6a326457b8af5180217f420c87b519b62ffa600c2ef175e2ee46ee8dff14e20a043da8a8d009a145466d881097ff37ec65688109bcb2bdc5dd8bf31c7a0bba720cc6b1b4e0b2c12d81a709ce1b1c3298277086e39046f284b29a6334c40614c6f8186236c49c87d3154a34ec6758b0b161a) (ReplayFast.packedGroup 6 0x2dec5c685711d0e36245f3836b04722bdc5788e311d7211544088cbf1a52302c6a786e30afa175c053873106a632346c98e2f022a363c6cc8b9d0aea234c16c83c915de0f3c1a484a913d220d424181cd0a162b7413280dd1e2e191c26f859b0ee6331c02482ef0bfa09ec4158c2713ca1a2a78bca6d154a1f4c09382770ad23c5c4448ec70aca266478a4f17809223dc6638cc905de16644ab89c3029a17f44a1806306461ed43f98f171bfd2dee0f08bad17662edc5dd8bef17e23a6c5bd8cb514e20bbc4ad832d08aa2a9414085fd197e1f4c54687b50dc632542be85150bae049c40880a704ee353c3988c0b12120d4c3c189f114ca333c280878914b6200456584fb0daa198c2478d5518ba3c646c981151b32199c6e84ea197ce0dac5af8af715ea2eb45d98bb717762fbc5f88e9b199632d453882ef08aa166c14085fd197e29b454687b504f61b8c5528c951c3a15f428a85d71022029c1488cdb0e6206241a98d2511ee3a840244f3197ce0dac57b8af5175a2ecc5db8bbb1d36332c65a8a7105de256c22a859b050217f465f8a6d151a1ed43718aa5192a15f43e985150bae049c40880a704ee353c398835313e23c6466788010f113cbe31482529e5b07843da8b8716c22f9c1b58c211a5a1f4c5528a6d0b36325c5fc8e0f09f534b66058ba307920d240cb8dff1cc238c422a8cbf0dc634b42be4f2b970e2f9c1b58e3f12b6182c25287671c1e13ea6aec1e118162e8c1e48349032e37fc7308e871c62115465f86e30afa2f9c1b58c21192e166c5368aa50fa634b60938f1304ed3af67188455197e1b8c2be81271e4209da78dc8d310553c467098c969e272ebc6058c250c9216647894e439e522f9c74d8455197e1b8c196895b06d615f42eb80a70e620d4c4f88b6f1e4e102c252860b1b553c9e18d8c731e4d3ca65a78be706d62bdc57a8f29169e3ae44088d291816353c7218f191e2216640e189c305b20f241a481971e353c465f3836b1c62115465f86e30afa175c053873106a627c41088f11163e338c5af862904a636247904f119d9e200478882890465390e7188455197e1b8c2be8be706d609dc09387d3154a29b42cd892d0f8e390c5f3836b1c62115465f86e30afa049c3e98aa514da166c6a78c0b1a522d3c0bf85d505b20f243c18aef079e0d2453284a913d22b8c280896901ba016c258895b1e3a3af458f8ce316be2bdc3148a7d04a636246648d2d1c622d7c17785fd0f6a09ec6ff8bad1ab9390e436832d12b61e24400840b063631cc78f4f2983c22eb45d98bb717763a6c65a8a7105de256c1968455050217f465f8a8d0f6a09ec3718c950afa14542eb8811014e353c398835313e2333c3c48f2918162fc45f7890915de12a44b486e30afa0cb44ad8b5f024e3af43e98a7d154a29b42cd8ccb1d2a182c43684a502fe17541bb8e4308153ca613b8f191002102c18d8c731e4f318c2474f259aaa38746428d991ba13c8e6ba860911f53c8675c88111a9e18046418c0b1a5220cc2b48f13185230ac6168ec30dd229541a48a6509061e0c27a892f12113c4e57b8c0b05de17f43da8dff17462eb41e483cf069227a457180dd188600b47894f1f98c6123a78ecc2918561e5278dcc21184a1922721cd991c860c6a78ccf0d10d93c5e2a384d49e2b27944154f138ad238dc35081490f2932365f3836b1c62115465f86e30afa175c053873106a627c4108809515ee3ae44088571191a256c02e8c5910da034c1968acb18ba3682646c6e30afa175c053873106a627c41088d4f1d9e3af413b8f0d10da200477e8aa5052215a478887c7051224b411988f7187e38a40e182ef05da17f40c487b5068a32347634f118f12256a75ec6e30afa302c69485711d0e049c3e98aa514da3bf42cd886d199205fc2ea84b11d793c3e62c886c9e1b01c47754ebd9d7a380a785cecf094a182c4ad4d598d423562784cb610186236c49c87d3154a325c2cd8a6d17ce0daa783cccb0b3629b45f3836a9e0b310426f8ec104653c0e6c18aec9e0330445af8e5900920d147774eff90da15a446d89390fa62a9469e8be706d629b4664859a9dfb15c4767889513e2084404a88011dfa3184247832d12b6198c02e84fb1df13bf61b58a6d0b363bee4968d3b0f8d3be656580d29def2d9c5c487010c4e07d277ac59103ed3bce3298437096639141dd4e978ea61fb40a882ef185230ac6168ec31d2e13d2778c6c710921d4c32987ed086e054466a82ee9ddf06244ba8811195a37ec4cc8e931dd53bb61a48a6513da29547618bcd1af6203272ccb5f111220446568dfb133234a474985d505b22bbc25489691cb20dda714cd2912ae270c0e18e290f293bae6058d290d0e175475e805a9dcf3b9c4364b6b998e166a774c64709be2d3c06188db12721f4c5528b5f17ce0dac5368e5f1b3e166c3b98049111220446568dfb13323a4c7748c0b1a521a1c2ea8ebd1c3d3ba67748b5f1d26302c6948527125a26a43e38d87192e34845b582330b32255c4e181c3065a256c4fe878907922bbc40083490952102c241850b15ba0c6c63a8943029a0a8463980bf025a13c44b18d951b3a123c1c387e71aaa343c3458c849dd321b45b78c969d2734046a58e929cf339e41774e599b323962773cc3718663044343813309060d2437482451d8626c402d4ee58c8e)) (q (ReplayFast.packedGroup 6 0x30c46d8ee50ad209da774c0c311b624e457b8ee919460dac6248ee316de391464f895a9c8b1f4c5528a6d1b0e2bdc72283bb0ee612cc21b879b136e3bdc6c98b5f15ee22242938811017e32b46fd89991a52302c7498b670e02122c0fa8b890cce32147038c271aea363c16c8c2115de12a456e859f035223ea77bc049068a0624326860f0a8602fc49a8abf02163bda771c8db19460dac74a8d891dc6096c0d38b4f15ee21b46088e5912b6182c2528ef104ee1a1c74b84e70ca6158421b84b30776137c7608e35068a06240c3823312ae1fa43ca8e751c0538d62738653086e12cc1dd84df1c6a369c4368b4f1c82012420a8cbb063631cc2478de31a723baa72cce9510da304446d89390fa62a94651836b14da3b8c12d8b4f16be396466a8eef09be39144ad8cbb063631cc631848e9ddf0eec3b984b3009210dc1a289b71ddd3356608836b1b122d7c13b88490ca6158421b84b319aa369c02483450312061c4ba8811195a37ec4cc8d291d26175416c83c91dda1e0a774c0c311b624e43e98aa516be191c26f83bb1dca09dc774834517ce0dac53684b31b3e166c21b89b70312061c4ba8811195a37ec4cc8e931c523322710cbe706d6338c58f8b5f0c52094c71083451d963b7c2b482769d97338c58f8b5f0c52094c71083450186236c49c87d3154a0dac5368d89169e3b2c5b78e1f1d4e166c49687c71992256c19687891a7a21b4400840b063631cc631848e9c3f0dac06188db04ee2124329843709660eec6d384df0092191c7608e95046621b425887e91822256c1968e1f197638144b4815f063612a41618c730df6188424780631356141c0368d8b1bd53b2e1b580c311b624e43e98aa514da3b2c4ad860b094a0cb4205831b18e6318c2474ecb992e166a77fc5711d0e3bf477f8ecb16de2f9c1b58a6d192e166a765cd870186236c76584370ca6212413b85691d0e2c7c6718b5f15ee337446d8ecb086e194c424827710da1a1c2738569127226dc743864709be1f4c3cd82a1169e2a946c48ee71d2e0dac536859b0ee624b43e38f0102ee14cc382831d1486271c0048acf0d962e244ad832d0f12296c56584fb0daa198c5ca848f068a01246f18d391dd53376129861512f60c7452180090a6613ac3d38b891d323ba277fc0c311b624e43e98aa51dfa15c476584370ca6212413b8e87169e3bfc5b780c30ae23a1c46d89390fa62a945f3836b14da325c2cd4f0783c2030c46d89390fa62a94196895b1e0e182c252840b063631cc631848e9d8b2c7c6758b5f0bb231bc3008c83106621945a585370ae20a8418d8ce3043a18bc151852b04a609cc2458adf0f5e290c50c844d063a22642b9886f1276358c1a086ed161e3b1466e8b83170a035c15f8d31125a1f1c769836b1d9a397a66ecb0f0dda0d046b185d9127608746378601190620cc4378573163e33ac5af8865169614dc226831d11321ebc5218a1904e6122c56f8ce30c5e0a8c29582531d8a15c415080090186236c49c87d3154a3a147438b891d963b3c32384370f36137c32989b7109209dc2b48be706d629b42cd8773125a1f1c4d48cdd068a01242938d29181637945b48d2111fa08cc6c7859912ae270c4ad832d03d21e241e48aef14b620041a484a91596120c4b486d5128602fc0968cb29bcb113418e889915ee2d9a66ec6ed1b0e338c10e8b1f16be18bc151852b04a636241f187af148613ac226831d148a206436f8c6f0c02320c419886f12762bdc57a8af1076233740c48d8d0c9a150c0858abf173221846bb85f896f72f9c1b58b7b17062e146f28b85163e338c5af8af716ea2e5c1298615063a22645b34de596961ebc317853714860a8c78585330a56094c6c480d7057e2e4c75081e11c623ae422a8811197e302c6a786e30afa175c053873106a637942fe82ef185230ac6178cc71d06166c7384de59c622d7c3da827b174638745778c271aea12a456e8c2111f627944ad804918ce23dc3f3832d125a23346f287c696f72f9c1b58b1f19c62d7c57b8b7b1e523cac0f08e3108aa32fc371857d0bae029c398835313e23cb42fe82ef187e32846d6895b0b36182c53684a5154a1d9c3e984fb1d7a31ec6c48f2e9e532bdc7948b6f1c8607846ae8be706d6390c0f08af71e522dbc58f8ce316be18a41298d891e4e17f41778c3b187e105475e87d3154a29b42cd8c3f107a3b041194f279c8607847188455197e1b8c2be8f2916de2f9c1b58f271e22302c3da8e6117460f241a481971bfe30847894f1184ee049c3e98aa514da3c442cd4d5d8ae235742b88be706d638c422a8cbf0dc615f42eb80a70e620d4c4f88eb91022353c6058d291b262c7c6718b5f185630b461f8eb31b4613ec2cd88f718f2198c536848f154a1f4c0938ebd04ee362412984d312f615a40248a430aea13ac50c8e070062363c6c582d91bda21526aec2ef0bfa1ed46ae4b7b97ce0dac58f8ce316be33ac57b8af1169611343d7862f0a6e0c7452182a30dbe29144598009143214ac1298b7b16fa2dfc5c38e8518f62a9427d87d30ece129475b8e3f03c238c475c8455102232fc60586e30afa175c09380a704ee1cc4033835313e236b417785fd0f6a39846ff8ba302920f242fc8349106a13546b38a870a8636c44a7823d1652362c31c4b7b9b1215c41508be706d62bdc57a8ecf1712) (ReplayFast.packedGroup 6 0x2fc45f7890915de12a44b4826515ba0f241a4820f032e2ab45f98c6f1aca2c7c6718b5f0f5618a429b8a7d1e3e26e41298c21190635fc05a8a3d10662dec6c4895b06d63a6c22a8cbf163e2d7c6758f0f02862d2c5a78e77170e38fc30584a50ece383c27d4e7786d61b8c2be85d7014e1cc41a989f1199e256c3c48a5b181631041968acb09f639dc4448e0f1b222e3409583ef1db220aa73bc04911ee332c73b8e950c16367443684a50592175420587e706ee0c6c0958c731056066c2474f0f98423a6c22a8cbf0dc60dac5af8c63091e3c3c639831b0afa175c053873106a627c4667878914b6302c6a78acb081613ec36a84a51002198c305886d1b3a332c16488f70fce012460f8ec51c3a32146cc80bf043232c2787c32d170e38fc30584a51e561d9a5bdc64917b6159a743c57118f6198c7678e87091e200466588f716f635fc05a8a3d10da012462c85d513560dda5bdcb7b13713cc618e8a43106612e46418a771c553bce74d8455197e1b8c2be85d7014e1cc41a989f1199e1e2452d876715961294196860b1c7d39ee2028e7a96cf21c40fc4f2b9c1e13ea772ce9b08aa32fc371857d17ce0dac6378b1f19c63b944198c830c023cac5b38b0b08f23c7a795cee51066320c5f3836b1d36115465f86e30afa175c053873106a627c4667895b0f12296c1a0888318de2c7c6718f2b065a2b2c27d8ef31e3e2d74798840b063631cc631848e9e63256c252860b17ce0dac74d8455197e1b8c2be85d7014e1cc41a989f1199e1e244008f0f1e613bce2b8866318c6123a78fc6011aca2d7c3d586291e0f26e410682529dcb256c1a088831d36115465f86e30afa2f9c1b58b1f19c62d7c6758b551dca2d9c31485371c42094c0a18b9716953b9677284e116aa2f9c1b58e9b08aa32fc371857d0bae029c398835313e2333c4ad878914b60d0457a8bad15ee2eec17785fd0f6a2edc5388bb3196a0a045468883192a14544088d4f18162fc45f7890915de12a456e827b18de359458f8b5f19d63cac1968f071596050c27d8b7b1372307c6318e0f091e04ac639866310560c6c2b88ec50816384c29b8ccb169623dc5a780490e7e3cc2783cbe706d63a6c22a8cbf0dc615f42eb80a70e620d4c4f88ccf12b61e2452d832d159613ec7838c6f1aca2d5458f8be717662edc5f88af717760bbc2fe87b51d3609ec4418af514e22eb465a8281151a325428a88110682353c6058bef12122bbc2548add06d6115465f86e30afa175c053873106a627c4667895b0f12296c56584fb16f626e477284e116be29f4631848f18e60c6c20584a51002182c66588f7183e383c78d8f3118b221b2783c5710cc6318c2474b678bae029c398835313e2333c4ad878914b62e141968acb09f612245c188cd18ce1f9a710cb85065a2e0c58f8ce316be18a453e825301ae0afc5c98ea10c161294205831b18ce3882795c36b170e38fc30584a50ece383c27d4f1b8e7e3c6a772c95b1d36115465f86e30afa2f9c1b58b1f19c62d7c7728b83170a3cac31482530cfe37046718b1f16be18a41298b970a6e220c1a08ceb16aa3bfc5c2832d17062bd45d68af717760bbc2fe87b5176e29c45d98cb505022a3464a85151022353c6058bf117de242457784a915ba0f241a481971d3609ec5f98b1f19c62d7c3148a7d04a6308406b82bf172619247508e1d0c16309c6ba84a50b3e102c6348ee89e57175c053873106a627c4667895b0f12296c1968acb09f612244668c670fcd3b961a08af5175a2bdc5dd82ef0bfa1ed45db8a71176632d41408a8d1106325428a88111a9e302c5f88bef12120f241a4819717e63b947958b5517ce0dac74d8455197e1b8c2be85d7014e1cc41a989f1199e256c3c48a5b06822bd45d68af717760bbc2fe87b5176e29c45d98cb505022a344418c950a2a20446a78c0b17e22fbc4848aef0952221c56e878314ca08b41e48349032e09ec5f98c6f1aca2c7c6718b5f065a2b2c27d8b7b13722d9c6108f070c923c7c5528ef306d61b8c2be85d7014e1cc41a989f1199e256c3c48a5b065a2b2c27d87d30522049c13b88f50d0e383c78488f71cc6332a784cd89173e04ac4158c271d8a167c0248c63068a25c478481889de7094c31485710cc6318c2474ee598420a2a6e0c6011b813ba618d8e218fce36741504eff82862d2a78fc32d12b60dac536859b1996182c252840b063631cc78f4e6398c6398c7094f099ab637ca5b3cbe706d63a6c22a8cbf0dc615f42eb80a70e620d4c4f88ccf12b61e2452d832d159613ec53e85710cc6318c2474f0786d6175c053873106a627c4667878914b62b2c27d8bf317e22d7c6108c630c92123c63986630636367420584a51002182c665859b11ee29b455287d3024e09dc34388f510da1f9c39f8c1f1e3701247628f1b1c393b166ba89e511f52dee3d585710cc6318c2474c6f98de18046418833139621942b9886f043a24ec2ec8d6311060d043768b1f19c62d7c6758af716f631bc3008c831066272c2b9886f043a24ec2ec8d6311060d043768b1f19c62d7c57b8ec51e0e2e145ba8b9704a6185418e889916cd3c1e7838b871e122fe470784fa9e0f3c1c06188db12721f4c5528eff0186236c58f8ce316be18a453e89ff12160f2c1298e211dd23b9474a8ca306d605fc4368b6f1de621242b482769dcb))) (q (q (ReplayFast.packedGroup 6 0x132463786ed1aca2c7c6718b5f1c56368c2e683f3125e39844e18661053e1ed465a85fd05020bbc6148c2b185a30bc4ad805d17f6166c47b8f2114da094c5ed8c1f18c62a9430a897b1986123c3e9831d14860c4c331812700122a9c299865909f609dc4dc806f0ece35fc0be84a509ea12dc30584830efa36b41a481f9065a2e241e483bd15960c3c16c80d31e3617544364da39c4215c45f3836b1dca07847188455197e1b8c2be85d7014e1cc41a989f104220d044418eb91022353c6058d2912120f241a4888b1b46318c247895b0cc613ec3b38ef3094a2a9430587d3024e09dc14d8d23187e2dea6d1cc2106823b940f088831d7220446a78c0b1a5224241e48349032e38842b88be706d638c422a8cbf0dc615f42eb80a70e620d4c4f882110dda256c6128c630c92123c33184fb0ece12943058ef3154a1f4c09382770b322dec6964bfb8ae22fec6d14f219c62115465f86e30afa2f9c1b5859b14da2a943e9812704ee36247508f209c57359458f8ce316be33ac5798833190618047158ca509720c7439986151e0d38ae3008d6516be38ac5218aa7137208342e48bca96f736b41968c69959608cc52d8ebd8f120a22696caf705de17f43da8d2d03c13bce5368e850b360cb4758ceb112593a8652f8ea09c432bdc77281e11c6239dc1a0888317ce0dac63786ed163e338c5af8ceb0c5214dc53e8f1f04a6320c6c488331c422e0c5c2867f172e035c5c98b4b167e050c70e8ef30b9a270c75e87d3154a29b42cd8cb119913bce5f38c21184e0dac0f08e3108aa32fc371857d0bae029c39883531d7220446a78c0b1a5224241e48aef069212a44458add1d8a3bcc0248c6711ee1f9c6ce82a10636384c3238cc709be348c3b9829b14da09dc5528e3e9de73ae44088d4f181634a44848aef09522b741e48349032e35d46138be706d619247798ec50fa6167c0248aa518d229b43f387731b3a137c15086470636384a710cc6f1aca2c7c3d589b91afe18a41a08af71dca07844418eb91022353c6058d2917ce1bb471087b50bfa0bbc5d78c29185630b45bd85cd05fe24241e483cf069227a45568483039a03745ed8c670ace3c3c18a4b7b97ce30fc6178c2b1852338c58f8b5f04a636247188455197e0dac5bd8c3f185e30ac6148ce3163e2d7c1298d891c62115465f8be706d632842cd8a6d154a1f4c75e8e0110063aec7414b7b9cc6331c2cd8a6d154a1f4c5bd8ebc9c433b940f08e3108aa32fc371857d17ce0dac6ff8e2116c22e1c796829b04ee383c093895b09f61f4c3b38aa5094a29b43058b669e5b388477281e10682220c57b8dff175e0bbc2fe86ed1e5932c66338b8d9dd2384a71fc7d3024d39de11c899904f637fc2fe8baf05dd3c3e6c58255153622243f94e7b9cf620aa5bdce011d43200c6008e8296cf325c2cd4e218682220c77281e118162e8c57784a912d22b741e48349018e37fc5f38a7d1842398448e8c6f1aca2c7c3d589b91afe38c422a8cbf0dc615f475c88111a9e0dac5af8b291c422ef423f829b05fe1a3413b8d9b183e308c6318e63024e13cc247832d12b6191c3e987d718e6137c5528aaf063629b4311840b0b361dcc075892d12061f1c5b3878914b6200456584fb1c1e0c3c78d886d0baa31647014e218682220c77281e118162e8c1e48349018e2f9c6108dff1cc2247426786571d7220446a7836b0dda2ca44ad8e211a5a1f4c5528a6d0b3624b43e3878914b62f6c611868d065a366c56584f309f61f5c7078aaf061e188c07589031e453886731834111063b944ad8ce3163e2d7c31482530dda38841a088831dca07846058ba307920d240cb8e6118422bbc2548add183e30946318649091e0cb4639831b081608fc32384df12b6338c58f8b5f0c52094c6c48c6f1aca1eac4dc8a7d06823b940f088831d7220446a78c0b17ce0dac3768ef30fa62a94536859b0ee624b478d87c70f12200443684b11991388611f81e118162e8c1e48349032e2f9c6108e611b120dac6128e0f0c920cb427d8ef315961f4c52d8aa50f1229b43e38e869e630c740048b889d0f24b42cd4f2383f21c5c5b34ef39c62115465f86e30afa049c75e859904ed3b961a08af5175a2bdc5dd82ef0bfa1ed45db8a71176632d41408a8d1106325428a88111a9e302c5f88bef12122bbc2548add07920d240cb8aad1d3609ec5f98c6f1aca3b946be8ef316aa2d644158c2718420a2c79185669de72f9c1b5895b1de613ec2448ee51d36115465f86e30afa175c053873106a627c4667878906822bd45d68af717760bbc2fe87b5176e29c45d98cb505022a344418c950a2a20446a78c0b17e22fbc4848aef095225a413d8bf318de359458f8ce319d62bcc7438b83170a3cc41a0888318de2c7c6718b5f19d618a429b8f1f04a6320c5cb8e211dfe20ca798c8cd1d9e1f9c4008f31181635fc05a886d18b20b242ea805a9e6326e43998aa71e622e1458f8ce316be33ac55384390f56290c1518f0b12f61ebc1ab8253172e035c15f8b931696050c7504e8786d6256c77984fb1d36115465f86e30afa175c053873106a627c4667878906822bd45d68bb714e22ecc65a8281151a220c64a85151022353c6058bf117de242457784a912d231bc6b28b1f1d0e35f41a08af5175a2edc5388bb3196a0a045468883192a14544088d4f1816) (ReplayFast.packedGroup 6 0x1b8c2be85d7014e1cc41a989f111063ae44088d4f181608e431a84c918de2c7c6718e2b16f60fcc27d848917b6307c6338cc306261964037817d096e1df40fc8ca118fa35945af87ab0c5229f44dc82531cf635fc09b8a3d1b1230b4614857d0bae029c398835311ee0124762877514ca29547614c7d919a31f45fd4ca198ce32846638e631c262e0c7744bfb8dc615f42eb80a70e620d4c4f88b7b0ae20a8436a84fb18f63b3c331895b185a30ac61486ed17f631e447b848f1aaa34b46bf8137147a012426988891daa3b0a696cc6f1c560c3c0b78d4f1a520d045878d65163e33ac4dc8d2d0e662a9c3ce8add063a290c4e384a90b9e15243bb828515de084c16c8b411b1e175449b8e2f10da02fc4008d0914ae1e244cf87c719e6046c47e841496eb38846be83411dca07844418eb91022353c6058d2918de359448483c906922ab45ba8f23175e2f6c2b34f2396ea0d0457b8ee503c2220c75c88111a9e302c694890907920d24063888b1c422ca41778d230bfa2ef423f87b50d1a24746cd8c21184613cc3eb8aaf0c4603ac4818f2318ce318c6108c1f15de12a44b48add15ee3b940f08e311cee2f9c1b58455197e1b8c2be85d7014e1cc41a989f1042202544418eb91022353c6058c6f1aca2c7c6718e2b12b60bfc02e8f2118de38ac6338c21183e000c16188c515de12a44b48add15ee38c473b8455197e1b8c2be85d711063ae44088d4f17ce0dac6b28b1f19c62d7c3d5862914fa26e41298e7b1afe02d451e8ec50092380c5c18b85057e1f9c6ce82a10636384c32384df0ee6368a701c95b0dc615f42eb80a70e620d4c47b892d0f8e1e24631848f17f231cc196831b08162004701886c9e433c845c18b850fce0cb4466848909f62b2c52d80d30f121f1c49688f7180626e46bf80b51c0621b2790c5710dc615f42eb80a70e620d4c4f88211012a01744b48add1a9e31bc247866309f6322c1968f21159635fc05a80d31c0621b2790cd65163e26e4399831d001238ac1968b89159605bc52d8d2d0f1223dc3e3892c9c0731642ea8e0296eb2f9c5ba83411dca07844418eb91022353c6058d29121238841b58e3108aa32fc371857d0bae029c398835313e231bc58f8ce318c6319c7908c2d18521e0c5328a551aca2d7c3d586291372094c6bf81371b123b0a790c57116f631fe27d84890cc6233463f4b7b92b630fc1088767094a182c5bd4b7595ee0bbc2fe87b5123a3b941a081e111063ae44088d4f181634a448483c90692222c6918aef09522b7457180c7032e38847188e7717ce0dac22a8cbf0dc615f42eb80a70e620d4c4f88211012a31bc3768d65163e338c5948e2b17b6307c6108c23184a318c633868d0c92256c6cd805d09e61f5c557862301d6240c7918b7512b6319c6108c1f18de38ac57784a915ba2bdc77281e11c6239dc5f3836b08aa32fc371857d0bae029c398835311063ae44088d4f1816359458f8b5f0f5629f44dc80b5147a39ec762804911ee24b43e387891e422e0c5c287e7065a3674150831b1c26102c400886d09623322790cbe706d61b8c2be85d7014e1cc41a988f717f2318c2478c730636256c49687c70f12398c1968cc9081612c47404b7596ea2e0c5c287e7065a233424484fb1596296c06987890f8e24b447b8c031e4226e25bac95b03c238c422a8cbf0dc615f42eb80a70e620d4c4f8848f16ea15c433184fb13e2084404a895b00ba0cfc6c883411a9e302c694890915de12a456e83c906922b8c63786ed075a2b2c4a48a5b01a61f743c488cd0f8e1f9c49688f71e4234b25bacc8b0659300e5af8aa70872290c151897b06ae094c73d80d71d8a0122645cb61170e322c60187e69e4335fc05a8a3d10da012425885d51112310c3508eae9a5b38ac6be8d65163e2d7c57b8af313721ccc5538439063a290c151897d075225ec1ab8e7b1d8a01247008e5390621ff46bd825698030a446008e5303112fe65b08b87192e383c27d8bf89b4729b455282911802062469280a49c432f9c1b58ee503c238c422a8cbf0dc615f42eb80a70e620d4c4f8834115ee220c75c88111a9e302c6948c6f0dda2c3c6b28b1f19c62d7c6758e211b462e0c5c28f0b1c5634b42e6892f1cc2270c33087b51c6e17f466482ef0b3630a46158c2d185e29b47908aa504a61f4c4bd816d024e290c2458277154e2b7c4dc8c671afe1f9c27a88cd090612241a484fb07923acc16c8d1d16ea363c47e4d2d9c42368c5c28b8317ce0dac77281e11c62115465f86e30afa175c053873106a627c4108834111063ae44088d4f181634a448483c90692222c6968c69053609dc0938c670fa61f9c196895b154a233453684890b3613ec7584c699a4630fc4ad832d18ce1f9c466848909f631a2696c3411dca07844418eb91022353c6058d2912120f3c4f480dd07920d240e6848318de368c7108b851e1638c422a8cbf0dc615f45f3836b0dda359458f8ce316be34b46148c2b185a30bc61f8cc71e42166c1298a6d12f62a9452187d3154e049c4dc82771afe215427a8c6d17b63c3a696cb8517062f9c1b58c2118ce1f9c196895b1a5a23343e98489154a13ec5368acb0b36296c7064da39c4215c457b8ee503c238c473b8be706d6115465f86e30afa175c053873106a627c410880950682220c75c88111a9e302c69482390c6a)) (q (ReplayFast.packedGroup 6 0x2a9c4008d3d1d8a2d345ae8b5910da20ac0bf899917462dec57784a912d237646644ed993ca35d46138a971bd23b62719c80108160cb45c38e3297ab1f9c6ba8c270ac6026c164859f152a385c0064d3d925a26a46b28601190620cc5aa89b91afe1cfc51e827710da316469e4bcd89e6366c3464d3d90da34f41194e0b9c16350a744c0c311b624e43238cc709be0eec25984370ca626dc424818904ee0bb44ba8e89095203447618bcd17aa2a8412a8c4719912f566928891069e29a41a48a650586222c07e822d118a39b40528bd51b02348c5438e5a997f25d469283c90f06000c1e7834914ca0b0c4f480fd045a231406e8e6d014a09546c081bd1cb538de5f38e8b1dca0d041b58e3717f232fa6ecc86d18b212c402d4e1b9d0a3c2a6dfcd7f0466070c6df806304ee313405a886d18b2386a643c02d0d422a826dfc1c31b7d32fe06188db12721f4c552836b14da191c26f87730092304c65f8e5296f7070c6644e53991e270c6644cbf93ca35d46138aef09522b7461088fa9c6f304c7458ee50186236c49c87d3154a38dc7428f0b1d16304c71b8ee50186236c49c87d3154a3a147678d29125a1f1c1a08b1f0c8e2fdc26f84fb0776122425988cd086e194c4248cbf168e2d545ae84791066320c3008e0114be38f430a897b063a290c00484eb19962e0c3f3895b0f12200443685d518b2026c16c8aef078e05fc4b48376997f31bc6b28b1f19c62d7c57b8af31c563b1465f8d7f0ad226e413b8733154e0c74521897d075225ec12980d718f205bc7294cbf98de3b9406188db12721f4c5528e851d9e3a2c49687c706822c7c6718eeb1dca030c46d89390fa62a9474285711d1624b471c87c699973a146c68d291dfa332c43689690baa12a457782d89dd735945af80d704a625ec4ad8a430f122a9c40089b90e7e28f4436827718b23baa5ffcb5f1b0e1bd44ba80bf0312346c1a28bfe9c6f31ac12d8ee518de0d043768d65163e338c5af87ab0c52094c70083450c02320c4198b55137235fc39f8a3d1c6e3a5478c886d0ac232fc0c44e1b90da34a44e182ab1c36242265fcd2912ea175416c83cf13d203741768aa09c6f24b406188db1272191c4d484df077612cc21b8653136e21240c4827712ea3b22745cee50186236c49c87d3154a166c5368be706d52e860e18ba09947256c3058ca309492e366bf89b899973a145c48efd106221b4018817f0baa31646cc83769d0b2e147424eb99dca030c46d89390fa62a9475c859b19962fe66338bf917062e145c64ca1936a39861fa80c69d7329b45f3836a994731946514f199dca030c46d88490c521eac63783411aca2c7c7008601190620cc5aa89b90e7e28f4436827718b23c6273bcd2512ea1b12651cca317062e143f3832d1b3a313e20582a10635328e6278ca297f32fe47314bf7925a1f1c4ad832d17ee1e22732c86d16e6399268fcd1f15d93b166b28b1f137e38044dc897b0c622a9a768cc671da138e66318e389dcb0d0457b88831dca35ac2308ec50bfa0bbc5dd81e1181638c473b882b1a963ae44088e6115ba12a437d8c2b185201343e08be706d61bb465086e30afa175c053873106a623dc02488891d1539864158c27184223ea762caf715ea1ed476281e11c623ae47308e77102220ac6058c8f1a96309c71b4ec58f6a32545d68bb3176e2fbc5f88e9b196a29c413d828110562a346138c0d0a2a20446a689091c6f2bbc2548add184223ea772cc6f11060d043768ee503c238dc5a38b5516ba2d6423c8833190618047628be706d638c422a8cbf0dc615f42eb80a70e620d4c4f88c3f199a2bdc73b882b184e3ae44088d4f181634a458f8ce316be256c5bd84fb09121e246438b83170a19fc1298629119a3b3c3f388010ac621b404d859f15ba12a45778dd8990f2f9c1b58e3108aa32fc371857d0bae029c398835313e22dec27d8c870c5215c43318c63091d321e58f8ce316be094c7008d89100632846434ec59066320c3008af703c238c473b882b184e3ae44088d4f181634a417785fd0f6a39846ff8ba307921e0c5778003079e0d2453284a9058627a40cb80fd15c617bc1168add118a0374610859f1d8a309414587c917820a6c6338d9915ee07847188e7710562f9c1b58455197e1b8c2be85d7014e1cc41a989f10422025458f8ce316be256c02e833f1616322c5c18b850cfe1f9c1968253075a223c31489c7119a14fc2448e0909f6217468b8acb017e034c1be886c99172f9c1b581e11c62115465f86e30afa175c053873106a627c4108809512b601746338c63091e322c631848f18e60c6c4ad8d9103c22bdc17785fd0f6a37fc5f3836b1c62115465f86e30afa175c053873106a63ae44088b1f19c62d7c314881d04a638046c4880313de01243fe88f71b1624b45fc87c7065a384c3c4840b0c8e200426f886d1caa12c45528c011885322e2b88c8b0cc60cb427d8acb01a621b435b80930f8a373c54787949617318c2eb80a70e620d4c58582771c7a123c093804918e61f4c47b831b154a2fe45368e131d5a1dca71bcaf71dca078471b8d6d16e933366668210990f38c422a8cbf17ce0dac2cd8e71190d38de5d48bb51c6d35b65d58bb91c6f3aac6ff4b759dca078457b8b750cc239843da85fd05de32d41408e37053e35b47108e311cee2f9c1b58455197e) (ReplayFast.packedGroup 6 0x32040f089a1175a2ecc5db8cab1b662cd45ec4f0b9b722422745cd751a263a2a700cd9318b20b245128a949d172494686861e990734a44848db9196d36ee5bd8dbb196d325e6b48b13064d331e4cc882a9bf70a8436a4bf98386232c4fe4e9597ce3b9406188db12721f4c552836b14da166c74a8bf91b3d2dee6148c2b04a93a5677280c311b624e43e98aa506d629b42cd8e951d72078444183410dda2fe45bd4e5386922b8c6214b7b8186236c49c87d3154a0dac536859b0c8e137c3b98b7b1ca626646fd8cad198e2042729cd290f820124230882b18260b6457784a915ba30847144cc78f820124444898716f6331c6b58e530792000c1e78349058627a444588c501ba28b40318bd3178a2f8c6914e959d7207844418e95102232b46fd8ee50186236c49c87d3154a0d0458f8ce316be325c5a38b4d16aa2d745ac84791066320c3008e8b17062e1433f82530c5238047858ecf14da367c2cd89991df62fdc415880109f621b42448c5902fe23345ea4e0197ce0daa745cbe71066320c30081e10186236c49c87d3154a0dac536859b1d16030c46d89390fa62a9458f8e0114be38f430a897b0c520c74521800909d6332a745cbf91d15325e5f38ee50186236c49c87d3154a0dac536859b17f23b9406188db12721f4c5528a6d0c8e137c3b9859b125a1f1c64b8b850682220c74a8811195a3ae40f08d9f077612cc21b865310922e340248b7b1a5237ec4cc8b8318de38ac58f8ce319d6302c16c8aef09522b747758eff1da13a2e06188db12721f4c5528a6d0b3632b46fd86471b3e137c4cc8773105601246948b7b05b22bbc2548add1dd53bfe5af86291dfe094a775cc0b184238a25c6cc97170a31bc1a08d65163e338c5af80d704a625ec3148a431d9e2a9c5c68eea992f2f9c64b4e39835628e264bcee50186236c49c87d3154a0dac536859b17f20dac77280c311b624e43e98aa514da166c64b892d0f8e38e463783411dca030c46d89390fa62a947158e8b06d629b42cd8c9717ee13ec75c81e111063a544088cad1bf6367c4cc864709be302c3b98ec90092261c77d8b5f14fa38cc6718b1f16be18a41298d8914fa030c46d89390fa62a94536864709be1dcc024859b192e31d464285271cbe02fc68d8e7a9c6738cc6ab8e0e9c7315c471c4ec99dca030c46d89390fa62a941b58a6d0b360d044418e95102232b475c81e11b3e3a2c6fd89991056325c5fb84fb125a26a46378e2b1aca2c7c5af8c0b1d923bf463c812b072a38741ab82a3087226e46bf873f1bb13a2e1b58ee50186236c49c87d3154a29b42cd8bf91d153766694886d0baa0b6457784a912d237641194e8b9dca030c46d89390fa62a941b58a6d0b360d0432384df0ee634a46098b7b05b22bbc2548add1d160dac77280c311b624e43e98aa514da166c64b892d0f8e3b242b88e389d1701246108e299aea309c47d84090b3d3b266378ee501860dac32384df077612cc21b86530dda236c4248939136e0d043e98aa514da166c49689a91aca2c7c6718b5f0f5618a44dc82531afe28f41a2827703123b240c38e2919913a565f38e9517f23a2a6abcd29105604ac6ab8e1d10da366462c85d51d7d355e6ab882a9cf729f41af8ce316be33ac57a882b1cf6343c30f8cff025633bc5c4872703ea189c3c74e959d2a36247458c9717ee13ec77280c311b624e41b5864709be0eec2598437136e34f43e98aa514da1dcc0248d9f1c6e3ae40f08c6f11060d043768d65163e338c4c38c6b0cfe200c11f820d03120bb465f8ba31c563c7c4dc85711dfa31e43ce8663138e123c1428ea51b3226ac7324c6b9d16325c49687c718d61804641883316aa34f477280c311b624e43e98aa506d629b432384df0ee601244c38d891d160eec25984370ca621244448d9f1df638dc75c81e118de0d043768d65163e1eac53e8e1b13720afc5aa892d13522d7c7298c0b0f060f3c53289e90a0203746df8cc91c662e8418d8c751bfe0a8463989991b3a123c4158c5f18ba1f9c0958f249c3734f477280c311b624e43e98aa506d629b432384df0ee601241dd84b3086e261c6c489b71d16220c1a086ed03120bb465f8e5298d731ac5c18ed09d2b3a2c64b8ce3163e2d7c12986291d1624b43e38c6b17063b425ffc7c306ad386670c890697472d345ac882b13322e8a635c5711d1624b471c87c69aaf04ac4698e1c992f2d8464b4c8590560c6c63a82a118e636742478c5f18ba1f9c0958f251c3a32142808d99017e29946ab85a701e619bc6644eff94fa14dc5c98b971dfe3872729cc0b1ca534f61b58e8b1a7a0dac635825b1d163b9406188db12721f4c5528b0f163e338c5af897517fe3a5470d862904a60d140c485611e312ffe4ba87d3154a2d7c32384df077612cc21b89b717fe06241a282530c5215c474282a10daa2fda69ecbf91c6e3a2c75c81e11dca030c46d89390fa62a94637888306821bb458f8ce316be191c77d8d9f09be0eec25984370ca6212469e8ee50186191c26f83bb096610dc46d8939136e3a2c6c68e370fa62a944418d651b12035c1a281891a4a357c52f8601190620cc5aa83451b123b9475c8c6f11061bb46b28b1f0f5626e46bf8a3d1d11357e2b88e8517ee13ec331848f1abe37cc1168a65034a17a473b80a517d20eaa69ec25312f618a45218e851d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cca636c91918853ac63548d4298d311646a14c03929a30226d1c08b1609380e3418d229e4308444f84f2391b6030a679c4c907852d0648e85a29dab04bc1d24d2d893a0562705c54b1c153ba64d08e0b88be31c26c1cd831c16060a6ddcd791b753c366b78f0c990336346404e158c4a30746b28d930d0e02c470a4c879af2321a6e3cd651b8d35666bc8b6918b6356273bcd691ced347e6c18d1e97f7364c54a4c7d9b261c8a710cd8d070935f66be83149ce335f427a4d6d9afa21525bacd6b0ec93ab66b289f49b9f35943484c019aca240272acd6b007936166c280249c27365c2b54c8b9b0614f2585cd971035396e6c188ac988f35a423a4de99ad20292762cd8d0ac92fa66c289329be736141fb4e899b0a17426afcd7908613a166bc8aa09e3335e412a4f259af2018a582cb0509a936766cb8ab298e7365c0794dbf9ad62b2270dcd6b075539966c68abe9d4b35a41934f1f9b1a08825d1cd8d0bb932fe6c6840098d7365c1c34e379b2e1cf269ecd0311cd3afe6be84a29bb3364c08a4e1d9b26171a63ccd9912e13bf66c687569aaf36340184e0f9b2620ea73dcb6911f9397e6b289b8966b2cd44784c859af21e526d5cd9300b5333e6b281e29603344c5804c75984e31d265ecd751979349e5af82529e3b35e478e4b7b9af22dea647cd6f191d32266ba8c889cdb360c7364ed19ad23b425e8cbd11a4d382668a8e089c0f364c7034d3b982a34ea77dcccf1df5398e6588e6297b32f6421e4c91984e353463a4cc99b260dda5eac189136e24e2580cd7500d60a6430f4c939a4a324a5d4cd7110e12c1e6b8850e9bbf34a46b78dde9d3731644b34af1878e1fba745c93f16a63a2a713c54312721e6c3e94af99a460fd44454df98d5e0bd426b8df915f22bcc7134df99bf22bc271cc8131142110c71c4df59bea07fc4fb80eb0c462abc3eb812f074a127474d4df583c207fc4fb80eb0c462abc3eb84f31be9329e1dd84b297cb2f94392895a97cb28845f24cd18e623aa60538c958bae37fe2be86e315fb2bf422a8dff009a1ed464a8e9b82b23a6a5f2c3f10d1205cc39880a70bae15f43718afd08aa07fc4fb80eb0c462abc3eb8be506d605cc39880a70bae15f4371804d0f6a3aa46688335038a086c517852f070533465448cd09bff078457e845503fe27dc0758623155e1f5c2798df495fb01343da84191d51326e64d87b50bfa2ee457e82ee9937326c5d58dfe99372edc0f04ea99d52326c57b8aa91bfd3aa666182ee9d9f1d9c76784fa976b2ed47548ca6976b2ed458382ee994f329c5d48dfe994f2ecc0f04c71994e31c2581cb0315fb2bdc57e8b0108792c1e57b8afd00d138c67188b0717a932be7188caf160e2bcc64c4e3195fe2f645384c99955232d277dccc517760bba661cbbb19852f665ec8efb01ee26cc1e64efb9df6243446b80f69df700044e983cc97b32f6477d80010cda0f3277dc90d073a03da5ecc0f703460f32666c95b065a2b2c52d878917ce33344f88895154a1f4c49c88db01862f645848bbb19861ed477d836a97b3225455287d31272236c0618be717c62f7c5ec82390c6a325464c87b50bfa326c1774bd982b22c0c1778ccf188616e44f486831a462f6422a84190dc615f42eb80a70e620d4c1b54bd9975a07847188bd896072c045818cc91921326e5808b031935333e3b384a517ce3a6c4ad836b08aa182c20c8ccf0dc61e242be8a5b0bae2b2c053832d0e622d846d54cab9bba0a045dc8bb50e362a344d08cab14e1372617b8b59087e24fc59e88331902372263acd750d15370e6168c291b85320641c89bf0061324e6c18c2f185205a46ad88ac9e1721443308d6f1a52359478589009b372eb45d98cb505022edc5388a8d17e2325428a8c8f102136ce6cc87cc995332a41684be19ad20a3a65ecd1302562d4c1314c45975e2aa457b82ef0bfa1ed46b48bad188a07825f2c12f074a12740ac8be5197a2eb40f08be517c22f742798db31b36324a65ecc81197938ce4b68a5d0f3d31ee21984da97ff2ffc2324ccb977633141778bb3175a32d45db85fd19961ed44158c951832056463d87029d9339440fe4d9f97ce32c46cf836a99632e145c18cb09da31f4469b8a2c9dff2a343204e7f94861ebc5a54eb39ae218f2664ccc913413bee02685fd1df61b8c177857d1d6627c473f4dab86a636ac4f84eeb8fa624e2715c24906821e7a712c0c30fa6389269dcd6f191d370e62c8dc29df70134371857d0bae029c398835313e22d8c77d859b14da2a943e9893911b6030c2fe82ef187e34ec6664bd5923a168c25b817d00de19645968b3117b60b445ea868c98f701442a5818d195633262108a709bdf302443c8def09fd2bc608884d7124626045788c709e0b2eec6208cc51e0a0bbc1dd81510fda1d4c2738653086e1bfc259859b06d6328c6644ecf98f63b3a5c6c7c30871332e11c89991bfe32540f0815917763a6c1778e3d8bfa09ea734ce690cb1393624787e7119a39325eacca90eba214c18980370fea18145468281196a2eb40f04cc1984e35d447d4cc3975e37fc0f04ccf9776331466782ef13e210641a986e30e6215f405385d69d373a6c5ec4c8197ca2f845ee83a51902330c4d082d119561fd46608a7097b307fc4fb80eb0c460b4455787d717b12fde28d83dc97b332a42c4812f09e6) (q (ReplayFast.packedGroup 6 0x2d646898b39167608ec7a1826102ee0d5c7538ceb1ebe2d2c3658fce9b93397c399879d154e381475380a91e8a372467b8a1d1cfd3f3e50e8d569cfb39f478b4fcd926e3aba7e5cc591cd53f267378e259c4a08e27dccb31165e2ee45d78fb91b822c7472f88831f8f2c447744fc5985a30a462c88a310f13f0e5dc8ddd175e3f0677f8af515f62bfc7054fbf82fe3ef2760cb611d82391a75fc2f30f2e3afa7dece8f16f53eee7378c949f732cc45978bb9175e3ed458c8fb78f163ba27dacb5502a6397a7b8cf79187e30ec7b84fb39ef230fc7938e429f633c8461f8ebc986f0a7c61b4faf9872391a7d6c6ef0ba62d9a7d5cd51186d3ea64e18c369c3310147a04c7398e638646644fa78d0e2fea7cfcc7f1f3d3e965bf8c2118463e2c38b8ba89f472f6c7d0ccd31951336e2e0898705da3c64736886b18092bf666d8afc9d3f302c3308d4f1ba23a7c5f04f9f9d6a314a7cec1491c7d375e7728dd69f3731647cb4e7f9b823d7c0488e7e9f331e2c441879e9f2f37546014db19b6237da7cacb7317953dbe5ed84d908c23e42658cc6718c632c47b78e629f272f6c5958b2f1f233c4c6fb4c7f98ce318c63f4f7f9b623dfa7c7cd511d8d3e365ed8bcd979a3adc5948ca89f172d047348db117b63dfe6568f7f1d253b866338c231842354c37a8f2506522f1c4358bc51bd22ea46a08ee116153e265ed8b031c723e1e6968ac51e262ca45f24f8595ea2bec5548c8c9f073dec6fc8af515513e065a08e691b622f6c6da8df71eff2ca46694f7b97c632d45ef8cd91ef62bd477f4f7b97c632d45ef8e3119b2382c57d8efe9efb319c6318f7d18ce2e0c5c28da518a6313c7404f7d9efa36846d28b871b523dea7bec7671d02314a7bdce8118a53de65f38cd09eef256473d4f7597b63c4a690cd211cf53dce1fc8b6698ff15c463f4c3d988230f47b8cb611e4e395a7b7cda1170e36927b3cbad195e3d9c57a8afb19193db67218c411e4d3dae7908c411d793da60298dc097d321ac5f44bb199563d9c77b4c5f98be36a25d5cdfb1d1a317e62f8da49ecf2edc7b34df99bf22eac381871b03192eae5d58bb119693d9e6fe8dae98af352c6e84db79ba236dc6604eaf9af234a47574dc99aea36346e44c83982a35bc6414e6b9b263c3276ccc1b1b1a3b625b4cb6918ae39aa774c0690a62260453884211dd1382e034853113021c0c0288e0a9ecb344c6ba84050c3d2e866bc8ba09baf2c6c5958dd699df33bc313878f0e4d3d8e67780e712e61c9a59fcb3f01ce079453b4f61967e28cc4fc8a769ebf2cfc36c84b914ed3d7659f8631102a29da69ec8630ec634f273dcced03d639ea7adc2271a793d6601d8d3c9c03228c6088e0097f334a46b78bf89eaf2f4c6b383329eab2f4c6b3814e9ea72f4c6b386e09ea3365432f4f4f9b2a06d26bbcd7718561f926f0cb5b1aea37827a6cd8b186603327a5cd89076135ce6b980ac9e933624618863e9e8f344c6ba87a09e8b344c6ba806a9e87344c6ba843e9e83344c6ba82629e7f344c6ba861e9e7b36544e04d819b0230d42d74f3b9aea309c2cf4f399aea309c4f94f379b220fba79acd8b1866126a799cd631792159a6e8cd291ade2422708cd6f1c213c566948d6f13f93b1e6b78d2905b13c5e6b78d2905b130de6b78d290b5135ee6168d7b186e20325e8cce9078e09e45e84c8d80d214c44c0871b1dd131c65548981142a31c2669c1e119a61a325e6cbcd03c138e671c81e09b63078418983a49d6f0784279858896ff07e448e890296fb0b4440886750a2932b616888110fea32b25f2c2d10cea05625cdc32d091e02fc3f38b9b17ca04ec2c64be591022f9277cc32d1df221b2627cc4f065937d619683ad067d37fe20a8049107a23da723ce470829395e72b84149d530dac2a18ea914da019a653c36b09be329a737ce6f06d53346668835306d5325664a8291031138fe13b8e3f1bfd38f6177882b1c7a37d272ec2ef1cba05426f6c68d025e1d72789c0370d19327664e848e9bf737ec05f4ebd92b63af41194c7792b621b463b860a98a7314c4ad4f1192b6017404a4f27935208ca760cec10465357602484df0ee5390e024892d11ed2d2e3e1862f16953cbe3e1846499ff189c1f38cfe9e53189c1534c4382f216e46214ed782f23b5a604c17909fe3022659c1790de137960bc86709d9b146c0fd8c429da7146c09e8c08960b146c5098b049a47146c4048d229a63146c08c4b958a360de2780c51b093d3b9e1e38331029933761e383db188537ae1e380db1a45349e073834d1a4d3816073825c971328cc4898b889d4f28cc3824e1f8b6a217c6044edf8b6a216a765c3f50a160532776c3f5106a2c12777c3f50add33561fa820e9bc70fd40e64cbb87ea03f2720c3f50e99369e1fa84929ceb0fd45564b358db20ee459a4e358c6225ec6934e978c622082778c81105620ce272cc811093a1452749c81114a632b277fca710e0610840c64df994e21c0c77f8df89def218c0098c429a87218c5068d42993f218c2f78c089c8b218c37b8d229dc7218c45c4c4990c6130a784c86303b938264578e0896cf1e147044f2d81fe2e22741cad319fd3aee1af8cfe979714dc5a54f0795ae2cd2652c01f16693a864c58b349de705b46934f1b8a56349a6d6c6151a4d38363148d26966726bc5994f0f8aba) (ReplayFast.packedGroup 6 0x40127efcdc1179e3f7a80ccdcb1cc53da65f38e6316d632ac7bc8fb11d6a31fc53e8d751f7e2b145f28edf1ffa35fc73790171f6607247b48ffd03923efc5628be51dbe32ac6fb8d7f1b0e091c5bd8f13095a3f5c6e28dc1179e179c60790191c7d3da65be8d0d1e8a2d345a98c25183e2f6c7fc8bcf1a522dd47b48ed3027140660588ccea02f3efc5628be51dbe3ff46bf867b0a3a3f647fc4d7d9ba61e8a7dfcfbf1ee232c43b38eda9dbf372c6558ffd1dbe3f0c6fb8d7f1b0e3de47d88cc31cc62dac6be8e6316d63c8c7fa8eea9afb08e45f38cc71cde35f47e18fbf200535f67d98a3d0e7e38fc5ed8d8d1d0239ac7de81391b7d372e7b88edb19621d9a735cc591a9a39aa803cf791f6230ac6168c3118663f9c8038e810dd21a1c6e58d7c9eeb3dd40684edf9dbe3dc476d8cb10ecd3b7e7df8ac517ca2f6c7bc8fb11d6a31fc53e8fc316b235d47fe8d7f1b0e318c6338b7b095a3b7c72a8d4f1816387a80ac2151fa1404e60f8c25185a30a44b38c090ff135b66b6829d1eeb32e478c500f985a30a47615007985a30a47614ffd9ffa31bc8038fbf201e2ca48088f751a5940467bc8fb118de3ad47e18b591f8e1eac63f500f9ffa31bc7df8ac5200e3de47d88eb51b0e32ac6fb8c7f0f5629f45f28fc316b22f6c6318c671e263ee45be8c0b1a9e387a806c8830f160982805cc0b1c3f3de47d88eb51ebe175449b8da91a1e3fc2651cca31cdd3efe5dd8e3919e618d45f38e6304722dac7918e6f1dd5401e7bc8fb11ffa31bc75a8d8719862eec63f87ab200e08e431a8cc719e638e48048fc31f7e3f1c5a68b5d1b1a3a046a590049f7f3ff46379007047218d47318bbb19e638e48048fc3158a330c6638f791f623ad463f87ab195637dc8018fb317b636347c98f131f7e2df46a68c0d1c5f31fc48587ab1b0e3de47d88e2f16323ed470f8dc09c5f2cc448587ab1b0e3de47d88bb9175e40047748b131ebe363c2ea8e8116ba397c5a48b1d1c3a38bc6e0887303763a82804cac51a5a2f945948f74a00f3c8c7758ff518de398c5b550058baa3d7a801ccab17722ebc43f89e51e263fb45978b311f6f220c7db5001962e2ee45d78b2f04763ba27ffc6871ce1387e7af89371b1e17547408b5d16e6387473fc5751f9f0fe449a8baa9ebf30ac6148e7d1abd3f563cb8dd89f7f3ff47e18d871ef23ec46b48fb91b7e2d7409c8fbf1d0131be7b88edb19621d9a7e3cb1b165a2cac5dc8baf1cbe31bc7e34ffd9ffa3b6c65887669d4703447dd8ea31cd93f8633d851d1fd93ff65b58f711ffa2dac7bc8fb11ee23ad46c38cc319562eec7f08c311b122f6c7378eeb1e4608e431a8cf31c7230846318c6718fe27fc7ea8cc718320aec7f680991fd237dc7898d4b1ebe30ac614800d1d1e14d478c4f5f9e7636646ab86ab1b4a37ec7af89371cf93ff67d983c10cf6075c28e8fd91ff33de47d88eb5198632ac5dd8be7184a307c6318c6718fe39bc53e8eeb1e4608e431a8cc719e638e47f68d0d1ff236347fe8fcf1cfe0ad45e78c591a52387a7e7cd0d1b0e3d145808d991b4a36840138dfb07fa3f3c06e8e5118b233227fecda916b63a0273fcf791f622d6c7408bcf1cfd36366338c631b1936a67bc8fb11b523ad27ecc51d03ae19ec1e08f791f623ad46c38cc319562eec6188e6f1dd63c8c11c8635198e33cc71c8fed1a1a309460f8c6318ce31fc53e8ffa9a6b337c5918e0c9ff73fe46158c291ff634d47ec8f791f623ad47fe8da5170606fc6a88e8c9ffb3de47d88eb51b42009c6a88dfa9fb33d145a98fd9095a3c627fdcf791f623ad46948b7b095a388c78b89370baa3f645a98f45160236946278dfb02423a027fccf791f623ad45a68c1d1b533d145808da5189e368410a8e809fb33da45e78e1e9fd3337c7068fe3164a370429a8fdf98322dec2568dc51c46333c2e68c569fab29f47e98fd51e2637dc7ef8f431e8e2d14659ccf91c193f867f082391e463bac5b58be71cdd3f9e6328c611b1b3fbc6274fe19ee23f846278c6318ce3fba7f0c6351ef23ec47b88eb516d62f9c7f081610576318c6338c7f18322eec6798e39158a36346c38cab185e30a47f38f1316522df4610811f1f7639b44a98503028a3a3c77a8cb31f9e352c7af85d51fd13f865f38bbb0c6a33cc71c8f791f623dc475a8cc31956331c5ed8c6318ce31fc53e8fd31fc23de47d88f711d6a3f4c53e8b6b1b0e30bc6148fd501f23eec73689531e023f5c6e08bcf0dde370c6d08e811fb236927f0cf131fc237da7f7cfef1b513fde6558db517763fca7facbe71cdd3fce6698b291b613fc67468dfb1fdf2e0c6d24fed958a2df472c8feb96523c4a7f4cc791e753f966168c291fc93f9e6c38cab185e30b46148e591bee047c66f8fbb1cda254c7808fe31fcb14d47614fe39646297c7064fe19fbe3d0c7a38b4516a633e47068a5f1b813f7e7e98a7d1fbe3f4c4ff8a7d1646297c7068d5719fa33e45d38f451b4a2d1c7d68da09fbf37045a9812b1e8a369467d8cf91fbb36847edc0d71c1a2d245b34fd989de37827ebcb53127e3d0a7eacfd313fe29f46ab86ab167a36947a18f471b422d1c67d8b669fa7174c1ca8fd19b4a3682760cc3f18763b0273fcc2d1852316443c4fcf985630a46af4f5f985630a449b8d5e9b932cc458e8b591a2637245988b2f163a))) (q (q (ReplayFast.packedGroup 6 0x3ad463f8a7d18f63f8473881d71986316460e8bcf1a1a0f046168c29184a307c6318c671a5237bc0578ffa98e70c845a54f019cde38fa6bac1771d4e1b2c7328efd0d561bbc7984e7196d63b047314fff985630b40588ffe9b9b30746158c2d01621a1c6678dcd1ce131be5a98d0d1e893a6e5e78c2d18521c1c74d4c7b97b631ea735c9371cf931ee63d8b2d16522cac7df8cab1e2634b47e18e6b18de37047df8c7b16523c4c6968fc316aa3de47d88dcb1d6a31fc3d58fc71cc635d460689e51a9a3ecc39f8d8d1f6e3a026bacc6f1b823efc63d8b291e2634b47e18b551ef23ec46e58eb518fe1eac7e38d7f1aea398c6618f0118de37047df8c7b16523c4c6968fc316aa3de47d88dcb1d6a31fc3d58fc71afe35d43288be71cde31ca780ce1b1f6604e47808c6318ce403c7e98d89196539ae5dc8fec9b7f38a46df501199c6383263dcbdb17d63f0c7df8cab1bee3c4c5978b3118f632ac7bc8fb11b9635d47318fbf1bee3c4c8088c6f17d63f0c4f28fb31f9e28f439f8be71cde38fc6c68e6b1d0131ee5dc8fec9f9f35347bc8fb11b963ad463f890b103a1eac6e0815316622cbc6068b551f6a2d2458c8261162a3f3c5f38e6e9f9f36347db8e811d7e38fc2b48e7d1b1e24dc70e8c7b1f9d40465ed8d7519862fac6378dc11f7e2b147bc8fb1195637dc7898dcb1d6a398c63f8a7d1fae3a2c5be901118de370449f8fc316aa3de47d88dcb1d6a31fc53e8f3f1a0219446318c671816387a808cfb32017318c6338fd298df2f6c6378b2d16522cac6ba8fbf19563c4c6968fc31b96398c8058c6f165232ac7df8f131a5a3f0c5968b2b1aea40446498dcb1cc626fc7d981b31ef23ec475a86511b0636347404c9397723fb2805ccc3201626fc7d989e517723fb2805cb2919563de47d88dcb1d6a31fc3d58fbf1e2634b45968b2b1f8e2d348058f791f62372c75a8c7f13fe398c80489e51a9a3ecc7f18a5f19ca3bf474c8d9917ce3eec6108c6318ce3cec6d287751b4236f455d8c92a0172ee47f64c93992637ea637cbdb18dd400e2908f0298df35d45f58fc31f7e32ac63789bf20062fac7e18c6f036626fc7df8ac51ef23ec46558b591b963ad47318c7f1f6629f46fb8f13165e2cc45dc8b7d0ca2318c6338d8d1d02353c60b8e1ea007330c6fb8dcb1cc6400c7d94c6f97d63f0c8048fbf1ef23ec46558c6f201640047b88eb518fe1eac4ff8df71e26318c6338d8d167e2c7478f4b3f9d02352c6068fb69e3f2d7472f8b3b1e3e399437785751fa1402e5f58fbf195640047d990031bed400676d8cb10ecd31be6ba8beb1f8640247df8f791f6232ac6618c6f20023b6c6588766a0033dc475a8c7f20023e42637cbeb1f862c747df8ac51ef23ec46558b5918c6319c7c98c6f1bee3ad47318f1318fe3ecc59887ab14fa2ee472f8b7d1672194479f8d01201540065988b591a262c743d589ff1cbe3ed459d90011b923c7c67583950ba628747968b3f1795330e6618cc704723c8c7fa8eea97d73efc5628be49aeb2dac7608e629f6f05fc5d7c5d51cfb39f478e4bb997722ebc7db5009998640246ba8beb17ba372c76f8beb1aea3ff46bf867b03ae14747ec8ff89dbf3de47d88eb51aea402476f8ffd1b0e3efc6618cab18fe3fa45f58f231fea3baa7f4c239198e398c15d8fb31fda03247f44bdd97ba05847124beb96d63b047314d759aea3dc476d8cb10ecd35d68048edf1ffa35d45f58bdb1ef23ec475a8c7f16522cac6bf8d871f7e330c6558c2b177230b46148ddd1e2634b477f8b1b200e08e45f38cc71cde398c6c68fb3019226fc51e873f1c1a370471f8e8119be30343438fed16f639c414e8cb91e31401e37f84371afe3c8c7758e6f19463ecc4df8a3d0e7e401c76e4beb9aea3de47d88eb520123b7c5948b2b1ffa35fc6c38fbf198632ac5dc8c2f185237745f58f131a5a31fc77f8b1b1f7a3c8c7fa8eea9f7b08e45f38cc71cde27947f68cdf1c1a36247de8f7512a6403c736880319292fae5ee887f1c4b39bc7128cc69aeb398c5b550099b963ff46c38f791f623ad48048d751cc63ecc0e48beb1b822d4c6078c7f14fa318c6338f451a02387a5f5cedf17d62f9c7378ffd1aea398c7d980c91ef23ec475a8fbf195619742f38e3f18fe34d45ed8d8d1fda3a0462c8d4f1e1935d65f590091aea3ff46bf867b0a3a3f647fc4beb9cc62daa7f0cfbf1fc232aa804cf791f623ad476f8b2b1ffa2ee46ee8e6320123bfc5f58edf1ed23de47d88eb51ffa2f9c7379009165637745dc8eff1afe361c6398edf1ed23de47d88eb51ffa2f9c7379009165637745dc8eff1aea35fc6c381b3026e38fc5f68d8d1d02360c7de81391ca92fae7d981c9019232cc63f4c73963631fc5fe8f75201d2ff66c485c11c1a339464a4d8398ce318c6118c1f18fe29f45f38b1b16b235fc614820d18b232cc7068ce919f233945808fbb1b4a36840138dfb1aa6356c1fe8d990b82360c5fe8c7296f717345bd84ad1c46323a5f6cc2b185a30a45f68beb1ad940267df9008a03339445fd4f699cc62daa659ca7d16b22c6c6598f449eeb30ac6148f749dbf3ff47df8ac517ca3b7c6e58f6920323f7c7df8ac517ca3b7c6e5901916d6075c80b4fdf9f6635fc6c38cc31fbe40645b58ff49fbf3bac7918239198e36347ef8f791f6219747408c191a96) (ReplayFast.packedGroup 6 0x3f1480589ff201237247e18bcf0e0e3ffc5f38bcf1bde30bc6148f0105e6355c7328d890a42361c7518dc296cf29f47e28f791f623ad46f78cc316a62d9c7f18cf920163d125b3cf791f623ad47e28a7d17b630266558df71bde330c7df8f1320163f5a7e2cf791f623ad463f8fc51ef23ec475a8def198629f46048b7316b608344948b671c1a3f946c14b67995637dc5ed8def19862d6c53e8fbf1e263f947a28f4319f613bc5b38f2a9b0733e47a24fef9bde330c7df8f131fca3f5a604cfc51bde330c8048fbf1ef23ec4655820d1cc636347d98e8118122ca469a8bdb1fda3c4c6968fef1ef23ec475a8def1b053fbe7e18bcf1fdd30267bc8fb11b1a3a047df8ac517ca30245ed8fbf158a2f946558df71e262cbc5988bb91822383c7f64c0998123f0a6c1c8891b053f167bc8fb11d6a31fc7e28f791f623ad44858a7d1bde330c5ad8b731f7e2b147f28f431e8a376470e8cfb1a022e946c78f2b18162d9c33f809117ca2ce46b98fc29fcb08544698f2a9f8b3de47d88eb518fe2f6c7e24f199006339471a4c2b985630a478c4db99b7237427e2c7ab1ef23ec46f78cc320123efc6558e631b1a3ecc74088a318223f146088fbf0f562b145948be51fca30247e14fc59e2634b46fb8b2317fa324c5e78fc5056a371465b4c939f862d646be4c099822402460f8c25179e31644518d29181207f465b4b9f9cd234046828b9f17ad3f967df8ac516522f946f78cc319562d647dc8b7d1c1f353c63d4bfd986239bc5fe4f5d982237bc6618b5314fa3efc5628cab165224fc7458f3f16fa340463d4d738a6a39f27d6c65d10862d6c5b98f791f623ad453e890b1e8a3d0c6ec8cfb174a3eb47954b3996b6344c3d58a7d1216397c7a28f431bb22c5c67b8d0516722e943328bcb1ae63d744dd5013842a234c7984b3d985630a44c38f1991123c6264bcf291d4937be5b58ec11cc540661498cc09b8f32ac6968fc71bed2fee5f28fc29e730ad43fc8ef51ca23ce441f8bfa9d37304462c87071d36371c3fc82ff20313f864378e5e9a6f3c4c6964fc79f862d740d98fc69d8b30b46148ec51d8539c67e18b551afb3f1c7e14b9f853e320a7f7c817183a3ab64448dba9fff30747ff80b1035a37147564c4f989e11bc2ac8fee975f306c5d7500d965e2cc48064baf9a962eba5cecb9d173e3a82762cd7d1d8931ee2ea8f5f91123d7a804cf791f62402463d8e7116562cb469b8dcb1d6a398c63f826b1fc2330c60c81d71bde3ecc66f8fe31a96325c7388d371ef23ec46e58eb5167a36347408e6318f63f8466181d71f6639ac63f8def19be352c6948fe31b822d5c60c890b19f62dc47958433179e404c7388c7b1a6e3f846618f791f62372c75a8c7f1cc6075c7d98be7167a36347408e6b19f62dc479589ff201235fc39d8e6510623c02809d013169e383c6c78e7c992f325c1308b1f1c1a36246e08fe5179e14d415a8dc51c46324a735c57507f23caa7f0cb3d1ef23ec47388dcb1b1a3a0475a8c7f14fa398c63d8b5b1fc234346448f4516023ecc0908215182a0f047358baa9fc32cf47bc8fb11ce2372c6c68e8116b63ad463f8a7d1cc631ec7f08fb3201633f46448f431b8233ec0958b711e5539ae6a88e6a96e3035c5b88b6699fb39c47bc8fb11b963ad48058c7f13fe29f459e90091fc6297c67e8cf9197e32247a38f451d022e9c5a38c4f1f5a317a78ec8431d0134de5b58ec11cc52cf663d8b3d1a6e3c746e08f791f62372c75a8c7f14fa09ac7388fdd19be364c5968b2b16be40246868b5318de325c79f8f651602402c130814319d62c7c5e58e0d172e2e247968f3104063d8c1468e831e96346c6d94d379b52330a78ece711fba337c7bc8fb11b963ad463f8b3d1cc631ec60e8c2f18523f8c69a88031f6636241e085d51cfa3c7469b8d39069e36f46458be71f753f767388b3d18f63de47d88fe11bde330c6e58eb51cc631fc7d98a7d20163f747388b3d18f637bc6618f791f62372c75a8fe11cc63ecc8058c7f13fe402452f8efd1afe179c5e78dcd1ff53f766e08b531e8a3d0c67d8cf90256318c6338da51fb93fee5f38f00967b2dac7608e629bdf3efc655816105763fb2738cc7b20123efc5628f791f6232ac7388df71b963ad47318c7f13fe242c1e58def1f662cf46618c1902c20aec7898b7d1a52352c7fd8c6318ce36347408e1f1fa637045ab8bcf0a6a404c73e8b4f1b1e24dc70784331b4a36846fd8d111a2e384a7e9ce1f0cba3f4a649cccf0b9a374270fc57507f23f427e9ce651dfa1aac3778fd09ff731ec7388b3d1b52330a807c09b03360df47f84fc999e618d45f38fc89b5312ec60c8d4b175d2cf66558dcb1cc637bc7d98df720122cf46558df71f7e36a45ed8f12967b2f6c7bc8fb11b963ad463f89ff14fa3efc7898d8d20163a047eb8de11b822cf432e8e649b5339c46e58e631bde3ecc7bc8fb11d6a31fc4ff8c7b201236a48078b531b822f3c5f3900b1b9a3fec780500f9b96398c6f78fb31ef23ec475a8c7f13fe29f4804900f1ef23ec46e58eb518fe29f48058fd6a01f37048058f43167a39941068cbe9ff70bcc2f38e649b531c1c63d4def9b9639c463d8f791f62075c6618def1b522d6c6c68e809b5339c463d8f791f62372c75a8c7f1fc2075c6618def14fa34346318c671b5137be7bc8fb11b96)) (q (ReplayFast.packedGroup 6 0x3bb6733864899b71cfc51e8e811f9638fa6e5cf370c912c160a4829b16092e763308c449dab1c5c76a4d719a4a38c47c28c0d1a9a309c6948661191e1e0c1e48e231baa3a747338e611dde298456e88c51f4a38a479d8d711a8635846ad8bb118f20aac2588649177a2f046f48ecb033e3d42624cdc116aa2c0c7558e3d168239a44298c21184632a47bc8e4b18922fc47b38f6b1df63dbc6fb8c7f19623c4c53e8c3d02a624fc7eb8eb71e7e36346cc8b7f1a02302c64783c91c46398419e8ba91e72359c7408b9d1af531266548e4b168239a47188dc116aa359464d8bb51f023e8c7c28fbf09b2326465a8b191a9e302c3308c8f0f060f247118c491b7a39842568fa51ae23adc1ab8b8d1f6a35fc6e5888919b6321c7764dcb981619846478e9d118a37544a38e23095a1e0c7718dd31e12353c6318e1b1cee3d247614d7b842a3caa761ceed0d4200b47618c85029235ea776cc0b0cc2323c74e88c51c46001c25683c91dde39843c18d4f1a52319c6318c23183e37045d8832903862e847708a9b1eb23d446348ecb073e0bfc7764f1d9e3a3db279ccc591e713f0e0a4829b1dd93b066058661191d3ade6828f649dab0e345d44dff9c86191c7938c391bfd32a66548ed51d6e37dc7b34beb981e353c7854fbf9f0a37f26fccf851bf134b66968f5f1ad63efc6558beb16d63b047314beb97d63f0c7f68dcb1cc63bd46e58e631ebe35ac26c883919863ecc6068d4d18553bd67898df70f8211847d98cc3181a3534615c987185612b477a8c21198134b67af8fbf195634b47af8fbf158a2ca42e28bfa9a5b3c4c6968df70d623f0a80cc5d51cf940265bb8e7a9ebf3d7c5c28b871ee23b6c79587669fef0d147064d2196ee34827afcf5f0a6a2f3c7fb8c192012352c65b8bf7001a3fdc60c9009184233026a2cd4520313d7e7fb8f5f1bde2fac7e1873f1afe3de47d88d8d175e3a025f5cbdb17d537be5ed8f5f1ef23ec475a8ff71bde3efc5628cab17d63f0c7388f791f623ad463f8f5f1ef23ec475a8ff71f7e1eac6c68c0d1b8e3fdc5f58fc3163a30344ff87ab1ef23ec45978d4b1c5e3fdc6a58c0d1f6d38be7408b5d1cd6397c59d8e2f1cc9371e7898dc71d0240347db4e719b822d547388b1b18fe37dc3d58f131f723f3c5be4bfd8aea0fe47984f3982fe1754664500d9a963fda738cbeb1f863efc6558c7f0f5639c47da8f909ebf2f6c7af8e631f653d7e7bc8fb11d6a31fc6f78beb1f863d7c6bf8fbf195630b4614900d1e722fac7e18f5f1ef23ec40d98d8d1d0140366e08309201a2cac5948b2d17fa3c4c76180d119722ee459e8e58a01b3fdc6068fbf158a32ac6fb8f13201a2df46a68b3d095a388c77a8c8f07e638a279ccf5f1fee2a5c79c4f5f97b63d7c7fb8c91181a37046be8f791f623ad463f8beb1f862d547fb8fbf1ef23ec465587ab1216385c7388c4f152e37dc7408f131f6a2d244c38e1d1a963f1a7afce631f653f1e6c78e7c992335f46488f791f623ad463f8beb1f863fdc7df8ac51ef23ec465587ab1216385c6278a971d022d745b98dc71f8e38747898d8f1f722df46068f5e9923398c7d94f5f9a963d7a6becbdb1ef23ec475a8c7f1afa35fc6f78beb1f8636648048fbf1ef23ec46558f391cc636347d98e81036632447898df716562cb458d8bfd1d8a22245dc8fec99233fdc60690091f7e2b146558b29201a32445be4f399afe37bc5f58fc31fee3efc6558f391fee306c5f58fc31f7e2b146558b291cc63ecc8068c7a9e733c4c7318fb31bee2c6c5fe8f39041a34d472c8d4d11123b6279ccc591fee306c8048c2d1852370479c8ec29afb35f46cc8f791f623ad470b8c7e9afb398c7d94e179ef23ec470b8beb1f863fdc8048fbf158a32ac3d58d8d1d022d746be8df71e263ee46068b7d1923324469b8b3c9c2f3fdc60d90091c2e00346a58c749c2f31644518ff71836385c2ea8cc897d73efc6968feb17d534de747800c98f72df46a68c7a9ce33efc5948d371ce13fde7fb8b85170e3dc476d8f2b0ecd3fde7fb8fef1ef23ec475a8def1986349c6e08b5318fe402c53e8f451e8633ec67c812b1fb63caa7fbcbdb1fde2ca47bc8fb11d6a37bc6618d271b822d4c6898fbf1fee3c4c6968e6318fe3ecc53e8b9f1f862c6c6598def1a4e330c7f78f791f623ad47fb8c7f0f563efc5948f131a5a2e7c6498d7f185a30a47e18b1b17fa3b0c6e987a30ff239443748de31b1a40246cc8fe51d8a388474084e3182231647008fa71e9932ce7a28f43196633dc095814317962e5c7954b9f9ef23ec475a8c7f14fa37bc6938cc31b822d4c8048bcf06b22e7c6f78d8d1ef23ec475a8d271b82330c8048d991fca3a6c7404b9f9e8a3d0c5cf812b0c6a367c7954fef9ef23ec475a8d271b82398c63f8d8d14fa3fbc7d98bdb18113fbe6558df717b631fc53e8d271b823efc7bc8fb11e263fbc7ae8e809a4f349c5c28b871ee23b6c79587669a4f349c7e28def19863eb453e8fc51ef23ec475a8def19863efc6558b671fc633e466f8d8d20162f6c7408f451fda2d346a78fb69a4f3de47d88c7f1d692c8e5918b531e8a3d0c67d8cf90256349c6d68f3116f238225b3cb671f7e2b147bc8fb1195637dc5f28d8d1d022f6c7e28def20123efc7898dc91afe26fc2f38fc3179e3ffc7fd4dc99bde330c7bc8fb11d6a) (ReplayFast.packedGroup 6 0x3124290800d05ca027479d8d811b3232046c584cd17d23aa257ecafd0a4238140548aa71d2e361c37a8f031d32347c5cd4cdd9982003456e8e9d17f23b1c0168cdc994b359c54387171d522dfc266884f19493f0e6058661191e388c25683c90f0615a47e1802f190d3d966058dd09c63136479f4f9395e62bdc7558f8b1f12220c6fc4f7b826e143472f4f999a923e6266ccd870dea3c0c68d8ff09fa3009c7e84be197862f827ccc71717c1337e2ce8d871d492c5e6588eb98ece3b6a624cc491e4638cc7754b1196aa3d9c7da8e5f1e262c446fb8eb916aa3d9c72f8fb5162e3c4c3cf8b2b1bed3e8614182f71f4134be26c84611f412ec662c84b11b5539365c28b871c9a3c845b08ebd18a62ec2719cbe71cdd3d6e7ad8d42988f3d9c6238f131bee2cac5968e32988f2cbc5988e329eaf369c7308f569f23044c0478f9098bb3c4c50b8df69aab2fbc5f98d5518ba327a578cadd19ae2bc46238d2f1da92e6e68d8b9a9bfb397431a4fbf9f7e2bfc6fe4be58cc2315a5d8cc391cad321e6438ba117613f2e7e58edc989308e431a8cf318922b144298e6916823aac6628e3898932f9c64d8bb51b8231246128c1f17b62f945958b29165a337c7bc8e6f1f322f9c5f28e6f1892337c5968dc115ee2c7c4418eab19b23bdc5d68efb1ef631fc53e8f931c613e665548c991f7e36d47c48ded17e22fbc6628f6b1f32392c7558f7b19b2302c5e78efb18fe32c453e8c3d1b1a3d947bc8cb1187a363463f890b179e302c7b58bef17e2307c6128c211a96315c6c28f931b721e0c6ea81d716922d140588c9f15ba3db471f8c591dd23cea7b2ce3d1a1a285c5a98b011eca3d147958b7f042a351c7408f9b1ba13ba67408d990f2e3ba27c9cf79196230f46c68c7f12162f3c6078f6b17de2fc460f8c251842352c62b8d851b721e0c6ea8d6b03ae02c464f8add1c1a3db471f8b4f18b23cec06b8e811b323cac5ab84331dd13bde64d8bb51f023efc6fc8ef7196938c671e8d0d142e2d4c5808f451c1a2e4c7954f89847218d46798f811f123aaa6dfc94715ba36fa5f2cbe516063aac64d8c491c622d0473488531f2632dc5e78c0f17ce2f6c7378f79183e30946108bb51b8234a477b8cb51f7e36c46fb8bf11ed63bec7898c7f196229f44858c3d1d16363471e8c571a9636143c18dd51b72075c64f8add01623db45a78c591e7638fc7408d990f2e2d5c774c6d11bb13bde6948535179e303c60f8c25175a21443308ccf15ca005464f8dd518b638440e18ef69f27220c3c58aa9191a3e4c7744cb7968239a47188df91ef62eb46d84dbf9b7e33026dccbcf0a6a36e46674e0b9d9e3b6a6c2c5351a96320a7abcb07175203047ab4df39be624446c24b7d90d63aa2624c2390c6a33cc5ed8ef118922df47058eab198a3e22705cf791b8233645818c21184a307c7058bad17e22fbc7b58efb1ef632c46078bcf187a36346a78dd10f06375464f801515ba316465b8e811eda33446338c631c3e2d5c63f8a7d19120a0c67d8f4316e204ac7954cd19c7a0aec6604e0b9f023e0c5da8c9b165a3e047df8cb510a22f3c6078535199e00546ea8d6f17392df65ed8ef11892326c5da8be516063aac7188b411cd2214c5be8bad1ece32d47058df71e263bec5818c0f1b822f9c6688cb1187a363463f8a7d1ece3aac5a08e6910a63e4c60f8c21179e3dac5f78bf117e614d46698e3d16a624fc6cd8b5118fe29f460f8bcf127e342c79f8f411ad63a4c5728c9f18b237ec7404d9b9b361e0c6a78c83193e35ac33d8c591e3a3d0a5becb031d563e047c18bb5193638c47df8cb510a22f3c6078535199e00546ea8d6f1739300615d8b7d1801390e7218dff16c23e7a65bcbcf06b219ec65b4cd3979e0aec7498b7d97ee35340068cc09bf708544698f2a9b4336840138dfa9c173bfc57a8afb1c153a4e29a8cb69de33bc47498b031d562d04734885316fa2ca46698fed1ecd2df67c58b7d1ecd31266e08b5517b62f9c64d8c4916562ca45968b1b1ef239bc7c28bad198a3d9c7b58eab1b6a33646f68c211df631fc65887ab187a36345928e4b1ef2336477d8cb1187a363463f8a7d0f56319c6108f6b17ea31045f88be71cde2c6c5968b2b1b822d542308e2b1d6e375c5bf8d7f1a9e302c6cd8cdb0792388c7b68e611dde12b419e8889160e2ea40608f4f126e3a141768c9519ca383415f8f2b02563d0c6cc88d318552c9671e8d4d181a3b947158ee91b3617fc6ea8add198238a46b58f6d19b6397a7c2cb2d047218d46798c9b176a3e247558f811f7e3b9464c4c499b822d545ed8be719362f945818c491d56309c6a68c0d1c622d0473488531f0a2eb45f98bef1ece33447b58e6f1842318c6338efb1f2637dc63f8cb11e261eac40e890b187a054c6c68e2b1b361e0c7118dd5095a298456e8cc11c523cec6b58f6d1b32336c7da8b49164a2c6464f8ee918b22c4c58a8c791d021bd449b8ebf1bb238fc0dd85691d423c9426685f51d513e165818eab1c6231246068d4d19362ed46108c251846318c6338f811f1a3e147df8e4b193232d41a08b9d0cc235c43c183c91c4637547848dd31dc6399c7308cd5095a298456e8ed51c523cec7a48ec302fe15a44c98c790dea24dc6af83291782372a615cf391d01379638b838d1daa37946d14dff9d9e3b6c6ff4ef58792)))) (q (q (q (ReplayFast.packedGroup 6 0x38d671a8533164535e67198f930dfe10dc71d8af71cba18d46798e39158a2c346248eeb1e463bc46108c25183e3ca46bc8f7918fe318c6108c9d18fe318c610808f1e3532767218f791e423c446fa8af71dd63c8c6718c49164233ac57a8c0f1b6e38f450b8c9d0a66035478c8c9501de31b42158f831df22da47294db7981e19846a58db69af3307c6128c2118923ca46b58f7918fe318c6108c491e36390c57b8eeb1e46318c7bc8f211e2235ac0eb8e3d0cc20f044288c0f18fe30946108b211af231b477c85d51c220f247118dd51cce0cf400a8649199e12c46038ccd199236640d48c6f16d214cc78c8c94993b2d4c6868b5f160231bc75b8c9d0cfe2e3c7798cef19fd31b65a98f791e423c446fa8b5f164233ac5b98c6d02ee0d5c29990131e5e2d2c78c8321192a198475e8dd9085638444a28e231f3a362a636cb531a1a2c046368c6e9e373de47908f111bea3bac7918ce316be31245908ceb15ee297c78d8e351b5a3cbc29984eb18e635fc25d84451df238fc5b98b5717fa3f52639cc731df236046078be718922f942ea8d4b1c46375419e8e97002a2b7470a8f3b1c7e36642f38efc9b0338f45ff8b2298e73cbc5b98b570cba2ff46398dd89f273e4c7918e331dd531b610a8c9c9b8b00546e28dd51c22070c6364ebd9d6a070c75e4e53802a37543bd8e531196070c7084f939f262ed464d8f891f7e32d46248b0d1842309460f8f2990a2303c5e78d290cc20a2c2ab8e67193e1dec4d18cce9f272bdc7558f791e422f9c7378b411cd22ed464d8f891f7e32d45868c491f26318c63f8fa31c9a3c447948f7918c6393463f8b0d0cf6390c60a8af7057638f47bc8f211e222ed464d8fbf196a31246c08be71cde37826c0cc631846307c6128bcf1a52353c6c087831c4635d464f86f512ea049462d8f5a9e53335c71e8f291a9e3c1a794ce431a9e30546f08f291b013c1e60a8d8101de3ca66ea80151f05335e6108c1919a52ffe1ca85d3193937866bf893f16a612ec2228ef91c7e2dcc6f088430f2e2ffc6ec4f9397ce2bdc7558e6f1ef22d047348bb519363e247df8cb50dfe10dc71d8e5d0c6a33cc71c8ac5161a31247788ce11842318c7d18f8d1c9a392c60a8f9318fe3de46318e4d19ae2c3460a8be71cde3aac6248d6b1e522c3460a8f7918c6393463f8c23184a30846a581d71d9a390c156800d0e823cec6c083c91c46375473380151e0e341c5bf81b717522ef4324853517893ca671e8d0d1d1624fc0bb889d1e52337c7458177127e35ac7bc83c11e61337e66f817b0cc238447118e2d1d523a946b388f916fa368a66fccd7182a337c6a38b7f0b3a3a946c38d750cc2384266fcc15184630847668d81055a388c6ea8015199e2ef45e08bbf1752362c66f8b7e9f27337471e8d0d124a3a2c49f8177113a3ca47c98e8b02ee24fc4928f7901de3cc27c9cf83002a37146ea8ea91f2533766a58cdc9d5339bc6c383691b163e7443580c51d52021c59a4cd78386335a6bacc151c4637546c580151782333a7c9cf931d4a16745bf4f319c863cc46ba4f079cde2f3c6b58c150a6a333c60a8d4b1d9a0ab46b18bbd17822efc1888ba918ae38fc5bf8e2305e6213c2ce8d8b1e0e361c64b4bc597522c1c5e2895f1896362c4c48f4e9d2f361c55c8e969b033b1c5fc8cd7805a3332702c851199d35d62228d7505e638fa74bcea910d6362a6bac1771afe11146ba8e3f06d2031459a4f8390a2373a7c9c1b71a8e3742747c2ad1d1e3c92586cb0d1f263c8c7198eea9f273e4c57b8eab1f123b947c14b0d961a3c8c7198eea961b2ed464d8c991f123efa587cbc3177a0a2a781cdd51b7d37966a48de49f273e4c7918e331dd53cc61ca85d31e613e4e5da8c9b1f123efc64c8af315ee3e4c6fc8eab168239a47d18f03176a326c7c48fbf19322bdc7558f7918c639347c68e4b168239a47d18c7f184630845f38e6f18922c8465a8b5502a60d045878b0d1a9e3a5c5da8c9b1f7e32647c68d4f02a62d546108f7918922c8465a8c131d9a00346608e291ad6390c6408f79176a326c7df8c9915ee3aac6098d4f184200347148e43198232d45f38c491c0a02a466b8d25024a15ec6c04cd79826353c6108bb519363efc65a8cd7171a304c6a781531ef2318c7268e4b17ce39bc5da8c9b1f7e32d46b589e51c8626fc6528afd1bd2231474e8b9c99af33040068add1d3a335c5f08dd09d2f38f4697893f1d2e353c7bc8f210e661e747538eb71e863c445bf90130e2e06dc77c8ba9182e3b341564e979ef6397c7ce8d7f137e06cc7218e9711122fa274bcc631c9a31fc7908bf9199a00b47638f11182e3be2781cbb519363efc64c8af71d562d046128c2117ce39bc7348c49164232d45878b0d1a9e19846058ecd191e00341e48e6705161f245de829b1c7e04dc7818bb519363efc65a866119323e347258af71d5635a46a78c0b1d9a0ab47d28b411cd22f9c3ce8ea71d2e38140548c0b1a9e3b340068f7918c639346118c25184239bc6b48c491ae233047148d6b1c862bf46c04e979c7a34bc5ac8d051d2d3c0e7818c0b1a9e31fc7bc8c631c9a3ad46108f21198235ac7bd8b5d1e223be42588ebc9e0738f46978b591ef53a5e1128f3e97d3388c6c5c4ad1e4a2e84636c02d18d932064df8e5e9d9b3a745fc8ec7005a3b326c0ce6f192a) (ReplayFast.packedGroup 6 0x31fa600ccc3184230040588ffb0cba2dcc58b8eb5187e39ac63f890b1c0e01947938f2b1a3a3de271ccbdb1c7139f673e8bdb1c7139f658b8d731a9e2f3c75a8c7f079630545b58f5f1ad614d473e8dbb190624dc6c389751cfe3a345f38d1b1c26343c66183f319a535ce6a78c151b1e35ca71ccf5f195638e47f64d1d9a3a3dca57bcced15ed36ee60a8f5f1ad636ea80ccd4f182a12ec80c4f9197b634b26fbcf131bed37f65bb8dfc9c7338e47c84f879c723e1a71dce3b1de12f9e5f38fba9fdb38e47f64e819d023ec2789ce391e253dbe71c8f6e9d6b3ad47d84e8d9d1a2e2c6338ff09d1b318c7464c5d9c723d7c62e8caa9a432b846904fc99326357a6fecd1906560f6473d4e739ce612b27fbc7c11fed350e6b08d429d973b2c1224f738dde3dca629cd4f1e2d400e67380111a3624c48014e579aa22fe27bbcc0f0cc238427c1c67b1f052dbe5b78d191eed37e66578df89ef33de47438bb31876395a7d8cf791f622ecc6298e869c772b1471cceb91c72329c21b8e3b1bfa3f2458b8b6a9bfb2d8c6fe8cf2994f2c5c3238be7194d2bee57d8af515522bfc6464b6396c62c245d98e8716ca2eec7318c390c8e391a5ddcb651cc63c9a75cceb919622eea75cceb91775392676d8bbb977639245d94f93976a326c7c94e339abe264c7924d439a4a350a5d9cbb3179e38cc7908f7918ce2c5c61e8d8d165a3bec6318c1f1c1629f47888f6b17de2fc45f98c490a6a35bc60a8d4f1a763e5c64187831d0235ac64f8b5b1fa21c7437a8fcc9c673c847198eeb1e4630847888bb31aca33145f88e3d19960aec6a68cc1001a3a7469d4f1197b63c4473488531e423d9c7f68c471a9634046998bb3182a3c4473488531e423de47b58b2d1ece33147198eeb1e4638f47058a7d1df62c5c61e8bcf1f2e36345954c4797663c447908f79198a312437f8437188e3aac7918eeb194639bc61e8c31186630d46308c651fce382c4ff8a7d1ed630f475a8c1517e237446ea8947002a388c19e84ad07923bbc7488e411b4e1e0c6de8e6910a63c145fa8c41175a2f3c29a8db91d2635ac5ba8d6b179e3dac61e8eb5182a3d9c61381d71f2e3db47408e1f1c9e19747e98b2f1df92dd66638b751a1a405474080b10baa316479c88c31b5606a408e8f251eae3d4c6bb4c479c663bac7918bb3188e30547908bf11ba2375456e8e2314c212b41e48e410f063de47b58b2d198a2fd45f78c4117e62eb46248bcf0a6a36e46aa8c831ad6382c53e8ded1c96308460f8c671df63d5c7cb8c9f162e2dfc38e8c3d1a0e36347408d7b1c7a38a479d8c79126e3abc64280b10e5235da7a9cf531e7a3a22597cf1314be37da623cf111cd2214c6238f20a02b2d6c58090151e89393e6c3811f1c9d2cae7408d7b18bb249462e4d7b96b62c046bd8f449f2f2fbc5f88bf30baa31647cb8e109bdb3d9c6f68db497672f6c5d94e199a0a38625d9cf2117662eb465a8bb7165a3f045958f111cd2214c7bc8f67198a2fbc5f88bf3189230846318c671c663bec7058b2f1dd61eac53e8f231a9e2ca47908f67198a38cc7758f2318ce2c5c61e8d8d18c630846248b1d1ed62fc45aa8d79163a2fc46098c571baa2b746608e291ad63db44df8b109af338f47b78fd11af22c4449b8e3f1afe26fc0d98f151eda3a0471188c3182e0cf43438c7c96532ca45f88bf3175a304c62b83c91cea399c7994b299c7a3dbc5ac8fd10dea24dc6058eae9bdb37b45948ca89d5f3c543c18c1f1dee3abc38e8a8f193d2cee5ae8e1f1cbe2cec6ab4b2f868209245974b2d97b63c4473488531f0d2cae5ed8f111cd2214c7908f671fda220c3c58b2e9e671f2414587371e652cbe7b38b2f1e2637dc5958b2d0f3d2cbe5978b310f3d3c467908cc516823aac7918e331dd5382e7908f791ed6382c61e8c7f1d693c866338bdb1e223c8257bcb7717953c467198eeb1e462f8c5ef8f891f7e32d460f8c2518422bcc6248b811e222bdc7198eeb1e463aac5a08c49161a39745c08e6917c62f7c7c48fbf196a30946108b210f5637d457b8e331dd63c8c7558f8d1ad22f8c5ef8f891f7e32d47258c631846307c6128c2118922c8457a87ab1ad60d046948d4f0cc2302c62287830792388c6ea8e67095a298456e828b1ac62f0414d8e3f026e397c5ac8e3d13ca35c479d8ef7190e049437a8d4318f234f42ea86a1190937d61a08d4f0cc2302c62283c91baa399c56e828b1982358c14d8e3d1c7e34bc5ac81371cbd3c467948df89def307c61289a3031e327a75bcb531d6d30666a78d6916fe30640db82ad1d3a34ea60ccb7f036e3e92669cc1919a533766098cdc9cbb38cc7758f2315ee3aac5798e5d1aca3bda72ecaf71c663bac79186ff086e38ec72e863519e638e45628ef11f122bcc4418df899c7285c7d14fd19fe2343c7a28b011fa139ce7398de89c9b12b425d85d51b16061c6424d7996aa04dc7f04b0d9e423de45868d7918c63932586cbe317be38cc5868cb49e432f8c5ef8e33161a32627c9cfbf19312c367758fbf1e463e226bccd7918922c346108c25183e3ca26bccb0d1af23e4c7bc8f2119c631245908af718c638cc63f8eeb1e223c8c6fa8eab168239a45ff8cd71c7a3e847218d4f1e0d3e8652f8fa097ff3de47908f111bea318c6b582bb0cf638f47218bff14be38d27d0cfa117fe)) (q (ReplayFast.packedGroup 6 0x2f54008852119b13e666118c211a9232847cc4d659c922f8c5ef8f811f7e32d46b28bdb1d821e0c74e8e23027212b470d86511c7b261c6434f239e4638f2590caf11d7237045908ceb15ea2bcc6898bcb16023d1479f8b91143a08945c49011a0223c3a7caceb91a262d6c7ca4e3d9c922bc471e8e3b19362ed46108c25183e2f6c7c48f871f7e3e4c5818cb51d562d047348c191f463a2c8058fd71e513a2e7248af1168239a47458f8b1b1a39e46338c23184a30846b28bb31aba37945bf8c0f1c323e0c5c18f2a981f21446078b370ef6399c1458ab51e4d306660f8c2518423ca47248af11d163e2c6c68e7918ce308c6128c21183235ac1418bb31bca2dfc70c8f8317063caa60ccbdb1bda392c75b8c189f0721446c68c251842303c4698f7d102e3e0c793877b156a12c47764b8395e239245bf8e191b1a39e45d98e8b1f16319c6318c0f1706369410a8da11efa0d1c40b8f831e4e005465c8ba09bcb2144607838d1a9237941568bf7172a34c46e78649102e3cda745ce49168239a460f8c2518423a2c7d18af1168239a46718d0d19c2307c6128c21163e3a1c7944e8b95e23a2c7944e8796a638367068b011e55338e724892519c538f67248e3b19362ed46108c25183e2f6c7c48f871f7e3e4c5818cb51d5638f47438b851c922d04734885117b6363473c8c251842303c7728d6b03ae0aec5d98f7f19c235346a58f3b201e344404c8ea51ace377c33083c91c5a368c7338649189a3c9a743cf291efa36346338c63183e30946108d4b1d0e2d5c4288e79181e34a46db8ddf0cc2075c1e48dd51766399c00a8e1f0c9236445e78c03199e2d3c6bf8dd89a9b352c0068e9d1bbd3b966108db69e6f31344ed8f369c77392471d8c9b176a30845ed8f891f0e3efc6fc8b03196a3aac5a08e691dca35ac6978e3d181a3534660800d1d3a31c45ce4ee59b1a3ebc7248bdb1f0e2c0c7558b411cd23e247c98df91dca39247da8dc116ee36347938f891bf238ec7248af1176a326c7c48fbf196a2ad45ed8f8716063aac6f68e4b1f26363473c8c25184235a46a78c0b1d820f2474e8e611cce00347d287c91c6212c471e8f7d1c522d745d94ee59dca3e8a7dace49176e2bc45da8c9b1f123efc65a8d8d1e4e2ad45ed8f8716063aac5a08e691f2637e458c8ded1c9639e46108e3b1ad23b947d18fb51afe353c6058ec107923a747118e61001a0cf47d28e311c7a38a45d9873f1efa0aac5d84e3b9c922f6c7c48e3b1f26220c6fc4d6395e22d643218fd096bb2edc7438c6318ce387c6128c2116ba2c6439f8e5f1bb2358c2b9828a98ef21645834e819c922f8c5ed8bdf19323fcc7df50199c922f8c5ef8e44999339247c08f8b110637e259bcbcf10a20d646674ba387963ae2743c90b1d712d864ff8eb89dab0b6c75c4af194fa3ae25ecc70b1d712e161358eb8976f1eac75c4d7b8a6a38165e78e049c632d647184c7198e237e26aec96b1ab939266c68e489d6b35ec75a4da19b423ad259dceb510721cfc59d5015a02a3ad27e8cfd11d69336666c8eb49fe33fc475a4f2b9e563ad2805d00b1d69387e70f8eb4a01f403c75a4d8d976e36325c4cbb717112c9e5db8b269bef2f6c6fb4b87976e009c0df8b889d6b3ad45dbcbb7170e2e147954c7198e209241a08bd899032c7441c8c809a8b1c5c1498af11a893b3e7678a7d1d152dfe5bf8bdb1da938367678a7d16a6343450b8e0d17263d1275bcecf14fa3ada718cd05044a38c2767cecf16c23a1a77ecefd166e2e8a6f8cc1714f237c46644d5d8cf62eb27cfcd511f5138e66a58cc698d71e0c6774b999c262e646354dc59c723712726ce391c99337671c8cdc9d9b38e47664f899c723e226c5ce391b1538ee71c8e3a9d0f3e7c7434deb9c7237aa57cce3915f12ece6ae8bb2988738e46214e039c72380a723ce471765348e71c8d229c8b38e47224f7d9efa3a1a755ce391d5538f671c8e3c9d733a1c7678b611f3d2f4e3378f26962f1c1c5d84db593aa3c9a5e6c17f17613fde6078e929dab392c6f64edb83863c9a58dc2ab1e4d36be7e08cb49faf0bdc7eb4faf9f5e2eca5dbc76716c23ad25d6cdf91fe63e1c5d68bb71f8236ba6acc17f1ab12d865d98b611f5f39e47d78f269be337c47084ee789622ad47734c719bf23efc1a0824918e13abe6948c251d5d3f0e57d8fc29e17303c7854ce596363392677cd4f182a3c5a593cb2719dd3c9e7438edb1e4d39e676d864696c738e45b18ca71cf1321e57d8c869f4b2eb47d24f299e52370260ccbad1831350e6958d42976330445d84f7b963a3dea6a4cd491da93a4e5e78e9299cb33947fb4fa998163ea26efcc151bbd38665a98e189a8b30346a24ded9bda2f327f9cff31b69323e6058c8f1d0e270c58b8f26991f323c3c18e9d118a22245e4cbc91da22f4c5de8e391d723912743ce8717672ecc71cce3920323a0463b8f711b19406680c8bdb1a5932f668781bf1979406680c8da919562f6c58b8fed18ba2dac6614c379816351c61b4e399c722c5c7b84e39962e38e47d98f9106b22f3c6058b6b1ebe35ac6168c2918763ab46dd8e930856149c572801503fa2fdc5e88dd31bb63d645ed8d2919563fb460f8c2318ba3b5c6a58cc29c7338e45ed8d2c9c7338e473e8bcf1b82305458b8b6b1d6a35cc600865d16e62d6c4218e1d1216) (ReplayFast.packedGroup 6 0x38dc7938faf1b2a0ca455a89591efa12c47658bcc9a3336347d78ba318aa363473c8bb31a322e645d18f231b1a39e45d98c5518a23c9c55a83291a32329c21b8c6717b6361c49888c10e922f546ce8e271a4a36545438de9118a26d45828e911bc63cd46f94b999732384a6d7c9cd1b5d340e7918ca7086e340c68d8d2b17a92e665cc8dae98a340643c18f659b1a3d944e18f2698ab318c6338ff117a61bd46c68c2317b6308462a8c6318ce3fc437a8c51065238cc2568e231d8131466c68f2698ab40643f581a5092e0d3c2d38e331e4e31546288507160e2c2c7aa8d411bd12f4e6c68bd29dab3b547918bd9194e10dc6908d4f16ee2f546c68e79184240643ba8ce71d722edc5b08bdf17c632d47df90190eea2c746338c63184226fc67285211bee2cec6068f7d1e76366480789311df9339e5d98c131c513b5676a8f2317b2329c21b8d211a9e2ddc5ea8d8d1cf2318c6338aa919ce00441a090031c922f6461089e519b9400e5d98521200633647248c6318ce3fc46948c13126e3e3c75787831c462f1c77b8d8a97b339247918bd9194e34846a78d8d1cf22d8c5ef8be31cbe2d0c6898b5f1a2a33c467a8cc71e562d047c08d651cd23efc7d18cb51cce054c51b8c8117663b446b38717150e2dfc71389dd1d653b4672488891da223146058ecc96ef36345bb8c391e4d2dde7248af117be2f8c5bb8cb51f7e3e0480c8783034a36347938b6318c6319c62989751a4a356c3378d4298a7314c5a68e771ad63f446068cc698a7070c6294b779d72363473c8e4716ee3c9c6338c6315520f646348d8f0cde39ec68c8ff098d331a474e8d8d17f23c9a634c8c505ca254c6348d3f1a4a25d46f48a87180a0bb472d4c699d721d044628d8d1cf2391c55483d91e4e34946338c631846307c6128c2118d2340c6ad90091fe225647be8975065237a438b8bc3177a2a1c7a884b118223b9c45f86489a433c8c7248ca7086e36345ef8be31a422f546b78d4f1e4e25d40e18c6b1db6304c62987831c8a232c7574d219a523ae47248d8d1f5e34846c78ae11e4e319c6318bdf17c62dbc75c8d8d1f5e34846c78bdb1f0e2f7c5f18e5718b23ae476a8e491b1a3ebc6908d8f1e4e39e46338c6317be2f8c6fe8eb91c9205fc6c68faf1a42363c7938bdb1f0e2f7c60f8be3184a1bd4742817f1b1e03747288bb09d0b3a147928a8f065237ac65a8c03183a3f026fecff11bfa400c5d98d4f182e3c5c4448eaf0f06232c7224e579552326480c8fc10f0630746294b6f9efa2dbc7f886f51cae1e0c1e48e9d1c4639147308eef118a1e0425683291f923b8272bcbdb1f0e2f7c5f18e5719dd31ae5ed8f8717be2f8c5548c99203231ac7e04daf95763caa677ccef1b5d350e5ed90190fd606942d38de9161613e442c8f549a5739246928c2317be307c5f18d2b1a862be47584d4392ea34946118c1f1a5628246a18eb11dae069465d81451bd2379c72d4edb97b63e1c6c68bdf17c63b6c75c8e4918c6319c6438e491a9e34a46928c2317be307c5f18d5b1d6231a457c8e9d1d81321e7f88d4f12ea363473c8bdb190e35847938e4706522fe41ec8e9d1c462dbc46281391b163df473b8e4d14f2386a643cd4f1a5234946118c1f18d23a747604edba03232d43c18fc11db633ba72fcb631cbe331c6438e4915e22d646318c671a5e3f446a98d8d17be2f8c6218af1176e3c8c5ac8c6318ce34bc7e886f51aa62e0458e8b630c6a329c21b8aa915e62bd46758d051d2a3e547b08f0f1ef62bdc76e8e8f17ad2bde5788e49176e3c8c5ed8e691fe62d646318c671fa21bd457b8ca7086e3dec7e18edc95ef2c745548d0516c618d46508bd71ccd3e5675c8d8d1cf23e5457b8f7d1ab2391a621d0191c061e0c6218fa91e4d34165788eb915ea2bcc5ac8e311a0a2c047a28b211e563d845c990109a5f392475c8af117022c745ac8bdb1b1a39e45b1863518c6319c5ef8be31ad63dbc69784610a9a136457d8caf1f7e39a45d98f0f196a326444489871ec233ac6478bcb19423fc45bc8bd71a1e2e1c79585e11e8132866118c210e2e35246508ed098873924337875118853a3e2b486f51aa636346118c2102923c9c33780751d1e31da643ce4915e22d8c72f8cc716b22f6c6c68c6718c62f7c5f18c8715e23ae46e08d8d1cf22d8c31a8c6318ce2f7c5f18e691f962bcc57a8ceb161e35ac7b784610a9a13647df8bb316663c3c65a8889130e323c7f88d0f197a2e1c7958e191a2e2f5c5938f9919d23aea587caf11c9237047348b5916c618d46338c6318462f7c5f18c211fa23adc5eb8937161e30da643cff31a5e3efc7e88cb50dea24dc76087831c4612b47938c870652264c6af4c8f97c62f7c7df8cb51b1a3c9c33783291e4a12b47118ec0961f1e0c1e48e451cc235227e5caf116b22d8c31a8d8d18ce318c6118bdf17c630845548c9920323efc24b8f6f1fa23adc6a98bd71e4e1d0c63b4e5f9aca3ae47248bb71e462d045f18bdf1f023efc65a8e6716aa353c7348e811632329c21b8d8d1cf2302c7608ecd0f06388c46284ad1cee2f5471e8bb319ca3e8c0a988391cbe1cfc51e8fcb1ef938f64448e3c99032edc6404e679e463b547348e81194e10dc6c68e7918ce318c6128c211b82302c3308ec10f060f2474e8e67118a0a2c5878c8f17923a7c5d98ce91a4a))) (q (q (ReplayFast.packedGroup 5 0x38327c3cc171e462f6c7c38b630c6a319c6318bdf17c62aa464c8e8120323efc7e08e690f063fb47b78d631f563adc5eb4c0b9efe3fb47348fbf1bf2302c65a8e230cc23f4475b8db51aa22f5c7c783c91cc231dc7934f9f982e3c8c5ed8f871b1a319c6318bdf17c63e7c7248af1182e3c8c5ed8b630c6a319c6318bdf17c62d6457a8bdb1f0e36345ef8c1f17c630944418eff196a34a460586611c223c9a5accf7f1fda39a47df8df9196a2d647118fd11aa23a546568f131c622f5c0db8c0b1b1a3c9c5ed8f2317c62f7c7f68fbf196a34a460f8c251c213e7e5548c9920323efc7e087831fda358c6da8f9f1e4d388e60b8f2317b6118426c8f131959384619481c31c221e0c7118dd51dee12b46428a8f0e3a300a60bcf2316c62f6c6108c171e7638a47248f3b1552305c7918b631826331c7c08f8b110637e2714ce291992331c6a58dbf1baa2fe2664caa91e463322714cd8d1e4d3cee7248c171e462d8c5ef8bdb17c630846f58cb51f7e3e046638d4b182636fa60bce49182e318c6338b6317be2f8c6108c151e7638a40e18d8d1e4d38a660a8d8d1af638444658f269e77406465a87830eea148c7df8f81198e352c79d8e2918f236d478b4d7b9baa005460a8d7a982f36346128c21182e3c9c58d84b113863ea47818f7710a23bd2781cd8d1636305c7918bdb16c630845548cc9198e352c7814fa99c92363458d8f2716c62f7c5f19019196a1e0c7df8fa91c723e025e6c17f179a3b247024f039e063b1a7d5cc0b053e3eac6dacd8d1b693c8e6c68c6318ce3c8c4448d4f17a62bc46cb8f2311123b546e08bdb1f0e2d8c6338c6317be2f8c7b28ff31a26353c7918889184230344f28e291a8a40643ba4d13998e344c5a98fd11cbe35ac6509019196a2b947fb8fc09fe739247b28d4f1e462f7c5f18c211fe63034714800d1d9a348a5e9cff117a62eb479383291c6612b47118ec0975b2f4c6c690190f063ea47934ff395e239246cb8ed51b822d8c31a8bdb18ce318c5ef8be3198e344c5a98fd1197a397c6b58bd71cd23fcc5d68fbf179e2fac65a4f659c92353c7918bdf17c63e047df8f65196a1e0c71184ad1c7932f65788d9718ce318c65e8e191b4a3682791cd4f1c923c8c5db8d8d1cf22ecc65384371daa37046b48bdb1bda392c5b186351846308462a8c51155236bc6878d091d82302c3308dc5079235ec7308d491f4a2f5c6638e6919ba3fcc5d68d6b1f862d5458c8edd147a3f826d7cf231b1a39e45d98c551b5e314465384371a32363c5d18d8d1cf22db46818e4697472e8c6c389310e922f547138d2505da21ac5438e731abd2e8e5d18d8f1b1a) (ReplayFast.packedGroup 3 0x363473c8c6718c614d46e28e93199e35ac5df8c6f1fa23ad46cc900b1b6a3df46f88bb29bd737ac65a8c031f7e31647be9015124a285c6fb4df198b237c26e2ce49184630546c68dc511963c9a791ce4915e2308c5e78c171e462f6c5b1863518ce318c5ef8be31efe3fb47348fbf196a3fc45f18bdf17b63c8c7f68fbf196a308c60a8db51af63e3a7f8cff11f3e2d4c65e8fd117ae35ac6a38f0a9f3f2f8c5ef8bdb1e463fb47df8cb5183e30946108f28984739245788c171e462f6c5b186351b1a319c6318c2317be2f8c6108f9f1b822d4c6058af11f3e37047c38c1716a6338468688831d9e37e46fb8b1f142e)) (q (ReplayFast.packedGroup 1 0x2c5c7288e0295e339245788c171e4634346118bcf18ce318c5ef8c1f17c630946948c151bd6308c60f8c2518423ca45788c23182a305c7918d0d179e) (ReplayFast.packedGroup 0 0x1c92305c6c68bdf17c6308c5788b4d16b63df479387e9179a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000002200080082001000010000000440040000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000002200080082001000010000000440040000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [9,34,58,90,102,106,136,156,169,175,187,201,205,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b45,b51,b53,b68,b78,b84,b87,b93,b100,b102,b117,b121]) rfl
