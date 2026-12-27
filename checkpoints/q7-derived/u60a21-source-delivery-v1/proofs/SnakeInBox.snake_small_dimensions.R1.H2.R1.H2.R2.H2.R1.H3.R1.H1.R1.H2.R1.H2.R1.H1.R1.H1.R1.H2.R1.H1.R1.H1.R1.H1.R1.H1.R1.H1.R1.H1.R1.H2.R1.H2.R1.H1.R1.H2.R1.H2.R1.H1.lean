import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4407687)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 69827243728991) (leaf 443777786579)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 56154801)) (leaf 4358525)) (.fork (leaf 693292364427837485998026178580) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4522393)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 70926621024345) (leaf 1262776220732490710621275799678)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4260159)) (leaf 4325755)) (.fork (leaf 101716972740661) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 140202699579599)) (leaf 4301323)) (.fork (.fork (leaf 4243837) (leaf 137997098901595)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4227369)) (leaf 4399639)) (.fork (leaf 95117218521101) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 881482221023039860632889884708)) (leaf 69827243532351)) (.fork (leaf 58384725) (leaf 4391243))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4358443)) (leaf 1084509830362490931463398277174)) (.fork (leaf 85214231748619) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1143923699357457876775989264462)) (leaf 122606352326811)) (.fork (.fork (leaf 120407060602907) (leaf 123705863938201)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 55630449)) (leaf 851768033450251791294591041608)) (.fork (leaf 4374813) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 95118293082253)) (leaf 4309253)) (.fork (.fork (leaf 57662313) (leaf 112705378295877)) (leaf 4522493))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4571575)) (leaf 136901614280857)) (.fork (leaf 4555177) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 137997233135739)) (leaf 123705863938193)) (.fork (.fork (leaf 21441483431939) (leaf 99517815234611)) (leaf 172))) (.fork (.fork (.fork (leaf 55450203) (leaf 53221707)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 134702859460661)) (leaf 136904298930377)) (.fork (leaf 57105189) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 40132468775) (leaf 121510330736797)) (leaf 46440415236)) (.fork (leaf 68727329169461) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 70926084087873)) (leaf 24740152582149)) (.fork (.fork (leaf 88521357598865) (leaf 66528037642313)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1257824460501553204927940493436)) (leaf 110512261111943)) (.fork (leaf 439213826761) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 70927023743041)) (leaf 55253571)) (.fork (.fork (leaf 647) (leaf 53975463)) (leaf 4342113))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 70927023808609)) (leaf 18144022437905)) (.fork (leaf 46734143692805) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4424137)) (leaf 4456887)) (.fork (.fork (leaf 623) (leaf 633)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4260137) (leaf 4358445)) (leaf 111610833232003)) (.fork (leaf 76425118900227) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 119311441764563)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 68727732084829)) (leaf 136903762026697)) (.fork (leaf 69827243729007) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 118210990497927)) (leaf 139100905971885)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 464584073995)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4374835)) (leaf 4358463)) (.fork (leaf 123709085556881) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 762606125262424593148619816980)) (leaf 443509318355)) (.fork (.fork (leaf 99515801968661) (leaf 140204577906811)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4440523) (leaf 141303956119769)) (leaf 4456865)) (.fork (leaf 593) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53385567)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 461496689413) (leaf 1105924)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 57285435) (leaf 62126769446957)) (leaf 129207851311203)) (.fork (leaf 655) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 911196409186092210183895384112)) (leaf 46843117578)) (.fork (leaf 45636067449) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 53332287234073)) (leaf 4407803)) (.fork (leaf 1129071441495703231432567619656) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 112706183602245)) (leaf 138004481663099)) (.fork (.fork (leaf 17043571204103) (leaf 58039191)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4276485) (leaf 4489633)) (leaf 131407277777123)) (.fork (leaf 1005271995260933923337441165334) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4456951)) (leaf 4440531)) (.fork (.fork (leaf 141304358985951) (leaf 106115288703129)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4587983) (leaf 127005338443943)) (leaf 452368769771)) (.fork (leaf 56908557) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 68725987057749)) (leaf 54494462076)) (.fork (.fork (leaf 453979579121) (leaf 1158785629363652716749034913876)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 58384671)) (leaf 55958169)) (.fork (leaf 121509793800269) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1049828770395719859609753681960)) (leaf 43432789811215)) (.fork (leaf 4522451) (leaf 4358465))) (.fork (.fork (.fork (leaf 58384741) (leaf 58384737)) (leaf 106113677910169)) (.fork (leaf 141302345244833) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 475188568873)) (leaf 35737416605737)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4465183)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 970595771292620742025836265480)) (leaf 138004616012003)) (.fork (leaf 29138736029701) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1030033819615609698665949691936)) (leaf 4260193)) (.fork (.fork (leaf 4530727) (leaf 4276581)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 38790127635) (leaf 123708011454617)) (leaf 54122937)) (.fork (leaf 55530505150469) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4391293)) (leaf 99509627953173)) (.fork (.fork (leaf 62125695672361) (leaf 87421711769627)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 105014032031887)) (leaf 56892171)) (.fork (leaf 70927023611969) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 139103322218709)) (leaf 4292939)) (.fork (leaf 4407767) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 57056031) (leaf 4260209)) (leaf 732911280207620468745741565960)) (.fork (leaf 1267728283084202655529647472768) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4292961)) (leaf 434515632827)) (.fork (.fork (leaf 107211712913411) (leaf 4456841)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 54139323) (leaf 66528037642341)) (leaf 822024830477183337389646970892)) (.fork (leaf 4522497) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4260111)) (leaf 52822711)) (.fork (.fork (leaf 4587981) (leaf 103916265447477)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4571543) (leaf 136904835915945)) (leaf 53332287332425)) (.fork (leaf 4497955) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4292929)) (leaf 4505993)) (.fork (.fork (leaf 53330676293661) (leaf 4292941)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 454113813233)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4538777) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 50064736314)) (leaf 123705863954577)) (.fork (leaf 53008689) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 23641312026627)) (leaf 139104127393965)) (.fork (leaf 635) (leaf 141300197744801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 455858856691)) (leaf 4407759)) (.fork (.fork (leaf 58384665) (leaf 4374849)) (leaf 4522391))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4211019)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588027) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 140203773255855)) (leaf 58006419)) (.fork (.fork (leaf 4292907) (leaf 58384767)) (leaf 4555265))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4522395)) (leaf 4473301)) (.fork (leaf 1223161534459014884902752075886) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 70926620958809)) (leaf 54876693)) (.fork (.fork (leaf 70927023349823) (leaf 931005867666333557036501762104)) (leaf 53002939))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53332287299657)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1030033819615609698666218127392) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 66526963769429)) (leaf 114912724066449)) (.fork (leaf 124805644050563) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 1208304440598833875863278780520)) (leaf 55433817)) (.fork (leaf 80814775779332) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53328528793617)) (leaf 72019286728707)) (.fork (.fork (leaf 135805190037703) (leaf 140204310323383)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 62127843434573)) (leaf 51944013910)) (.fork (leaf 66527500738601) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 931005867666333557035696324664)) (leaf 98)) (.fork (.fork (leaf 100617059377319) (leaf 85218258296859)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4325695) (leaf 445120127705)) (leaf 4555235)) (.fork (leaf 83022322917507) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1138976170883411369896697168012)) (leaf 127008023044231)) (.fork (.fork (leaf 51407077454) (leaf 58384705)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4325753)) (leaf 70927023743073)) (.fork (leaf 110511187435657) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 451026428647)) (leaf 62129454227497)) (.fork (leaf 140204578660475) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4424185) (leaf 1247920940039705221737177874552)) (leaf 970605442699177659059233914888)) (.fork (leaf 871577492225609516479488393248) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 136905775440055)) (leaf 66526426767385)) (.fork (.fork (leaf 4374801) (leaf 53332555702301)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4506029) (leaf 66524279136309)) (leaf 123709622509769)) (.fork (leaf 120406926319643) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 30239321546759)) (leaf 70926620958785)) (.fork (.fork (leaf 99509896388629) (leaf 47832447000599)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 85221748859011)) (leaf 671)) (.fork (leaf 95111849844781) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4555259)) (leaf 4407731)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 51129505521691)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 42145980485) (leaf 130306155323469)) (leaf 131407143362735)) (.fork (leaf 53332287348809) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 40266702889)) (leaf 4325661)) (.fork (leaf 66526426865689) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 53025075)) (leaf 4522465)) (.fork (leaf 106114751783085) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62129722662957)) (leaf 615)) (.fork (.fork (leaf 67626206978075) (leaf 643)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 69827243663455)) (leaf 53330676293649)) (.fork (leaf 57613155) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 16084238292916330507)) (leaf 139103322218701)) (.fork (.fork (leaf 53795217) (leaf 1030033818471898054197563752480)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 1124114240803434059977488121926)) (leaf 112707257376845)) (.fork (leaf 55073325) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 29139004497941)) (leaf 645)) (.fork (.fork (leaf 92918464454791) (leaf 437468783299)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4489723) (leaf 114912724066501)) (leaf 53332689952847)) (.fork (leaf 4260169) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 688339999733990172990103502854)) (leaf 439079592649)) (.fork (leaf 1079557465668652625655670014100) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4391269) (leaf 125908377215173)) (leaf 4227357)) (.fork (leaf 455456154355) (leaf 112705109844037))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53689057392)) (leaf 96217938911367)) (.fork (.fork (leaf 4276601) (leaf 4571583)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42817151055) (leaf 107212249784323)) (leaf 445254361817)) (.fork (leaf 58384693) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 708149458509379421723259224078)) (leaf 136905775440087)) (.fork (.fork (leaf 48051224604) (leaf 4555257)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4538779) (leaf 34636696870927)) (leaf 74225826193411)) (.fork (leaf 138003407855771) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53332555735117)) (leaf 46732801122309)) (.fork (.fork (leaf 106115691372719) (leaf 54499815)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4407727) (leaf 4292891)) (leaf 95111044505643)) (.fork (leaf 53959077) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 57072417)) (leaf 4588001)) (.fork (leaf 1143928535577249675705230868558) (leaf 56498907))) (.fork (.fork (.fork (leaf 44964896879) (leaf 86322064891931)) (leaf 4268551)) (.fork (leaf 56531679) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 48933972287513)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 140202833862871) (leaf 4555261)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 76424849481731)) (leaf 454248047345)) (.fork (leaf 31339638497305) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 478275953455)) (leaf 134705812644067)) (.fork (.fork (leaf 457201197817) (leaf 657)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 105015105904783)) (leaf 123709890928845)) (.fork (leaf 4424129) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4407683)) (leaf 457066963705)) (.fork (.fork (leaf 4571573) (leaf 135805726941411)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4563499) (leaf 103915728511021)) (leaf 101717107974313)) (.fork (leaf 4506031) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 26)) (leaf 639)) (.fork (leaf 117111747322053) (leaf 4374825))) (.fork (.fork (.fork (leaf 4571561) (leaf 97318390292525)) (leaf 106114751766697)) (.fork (leaf 1059748007188411278803332268172) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 945862961526514563876414799934)) (leaf 68726792233005)) (.fork (.fork (leaf 4489697) (leaf 4506057)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 123705863954585)) (leaf 673482905652376172523805573128)) (.fork (leaf 4325697) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517816152117)) (leaf 69823350956063)) (.fork (.fork (leaf 4440475) (leaf 4407779)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4571523) (leaf 577)) (leaf 53331750412365)) (.fork (leaf 4506001) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 42280214599)) (leaf 4587977)) (.fork (.fork (leaf 4210971) (leaf 4260113)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 21442020302851)) (leaf 1109271653573455062324326301760)) (.fork (leaf 16079734143533146123) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 52642485)) (leaf 45631544647683)) (.fork (leaf 56187573) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 88521357615247)) (leaf 58384669)) (.fork (leaf 123709622493385) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 96216999387271)) (leaf 114912724033613)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4440525)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 127008828350631)) (leaf 39035280089091)) (.fork (leaf 136904298930329) (leaf 4538847)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 70925010280481)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 136905641205941) (leaf 138003542139035)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 457335431929)) (leaf 85218258313243)) (.fork (leaf 58384761) (leaf 4456937))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 54712833)) (leaf 29140078370853)) (.fork (.fork (leaf 105014032031895) (leaf 4571567)) (leaf 4309291))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 625)) (leaf 579)) (.fork (leaf 931005867408065628105368862776) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 85222151577731)) (leaf 53332555767885)) (.fork (leaf 911196409186092210184164016208) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4538769) (leaf 5021876)) (leaf 463241732871)) (.fork (leaf 123710025162959) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 42951385169)) (leaf 99517413531813)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 54843921)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 14844950634499)) (leaf 4407799)) (.fork (leaf 70927023825015) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 466060649233)) (leaf 4440573)) (.fork (leaf 1247920940039705221736103870584) (leaf 4440451))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 46734412161093)) (leaf 135805190037671)) (.fork (leaf 4432411) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4374811)) (leaf 137997233119347)) (.fork (.fork (leaf 444985893593) (leaf 7129)) (leaf 4227441))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 673482905652448238364382052364)) (leaf 139105067163771)) (.fork (leaf 99517816021045) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 70926621089889)) (leaf 4522491)) (.fork (leaf 4235779) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4424109) (leaf 4366867)) (leaf 41877512257)) (.fork (leaf 4424161) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 432904823479)) (leaf 114912858284177)) (.fork (.fork (leaf 53017886822) (leaf 4260135)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 52828443) (leaf 443375084243)) (leaf 121510330736837)) (.fork (leaf 127007083520135) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 673482904471784551806394269704)) (leaf 58384717)) (.fork (.fork (leaf 44535388905489) (leaf 70926889590881)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 123709622460577)) (leaf 4596271)) (.fork (leaf 4522457) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53614971)) (leaf 141304358985975)) (.fork (.fork (leaf 4276503) (leaf 836910939368709853920291733522)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709085556937)) (leaf 140204578889919)) (.fork (leaf 631) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 55531042054213)) (leaf 693292364427837485998026178568)) (.fork (leaf 44) (leaf 56711925))) (.fork (.fork (.fork (leaf 4374827) (leaf 137996964618331)) (leaf 31339772813337)) (.fork (leaf 101716973658265) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 70926621139033)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 56548065) (leaf 57629541)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4522401) (leaf 1084509830141125496230477217846)) (leaf 141304224555201)) (.fork (leaf 4456905) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 441898509007)) (leaf 66526426865737)) (.fork (.fork (leaf 575) (leaf 56924943)) (leaf 4235779))) (.fork (.fork (.fork (leaf 53926305) (leaf 649)) (leaf 871577492225609516479488393296)) (.fork (leaf 140204713140347) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 72019286777859)) (leaf 57645927)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 89619258433539)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53328528744465)) (leaf 52231030431771)) (.fork (leaf 58399683) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332690001999)) (leaf 955748349207967563039883952259)) (.fork (leaf 4374789) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4505991)) (leaf 792339655980340863884071403552)) (.fork (leaf 57449295) (leaf 4243755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 27 8 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 85218258280459)) (leaf 4522421)) (.fork (.fork (leaf 57465681) (leaf 4555239)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4522453)) (leaf 436126442177)) (.fork (leaf 88521223381137) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 85214097530899)) (leaf 53332690001951)) (.fork (.fork (leaf 4571529) (leaf 4309327)) (leaf 681))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4342041)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709085196433) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 56695539)) (leaf 70925010313305)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 110512261243017)) (leaf 4489627))) (.fork (.fork (.fork (leaf 58384681) (leaf 4292989)) (leaf 53942691)) (.fork (leaf 18143888236565) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4358523)) (leaf 114912455172233)) (.fork (leaf 14844279480323) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4571585) (leaf 48934106112023)) (leaf 89620063739907)) (.fork (leaf 100615985488007) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 66527500738633)) (leaf 5014110)) (.fork (.fork (leaf 123709085573265) (leaf 29139004465157)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 455724622579) (leaf 119311307448473)) (leaf 985462536780692576485103419406)) (.fork (leaf 137997098901619) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 78624276406403)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 64328477483107) (leaf 841863304062557166928214392852)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4563499)) (leaf 473980461859)) (.fork (leaf 4276533) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 67627683438643)) (leaf 464718308107)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4407695)) (leaf 5021748))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 136903762043093)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 112705378295821)) (leaf 4260161)) (.fork (leaf 443643552467) (leaf 4571545))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4473303)) (leaf 4309293)) (.fork (leaf 86322065793051) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4342021)) (leaf 4227373)) (.fork (.fork (leaf 31339772813353) (leaf 4268551)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 57990033)) (leaf 87421443301511)) (.fork (leaf 641) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 127004935774343)) (leaf 124808194449539)) (.fork (.fork (leaf 4276505) (leaf 871577492225609516479219892256)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 58219437)) (leaf 599)) (.fork (leaf 30238247673863) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 123709622395033)) (leaf 4407703)) (.fork (.fork (leaf 42334217707533) (leaf 70927023824991)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4227393) (leaf 72019286745091)) (leaf 4210959)) (.fork (leaf 68727597867061) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 58384753)) (leaf 1084509830362490931464203714614)) (.fork (leaf 70926889607261) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 122) (leaf 72018481422339)) (leaf 470758843163)) (.fork (leaf 473846227747) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4465183)) (leaf 4538839)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 18144022454287)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 438945358537)) (leaf 461765157637)) (.fork (leaf 4522431) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 57809787)) (leaf 45501833335)) (.fork (.fork (leaf 34636696870935) (leaf 55531042086981)) (leaf 55777923))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4571571)) (leaf 727958917284696619459446849542)) (.fork (leaf 4473315) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 135805324288227)) (leaf 52229017165851)) (.fork (.fork (leaf 4227457) (leaf 56515293)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 435992208065) (leaf 469148033815)) (leaf 30238650343447)) (.fork (leaf 85214097530891) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 109411541508227)) (leaf 120407194820635)) (.fork (leaf 68727060930605) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 112707257475149)) (leaf 4301323)) (.fork (leaf 4243763) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 679)) (leaf 35736342732817)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53762445)) (leaf 4506089))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 53286355050)) (leaf 469282267927)) (.fork (leaf 99509359501333) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 101717107974297)) (leaf 35736342749201)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 585)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4538775)) (leaf 70926889394241)) (.fork (leaf 4424105) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 88520417992841)) (leaf 53778831)) (.fork (.fork (leaf 4358513) (leaf 57432909)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4325757) (leaf 42334217674757)) (leaf 861672762837928402911926845468)) (.fork (leaf 105015642808479) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4588003)) (leaf 106114751766673)) (.fork (leaf 53330676293663) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4506083) (leaf 4440501)) (leaf 87421577486363)) (.fork (leaf 35737953558581) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 1084492905179650891422031331382)) (leaf 53331750395977)) (.fork (.fork (leaf 130303739125805) (leaf 125909316690019)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53598585) (leaf 87421577420827)) (leaf 62128917192777)) (.fork (leaf 1158785629363652716749034520660) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 88521223397525)) (leaf 4555181)) (.fork (leaf 137997233119323) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 56875785)) (leaf 69827243728959)) (.fork (leaf 48934106505241) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 136904298930391)) (leaf 4210987)) (.fork (.fork (leaf 113811198697607) (leaf 127005338427527)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4325659) (leaf 461630923525)) (leaf 250)) (.fork (leaf 473577759523) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 1163730740281207899548793618518)) (leaf 58384685)) (.fork (leaf 58022805) (leaf 133))) (.fork (.fork (.fork (leaf 4424097) (leaf 106115557138605)) (leaf 24740957888517)) (.fork (leaf 792339658304644129070137081888) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 911196409186092210184164016176)) (leaf 103915460059181)) (.fork (.fork (leaf 55614063) (leaf 124806046703747)) (leaf 4391281))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 140204444672215)) (leaf 47833655336967)) (.fork (leaf 53823291506) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53331750363153)) (leaf 95111849811981)) (.fork (.fork (leaf 58203051) (leaf 136904835899561)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 54352341) (leaf 53331750395921)) (leaf 4571537)) (.fork (leaf 88521223397517) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 123708011454623)) (leaf 62129453998121)) (.fork (.fork (leaf 47834058006599) (leaf 141304224768237)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4292893) (leaf 141303956299993)) (leaf 85214231765019)) (.fork (leaf 437334549187) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4473337)) (leaf 4407783)) (.fork (leaf 95115071037453) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800703140339202981928)) (leaf 53582199)) (.fork (leaf 665) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4571553)) (leaf 141304358772929)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 99509896421429)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4538837) (leaf 140202833862863)) (leaf 4342043)) (.fork (leaf 464449839883) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1238016210762704572061983604852)) (leaf 56171187)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4489665)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 827006209981051255601953849414)) (leaf 69823350956087)) (.fork (leaf 4555201) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1158785629216065251710269030484)) (leaf 68725718556749)) (.fork (.fork (leaf 141304224751841) (leaf 1129071441495734758279226654792)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 67627817787491)) (leaf 4571547)) (.fork (leaf 140204578824383) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4374837)) (leaf 906244044492244896076461097006)) (.fork (leaf 141304358969569) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4407791) (leaf 35736342732825)) (leaf 54680061)) (.fork (leaf 4342105) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 460154348287)) (leaf 139103053652125)) (.fork (.fork (leaf 123709622493337) (leaf 66524279119897)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4227425) (leaf 127007486189767)) (leaf 67627683438675)) (.fork (leaf 53332555767837) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 55974555)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 55528894341157) (leaf 473711993635)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 15971647750865510403)) (leaf 4227333)) (.fork (leaf 935920755438411884356153589818) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4456895)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 53205321) (leaf 66528305913909)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4374829) (leaf 43435608825863)) (leaf 134705544077493)) (.fork (leaf 138004481728715) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 124807791796355)) (leaf 4530727)) (.fork (leaf 53332689936415) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 49796268086) (leaf 117110136348821)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4391263) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 48934106505287)) (leaf 54303183)) (.fork (.fork (leaf 136905775554777) (leaf 47380054034)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4243741)) (leaf 114912858317001)) (.fork (leaf 130303739076653) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 51132727140421)) (leaf 4538785)) (.fork (.fork (leaf 127008828317795) (leaf 4473257)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 112706183602251)) (leaf 4440493)) (.fork (leaf 70926084153425) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4489647)) (leaf 129208120270947)) (.fork (.fork (leaf 124802288099427) (leaf 732911281978543932467369508872)) (leaf 4473223))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 16084304263614980227)) (leaf 4456953)) (.fork (leaf 4211023) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4243717)) (leaf 4276521)) (.fork (leaf 136905775308983) (leaf 4227345))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 812149115899509319876720754696)) (leaf 4522389)) (.fork (leaf 4309265) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 136905775325399)) (leaf 55401045)) (.fork (.fork (leaf 53565813) (leaf 693292363247137775041065943048)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4489645)) (leaf 629)) (.fork (leaf 128106594902153) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 48934106603545)) (leaf 98416693764227)) (.fork (.fork (leaf 4522423) (leaf 33538661785629)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 476933612333) (leaf 53332287348821)) (leaf 91819355463811)) (.fork (leaf 48856629288) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4342045)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 118207768879239)) (leaf 4538755))) (.fork (.fork (.fork (leaf 54696447) (leaf 4440571)) (leaf 653)) (.fork (leaf 4227417) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 139105067032699)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 58384695))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 97318389293101)) (leaf 67626341195803)) (.fork (leaf 4424149) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 693292364427837482149534138376)) (leaf 4424169)) (.fork (.fork (leaf 54663675) (leaf 120406926254107)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 97318390276241)) (leaf 140200686117039)) (.fork (leaf 4358441) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 39058595863)) (leaf 87420906365063)) (.fork (.fork (leaf 464852542219) (leaf 4456849)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 99509359386645)) (leaf 140204444672231)) (.fork (leaf 101716973494325) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 92919001391241)) (leaf 4391279)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 140200551833759)) (leaf 4424117))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 851768033450251791294591041560)) (leaf 42336097181701)) (.fork (leaf 136901614297269) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 35736342749209)) (leaf 4407743)) (.fork (leaf 4325729) (leaf 4276553))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1064700371882249584611597336622)) (leaf 72018749874179)) (.fork (leaf 80823433846787) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 54155709)) (leaf 4309361)) (.fork (.fork (leaf 130307497500845) (leaf 69827109511223)) (leaf 56351433))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 118209782145159)) (leaf 4456879)) (.fork (leaf 4432411) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 43891023967)) (leaf 57088803)) (.fork (.fork (leaf 106113677861009) (leaf 109410601984131)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 43756789853) (leaf 44535522664463)) (leaf 56138415)) (.fork (leaf 130) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4309289)) (leaf 4506061)) (.fork (.fork (leaf 469013799703) (leaf 4276569)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 51809779796) (leaf 92919001325703)) (leaf 99513654485013)) (.fork (leaf 62127843385361) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 55237185)) (leaf 4456961)) (.fork (leaf 112707257344069) (leaf 53401953))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 34638307581975)) (leaf 125909315919971)) (.fork (leaf 437603017411) (leaf 114909770817673))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 66524816023605)) (leaf 58186665)) (.fork (.fork (leaf 4292909) (leaf 737863646672391243276268879882)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 470893077275) (leaf 46574649350)) (leaf 58383297)) (.fork (leaf 52212482138) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 47830836387863)) (leaf 4587989)) (.fork (leaf 1049843277800734667185862017064) (leaf 4473289))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 55040553)) (leaf 455590388467)) (.fork (leaf 70926889525345) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 138004750229731)) (leaf 48934106603603)) (.fork (.fork (leaf 4489679) (leaf 53332287348761)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 56367819) (leaf 2163392811492445440261135065858036871672676356)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 136904835670185)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4489725) (leaf 54483429))) (.fork (.fork (.fork (leaf 4440533) (leaf 46173003905)) (leaf 110510650499207)) (.fork (leaf 54532587) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324c39082571977286c65cc5c714a932de4b08418996b2a4457e8af708b6190401c8caa9967328c1ba80c50f721c842e3865714aa2f64658c257192532be30485cb08c62d3c1e58306992727946498abb157a24fc27880810931324e63d88ed0206200c040893f158213c2656cca9194632b42a98a1b0b8e228c0628c8b14aa095c0408c9309e22bc45e982b499271ac42a98a1b0b8e03144518c92995b328c65488a30aa6031457a8afb19570ad45e7865699531ac4651c20f194f21c412b89e5194a329c55e8ac11945329e65382d90f0e21c41a38257146e02045ce84f0994f040c24c88ed18f62aec49f8b95172e13c451b8679068e1e1a652cabf1586328e5388c7b127e328640188ec993f0bec1e58462993b08ac3fa4c9b88b60dd408c87a314ea179c07189bf01f2236264cc45b17b62f5454880390c82325e32b8af10569325620c84f09927195c6458bd914aa13c412b8080992309640334c8d93ba3232647c673191b1e842194c8b99162bc457c82b517a228da645c657179e2f5c15a8af3146d32262248b6b0f61321e5b68b71190b112462d87b099070c1c5b6891b18ba1122640ca0918ff262c63eca7d06c531ee37d85e098f30d9c2bd4c778a8615ea63ac62d0af531ce144857a98e31eb42bd4c6f888615ea636c0410af531ae523857a98d31b442bd4c67847a15ea632c57b0812072a631c57b058a072a630c57b0fda072a62fc57b119e072a62ec57b0afa072a62dc57b0746072a62cc5d90cc1315e10f866098ab1fac378857a98a71fac1ab857a98a31fac43f857a989f1fac294857a989b24743f54c4b8b7a1faa624c2050fd5311e02287ea988b29343f54c438dae1faa620c86b0fd530fe28487ea987b1fdc3f54c3b891a1faa61cc73d0fd530de3f58571090930d63f581bd090930ce3f58659090930c63f582b7090930be3f58477090930b63f580e1090930ae3f58a3b090930a62bd81e301d9309e2bd83b501d930962bd801d01d9308e2bd8a9d01d930863f587f3073d307e3f5848b073d30763f580f5073d306e3f588d7073d30664fd8660982f136c3304c15925e1982609c5cd0cc130463aa8660981f0f943304c0d80a61982605c3cd0cc13026330803f0585301e330833705853016330894d0585300e330823b05853006330877505852ffe330840705852ff633089cd05852fee1cf80ad0fd52fe61cf8a070fd52fde1cf869d0fd52fd61cf82f90fd52fce4b480ec97e309740764bef884203b25f6c08901d92fae4f680ec97d31a040764be78e6203b25f2c38701d92f8e45d80ec97c311c40764bdf81da28bc4664bdd81da0c944664bdb81da13ac4664bd981da24ec4664bd781da176c4664bd581da08844664bd381da0fcc4664bd181da01744664bcf81da29a44664bcd81da1fe41cf4bcb81da123c1cf4bc981da03dc1cf4bc781da23741cf4bc58e3e19825e1c3730cc12f064508660977f0e7c2a880ec977b0e7c0d080ec97770e7c4d280ec97730e7c31f80ec976f04041cf4bb591d60e7a5d9c58f073d2ec600f839e975f2a7c1cf4bad8e5e0e7a5d5c385073d2ea6459839e974f0e7c0a28000974b0e7c49a800097470e7c2e9800097430e7c10c8000973f0e7c3ae8000973b0e7c1f7800097370e7c02b800097330e7c5318000972f0e7c3758000972b0e7c1a88000972713040e54b918252072a5c7c91503952e362dd81ca971708040e54b8987a2072a5c3ca4b03952e1636a81ca97070cf40e54b8193a2072a5bfc2cb03952df63f881ca96f7072c558857a96f3072c3a1857a96ef0e5c0e54b758396270c2bd4b7383960aec2bd4b71839611f42bd4b6f839629042bd4b6d83960ccc2bd4b6b839621842bd4b69839621cc2424b678396145c2424b65839605bc2424b638396259c2424b61885a0b0a5afc09505852d7634682c296b70bac1614b59902a0b0a5abc65509092d56159848496a71f6c2424b51890a177c3f54b4f890a09dc3f54b4d839605044664b4b8396173c4664b49839608544664b47951e0b0a5a2c17705852d0e4b882c29683184c1614b3f84d20b0a59ec79305852cee21482c296730b0c0398660966f0b0c4e78660966b198c1614b3385860b1c3304b318586121c3304b2f858615fc3304b2d8586073c3304b2b85860e943304b29858600243304b27858615d43304b25858603943304b2388ba0b0a590c56311992c7e0d788cc963b26d44664b1b8ca2233258cc2ab11992c5e3e888cc962b11ac4664b1381aa2332588ca2b11992c3e53288cc961b1bb44664b0b86a62332584c8cd0f3203b2583c8cd012603b2582c8cd13ea03b2581c68b11992c06466881301d92bfe466811101d92bf6466859d01d92bee46683c101d92be6466802701d92bde4668a8501d92bd6466836b01d92bce466889301d92bc6466854701d92bbe46684ed00012bb6466814900012bae466893d00012ba616183410cc12b9e0b182c295cb256c1614ae38bf60b0a570c24b05852b7e3bf82c295bb10441614adb800227644664ad9800219b44664ad780020b4c4664ad58a3a0002569c17300012b464b68000959f182c0004acd84c20002565c78f00012b26000890d073d2b1e00085b5073d2b160008863073d2b0e000894b073d2b0600085ef073d2afe0008405073d2af60008071073d2aee00089cb073d) (ReplayFast.packedGroup 6 0x38f614680749c770f2c63f80b69c73187c4bd84a702be1c4c71a828d059a01d271bc5610de538d65248c8f0da538ce3f0885c9c63286c2a984b1130a38be03588d9029e1fec2b984789c5b11e40a7806a9c570ef40ba4e2998be31942248c9f923631f464f85ca9bd737ac13e4e27979a308461381d09c4b26fc711c7a301c6179c53a4e218ad228c2641c213027e320c2314e1f83fa302a70ec3e30b96320c3e24e1b98a20ee270cc65b1c2f28f411786ff086e333270aca71127d384e5a783069c2336a425887a314ea179c07189bf01f21df410385bf0bf212443fd83950ae61f8423c885d029e0ffc03581870c46280417980390e42116c50d813b0b8e322c4b08ca5146e295412b8ddd059d383e0af807512f61134706c901112d382e2b081cc9c1334e40e34e078f0205340934e0584ea380e46c81d70ff623126fdcdfb157624fc24c8cad09621e8c53a85e701c626fc07c88d89c032de42064dff91e22cbc16e4c2b9a7630b4615838d0e6e0c7c514884d0b6e34ac5dc8bbd181532ce6518cb30e4228dc5eb8656975b15e45d682be9bfb2b746b7835f1623060458882729bf731ec4768103195a12c43d18a750bce038c4df80f911b137e66548a369bef286c2a984b11beb1e8c46c8a751be703e42f389bf01c537c65ca84f09bdf171c3dc82b49bdb09f46f5ca750bce038c6f4c9bf1bcf03e446c4dc39b862ada6f2cd91059a24cc69981589bb70e846ed81be9bc72d046b7841b04e532566ad88c8994b2b1464a8ca49bc3346c16d881107f5322e1ba86df07be171c50d87b90e42322a6efc629119137765cd8ba11925376e4d981dc9bb32f0c62c849506622112594ccdf16522b9c5a38b050bda01bc08a821b1012335a6ebc399156d37564158a1c9ba70ef421c4dd193660e9a6e7c5610b0d373638282729b970c8c6e4c82b03fd371e0ff882b0aed371635f8dc3873200526e0cab71b7f0e645534cb7974a2e8451b8ac515f232942788cb70832322c4b087211b7a1b7a65dcaf115e6195c51b8721197536f650d85c69b7704641ba8ca30f72154c39085c70962195c0dc8af9173228dc6498ca994aa095a666c5a9199a240c0d18ca8999b33340dc82571b732e645cf8c929907246c62e8c61190636ac3d88b6b16e236da641c72709720a1c31582fb0796320a6dbc449060e31f46dac2fb079536ce6d587b09b630a1c17d83cb08c60f8c2e58a2312362a5c62e8daf897218ac2244dad840e02f444b89010f3e29ac51885690c12330424f838908e60fd430f84a70e261ecc09982ce9b5729f43844c7d98fa063a63fcc7f015d36a64518ca8994703146514ca79256329a6d3c6fb12fd369605089fe9b471a4c1784da1903612aa6cfc5a503e936761e380349b372a3438c4d9986e2227a6cbc54f033d36564d1863c9b270a443db4d9188aa030a6c7ca150d593636185883c9b17133409a4d8987b201226c3ca510db536161a1886c9b07143c0b24d8192ba17f26bfc2510f0535f620a807a9af703f44724d798b1607826bbc3b1003135d654d872a9ae70dfc4574d718aba06a26b7c9ad0c9535b615187ca991b155c6464d6b834a32326b4c6431919359e14e8c8c9acb1f046464d63991a10c43304d61991a02743304c19983232326afc5a1191935760f88c8c9ab70f0c6464d59806232326abca891919355638a8c8c9aa70dbc6464d51913632326a7c54d191935360cd8c8c9a970b546464c8f991a1ff46474d49991a23846474d47991a077c6474d45991a0ebc6474d43991a2a646474d41991a1ca46474d3f991a0df46474d3d991a22b46474d3b991a1ea43304d39991a10f43304d378df601da69ac9d7191934ce3348c8c9a630b446464d2f8df624a2696c6fb0b8934ae37d84e3073d34a63a78c8e9a4f0f846474d25809e323a691ca57191d34863718c8e9a3f0d2c6474d1d991e00dc1614b47968e323a68dcc8f0e360b0a68cca17191d345e3578c8e9a2b0c346474d13907e323a688c4cf191d343e09b8c8e9a1b24946474d0b8b86323a684c20b191d341e1ed8c8e9a0b32343968c8e9a0732341c08c8e9a0322c46474cff991e157c6464cfd991e06ac6464cfb991e26bc6464cf9991e19346464cf7991e0a946464cf5991e1f346464cf3991a11a46474cf1991e03446464cef991e289c6464ced991e0c6c6464ceb991e29846464ce9991e0a5c1614ce7991e1eec1614b239646323a672cc8f05623232671c475191d338606e8c8e99bf28cc6474cdd8d8a323a66dc329191d336642a8c8e99af1bec0f54cd58d5615242cf879f04e224040af88971266113403a4cd3993604ea668c839059d32066408c7d14fa00f42d982fb060e0a1c0c78709190d32464088c8f168e2d0c6484cb786ea2e945d08b9b19661ee451b85c7158a329436f8cb709e133366548ca30aa6228c50d80c50b8e29546454ccf986a246c36185691982172c2318ccf18fa29f46408c31050e063c65e8709067e321c2398307071216cc24f82a1027e3332667c2fb07962d3c1834ccd8a36080a660c8f518623302665c2910f6e307461088fa999307a46198cc784be080a662cc33198723d4660c96b040532f663e8a7d16e62dbc143818f0e12321265fcca315fe2bf457b8cbf15fa2bdc65982b5179e2f4c65e8656997f28dc5e88bd7056a195c39080c4997b)) (q (ReplayFast.packedGroup 6 0x19c7a5c49b08363a427a4ccc51c3a20d42c98b4f123238ee71d83069e8f2c0479e833f1e8b1df451885bf14d6383605e879f1c1937ce6318af315f22bfc65288d9067e258451886df14d6171c3cf8e911202046444b87a3017a37ca664ccc90ea6246a793c6c307ea187c25387130f66318c56382cf026606e42fc8dfb0efa16fc05e889712021e7c5358a31067e32fc79388d89e872dbc5b98c849e83130c67986a49e1735ec7854f3f8f8a20d279ecaf515f63a4408c87a314ea179c07189bf01f2236279dc04b0a2605ac65283df146d3306304849f0712036c111817f05da00bc31d892110721ecc167871319823ce625385690c3e1b0c1fa4dad946236b42b48959198a37ec0dc4f3782061264476893f157631ea79acb4f1e6736c4798cc9f1b65330e5d38c331d860b3c1c481330f661c4c253861f07ea1b0c2398569067e38a46614e7b9cf63a92797c78b07ed3cb610389591bf606e45d38f15059e3cae2df82489e532d446bd8ce714ee054450588f70e72335c67f88c09e4f1fec1798f258ae638b67168622975f361c5338baf0bad3a461ba8a1b0f721c846554df38b7e29d43be8df29dd33ba47488cc09e47307c60d8c590cea2112790c5f9040e02f444b89010f3e29ac518833f1b6b2dd465e8db5060d3c7e10385f89e3b2e6c6fd81b89e372e9c66482cf13760f5419386ab0dea152404d859e99732f7c5ee8bdb17aa0dd46458cbb12c20ad465287b9197228da78cc06d19ea221278bcc6318be32261438c7d1b563222712c0f91c493c5670c88d89b9b2d144028dcc9e27135c1d64f1197f22fdc5cc8bd3179e1e4413186fd1ada14ca659cca30aa604642588c8b037225845cc8b9f174632946dd8b0719653c3e031869704c53c3656f867b11053c2e4378c949e1312046a389c49e0b360468d8f049e0f20bc332812a9e0b23bc68885e29e0735d40954f01981a35bc36e84f917861a5c6c38ef51b8a06fa734ce6903fd3bfe4ac87f49dfb36947008b5b10693bee143869e9df3065c44589c69def127c6418c2f04053bd660d8c1d04393bce18f8aad18713bc60c38a009ddf360460c83c90ad9390e1cc88c699a30cfc728822302fe0bb4017863b124233443d98ccf1c85327e62d8c610892327c1834eed957a39d2775c3f70f160cb2774cb4f060d3b9e2588da90cad381e7038d4a9dcb24cc699839b0e8e000c1d0831f14520aa44d980f103fe220406b8e35013208746c781911c4d3b8e015866714cd3b867558b6b1b613a360cb8e8c9c53319448d85cb1c52118a72ac4791caa0e3a76fc3bd017d38a66318e2916d62db476ec7b1060e36ac731c3cb050e0bea747c8531d1e26ea714ce631c513b6e4998e389db3349c5594cc7998e07a276ac53f1da93b5e25c843f1dab18ac4468c889da730d448d8c3103d22d3c1838a970406288c768c75304bd3b3e3cf81129d9b0bf40058b769d9723d42b44ec99ad23792763cc5118aa1832762cc1b183a1d7a755cea508c60f8c2e58a2312363aac1834c87850e31f46d58c869d8730cc24f8c8304053b066c88ab29d7f2a5c34f80b69d7b2a5c0654ebb8ac2074a75cc50d0fe93ade66085689c93187c72482ce9d6b36843d34eb38c3e205c1224e5f9cbe246a758c8d90ff615ca757c0b7089231f434f4e1387c6288c54b8e129c430f240344e8d86060162747cc371992246c7478b6b16da3a947468463067e172c7104ead998a15a2747c8531376332429f8b4f1d1e36c419f8e21998a3882746cc6318ca1ec4183891b111a1d4c21f8e8c9d572a5c6308ea989721ec4753c88d087d3a9629f828705f60f2c1834ea39b62182424f83890d8611cc2b4833f11ea3a3c3c64b679b222d9a70cc5891c31385e0e08e169c9f393c0104c819902191a666c27d1999394672882ae9907320c28d4ea1860e20d41e587c4990b14fc6424e879d0e242a718ca23152e0c1a6f5c2070bf212441ca87e110ba0ffc29a8deb1c620bcc3be85c70b7e0b3c6ee8ca9196d3a7e1678e9d8b7e1df274dcd6318b235ac4888de505fe3a661cc85b89d2f220474ac4d7000538f638984e11c792e1e6cd8717170e07ca749cb2515e235b455e8abb089e28fc44c85f50fc53a461e58e5e9d1f317c6328449060e246c31587531d1b12e454b8a229d17225c2264e898a56205a743c7b1111a1eaa5b3cb6316ce0012742c0d71d0705341d04e819a66323404c833b149e39fe6c78e269bd737ac6664e7d87321afa731cb7118be318c63284490f62398c48d4e7b8a7e10fc315888d190d39e625c8c85887e18ac4468c849cef296c12f82029ceb36243b04e73873227ca6d8cdb1060d39c63e288349cdf0bcc3904e6d82be01d4295828d094e1c4a714ce29060d39ae29584a69cd320ac3b54ded8e2638f26fbcccd1bee329c6f687dc9ccf26141c74e65855228b2731cdab0b9618ac23184b90e4d39863a9878c9cbf118c2e54de9999a09f453a85e71bd2038a72ecde7137d396e6b189109bdb32546f6838e992b34e464a4e1d9902191c70e4e59877a0ba272bc2f3029e01ac3114e55829e01ac4c24e53946229aa728caa31c9f0b840b88c83990632041504e4d89aa1f7271cc0bd112e38e44804e4b9b3a18ca724c133094e391e38987b29c8b116c1ba82f31c5f38bc3114e438e260fd4720c61f094d38fe66188bd0085) (q (ReplayFast.packedGroup 6 0x36a450d8657194e2bc43ee86b5056932c608c837508b604ec5ef8cb1173206e45ef8bdd17b62f542588dbb1b52325a658ccb91961330e5d382cf198604cc5b78b730f663ce479a8cc49e733ce43894e1781f2385a7a7cda319fe33cc53c4e279b1e23447134e1d960a086a6d6cb5b0e1a24642c94f2d969a2d245ae856f0a312d9652a86009937230467981d519ae15041714de994161ddc59a4f5f928213dc17e844104da2164115806716262c345814c7f8bd613da7aacc0f181a304459b8c6318c22dec48d8f55173e303463f8f5f11b203e44df80e30bce29d43d18de902320e3c6458c9b12c2329264dcb99173e324c12b8ba3146e29542e38a1b1ebe326c26a8c0f0ee6054c27d8a4518fe2d943fa8c631eb60cfc6088f3b0d8e303459b88d91e5a03e405e89bf112e038c48085e70f3e29d453587a31b5a046470e8721106a3d3c68a87dd125a195c570818b16213d565a78f431eaa0c1c752833f1d1e29ac3cf8901112e02f45cc8f151e5a103c3fa8f1b0ea6288c3e28a97106a12e40f78c8496cb30445d18b9f1732324c79d86c704ae303c6068b371a362d9446c8de901f20e3c4df8b231a1e038c2f38a750f4604646458961194a28dc52a85c71e9a3d2c79e8b7d0bc617a4570888304e62cd45668b1d133e1d9c7498e9096cb318c5cc8f5b067e2e8c5cf8c931e761b1c630891b18b611245b28c7d0ad20bec7a28de9071e343c65e8c63173e2e9c1678ba31be628dc5cc8c9304ae29542e38f4719921e8c53a85e701c6379c4df4cc982323d2c6f4838f164629dc2f483b70c4209cc5668cc8997b20d478a840f1e361d4c3e283cb169e0c1a664cadd0ecd3d7e5cc81531ebe17e45d382cf181e303459b8c6318c21df44ac85bf0fea02f444b89010f3e29ac42989bb11b233243fd857308f2053c0358cbd174e0b3c3be85bf017a225c480879f14d6303c7af89590fea28c42b48cc51c3a20d45b281ef174e0b3c3be85bf017a225c480879f14d628c42b48cc51c3a20d45b28b5b1d860e2423983f50c3e205c59b8c0d181e29146088ba3173e2e646498d9b18fe3cec3638c9d1ebe17e45d382cf0efa16fc05e889712021e7c53588d90ff615cc23c814f00d6188c40f8a9112b21fd468d8c6308b632d4320837500720cfc08c8e13130a0e3c68780670936106c6554c9d9ebe17e446c87fb0ae611e40a7806b12b21fd468d87491196054c64e825717f62fdc7a48da3197e331470e88351a1e3d3a65fc38f199a261453a81190bce322c0718961118a329451b8a550b8e13547a583fb00ce35fc67a8d031a22341c70087dd03ae365c18e8121099602fc18f83fd038a3c246ce85931b1a02a40348927048932f619f8b75197a32fc18382fb02320f2c4c287c5071e20d45918d0f098a29da5b2ccc516f63cd263fcf5f0bf2318c09d88d90ff615cc23c814f00d6188c40f8cb5067e04ec22d837502323d7c2fc8ba7059e303c60688d919361fec3be89590ae616fc3fa8479017a053c44b806b120226141c78d0f166e30340a9879f14d628c42b48cc51c3a3d3c41a4e139ebe2dec5188c9b0ad2256466287f51c3a20d40f78f34993b318448d8f5f0bf22e9c1678b99173e324c5d18c0f181a304459b8c631b4a0b9c7aa8a45073a1d247a486c711b23cec3fd813b0ae6116c64d847906ea1df44ac814f023216fc3fa806b017a346c3118985112e207c1c78901152232d401c8d0f0f3e190419f8067193a29ac5898a310cae15a45e78cc51c260ad470e85cb161e20d42318c7f016e24645b28d1f1df93d565d382cf17322e7c6498ba31e863a3c7aa8c6112362d3c7528c6316f63d5c6628b4f1d553d5e2b4833f1d1e3d1453588590f3e110448084f7112e02f45d382cf0b7e1df45cc88d91e5a37a470c87f5071e103c6878b231e3629dc7ab87529eab29ac363879f1e76240409d8897017a16fc3be8c9a9e872d3c1838ba7059e2e646308f5b1e861df425c85bf152e02f45118897199224044dd879f190f214c5354f578f8a131441a4f499ebe17e46078c0d166e318c0a98a4511963d245228ba7059e303c6068b371eae331470e818b10693d5e2b48f57174e0b3c36183f50c3e129c38987b3026617e46318b9f174637cc51b8b991926095c52a85c7148a054c6078c0d166e236464387fb0ae611e40a7806b1eaa26141c78b23060a29da7aac1191ea93d5e05b8f5714d61e7c4808897017a16fc3be8f589e9323643fd857308f2053c0358f49173232fc7ad81191cce31845d382cf0efa16fc05e889712021e7c5358853137633245118ebf1a1e3d7275fc7f512b2330c5ba8cbd1eba0c1c68b8ebe9e930cfc7a28569169e31846628e1d193e246c41a85cb16b63d227a2cba7059e3d147ac4f5f974e0b3c661813316de2dd43d98c9f0e26331479c4f499e92118a7aecf5d0ad2331470e8f4f10693d765918f57016e0c1453b4f5997322e7c649825717462e9c1678df3146e29542e38c6311b23d645d382cf17323d527adccbf11b23d6671281189eaf318c6308853146226ec19f8cc916ea32f451183070d3e2a5a7aaccbf067e28c4535879f1202225c05e85bf1e5a1df43fa8de91e9a0e3a7a9c79f12013d46591823096cb327c5b18b6514f2321e68b8d13071e1fd44ac8de898ff31fc34f83cb190e0c1a7a7cb23098a29da7a6cd1b1a1e) (ReplayFast.packedGroup 6 0x3db66bb88a89ed735dc1bc4f699b362a2a7b3cd7502553d966ba83009ec7366c0f94f619b36168a7aecd9b07893afe6d1835c9ccf368c3814f599b0e025a755cd8713ed3d5e6c3826e9dfb34144534cbf9b4a0fa27a4cda50ead32ae6cd87169c27366c0194cb59ade09ca64ecd870c31379e6c3879a99932d444604f479ade25f26f9cb07116932f66b7852c9e8b35bc3104c7d9ade0602749cb7b10593d2e6c589a69e9b362c14d4c859b161efa78dcd6f037d3a3e5bd8a809973346c65c4e1d968e38727a8cd7b1ea13b166c38ec49deb361c77a4c959af63252648cd81192138d66c88e349e13368c7844d37978e34da66bcce719ad380668e8e009e33368c78c4f419aea3d026fecb451bf93c2e60a8f0a9d472d3c7514ea19da60fe265bcd87087606ec4fb4cc59646345453b4f2582be25ec4804e5789ae189265ccd8100ce09e42f14caf9a6632ba748cca50b8e2e9c74882f3037132666be883a994335f42654ed59c4a1df446c82070b7e17e476a8ca119321fec12b813b0ae632e423c8e570371377e69c8d7b04aa377a6dfcdbf118d326646c8c990ff63c9440f4ec39d860e2436184730ad20cfc7148cc49c230e643da4ea584ce0b9c65d4b818a0a24043b1879e9be30414085812a9c2b34ac1de884c9583362c08e4f378cf20b6424c8f3715822af470a4f379be23cda778c7e110ba0ffc7784e45805e0bb478bc17f1def088c728ce5101b60e2477b82fb1e2e127c72286089c33386446c4f39871211ca712c8d91c4a32c264bc6f51b57026c668c59f1e2b15243558e9d9d3a103c78a4cc182c237ee6fd8cc11e663342722cf33067d37ee7148cc09d3b011c3be83d51d39331e663877d0b7e2e941674cc7998e2e5c6fd4cc7974606e274ecf1d059d39ee3938e7b097132866ee82ce995332a474e8ca099532e841674ca199422e546fd4ca1973e06e263dcca118f53cf67748f3d0b8d3ba67748ca915922af46444ee9958a3b4c51b4c8994e2324a76acba7059d3c765d38f1c9da73b4c76a80ed12ee0e7a76aced5119a22540764ed58002265c1cf4ed39da63b540008635073d3b56466836d01d93b4e076817d073d36ee6d182bc994b377412b8ba517421b7c52a8961194a28da65dccbb0f8632ec5d38f1d0efa011c35585490b3e026c37a8bd51b760cfc19389bb1da612e476a8749073a291461a891b19120bec7748569146229ac3cf8901112e02f410389590bf21134138869f1862331c3a98c670be20c7c1e78bcf1bba095c5d28ba10fea39145d38f1d040e25643fa8ed3097230d448d8c31198e1d4c6d5862b08922db418383cb0f8a346c6108c1b106a07bc5ad8c971e722e04233815f1d4a38d405b8d9507da344c29c8a1100e939163d88b71060e23641e587fb0f8a15cc23c814f037201ac7228e110c46195c1798cb714aa13547508ba71e3a25643fa889110693a867508d1114421f72750c4ad1a3635dc3b44cad97363cdc6568ba7096206e279dcd9d13f1325e6cb80ff1c02349c0af4cbb97ce32ea76aced5087d393616d8b4107f62c847264cbb99762e9c78e877d008e1aac2a4859f01361bd45ea8dbb067e0c9c61a891b19120bec77488bd008615a45188a6b0f3e240444b80bd040e25642fc827113763b4c34f84b918ce17c418f83cf1bba095c5d28ba1192e2e9c78e820712b217e476984b9087e2f3c6ee8257174a2e846d5888d0c5608e44e484490d6e166c54188d90fea02dc3fd8ea50ae611e46bb80c90d6a053c0dc806b1c8a3844311813b0cae0bcc79d8cb70d8e29544c384d50fba042c66e81f316361a9264bc7b116d626441b4844911b202dc3fa862b0ff63a9429f857309ba272423c8d7701921ad40a781b900d63914311813b05e63cec65b86c714aa261c26a8b8702161f7265dcba71e3a1df402386ab0a92167c04d86f517aa36ec19f8327186a246c64482fb1dd222f40218569146229ac3cf8901112e02f413889bb1da612e46188cc70ea6319c2f8831f079e32ec79c8c970f613ce66d58f390c5611245b68b5b1d413a966108c1b02be34d46b484fe9e7310fc6108c1b1b5622343158749089234747008d051a4e057c69a84fe992f3b4c25c8c35123630c46638753179e2e9c5d28ba116d62dc4224830711b218ac1e5853f0f8a272441a86270372384432b86711aee00ca726c805130e00ca65dcba71e3a1df402386ab0a92167c04d86f517aa36ec19f8327186a246c64482fb1dd222f40218569146229ac3cf8901112e02f413889bb1da612e463385f1063e0f3c5e78c2118362e945d086b710ea1374224815f0c5638d429f8dab1b2a27243d888d90372384432b86711aee2a2a6ddcbcf174e2dbc2248f1d0efa011c35585490b3e026c37a8b7311b21ec46dd8dab137618ac25c8ed29b772f545e98bd110a60c9c535833f0f3e2bf40dc89010cae225c05e8e10995f36446108c1b028635a44334ef7893e3bdc657891a991719ac1ca4f3396ea2dcc5b78f329b5336943cb4ca399460ad26fbcbbb177a183264dcb5119ce33d464d4deb97360b3c2df877d1aea2e640dc8deb1bee257c1c74cb382320dd422d813b196636a41ba845b0276322c4b08b99173e2e8c6dd8b9f1732324c12b8ba315e628dc52a83751976116c2e48e4c9b77324c6528a37056a095c52a86b51c9936a60dc84b10aa6)))) (q (q (ReplayFast.packedGroup 6 0x754664510199d2072466450ff964a0ae451f50fd96f20bfc72d50fb96f202c472d50f996f21a8472d4f2d8f4a2b947964ddb982a35ec6ae8bc31a7235bc36e84f911fe376c15f4ef99a7235ec2888ef89d372de433a8e9aa1ef2f246b98308a1eb2f246b986a8a1e7361460e8194a1e330746c28994a1df367c27350ed964635ec20050eb964635ec3b750e9964635ec53b4de1968636046f050e795b235b42274e75969a39d2872cb491b2e156a871cd7f01452bae6b98aeb11a9438668d8d810ed1437e68d8d8100cd437668d8d8107f5436e5918d7b14ed43665918d7b0bd1435e68d8d810455435668d8d810bc5434e6bc811aa1a335e42d550cf9b0230642b650cd9afe089a70dcd9f1c35432e6cc8c2508ad432669c8d7b119138266bd8e08a18f34e46bd89c6975b35ec69c8baca18b35ec69c82be95df35ec69c85789b13307c6c48c290fa5363e6c78aef1485430e03284f1127e1b7c7dc4d3799ca20ac3bd8d36a18333942fb8d369ddb2d347764cc191b2075c660866b0e81385e46c8e1703ad322e46c8cc1191538ce1c78e3307fe14d2666c38f199a038c2f34e6f837239bc32b4ee79dce06e2778cef1037142fe0dc82f306e942f60dc84b10aa542ee0eb88df118942e615a87dd0c821352653c2b50fba1ee465350b7856a190409d4ebd860e3af441a4e639cc60c1a795c30706f60c526d5c33f0a0a36ac518805e9c9f0cfc0218e4f08e53ce619f849f1e71394e729833e992f325c193833e9d13057c1228ef71d113c560af82451e2a25ec0894cd199a209c40af4e6b82be3bdc7354f179e2e1a3c1224ecf848a3b3c78a4e45859e01d4722899d0265386616787f51e563862723c2cf1c8e04ca85ac65702321c82859c0390cad42c622480b70c5620a2743ce8708913a9e05b87b11d4e20a277dcefb016d394672885dd0a0942be3b185049d1701d47458e9c9da3246c76882029903246c41a8c810b953986730891aa15b246c028808aa15725ac1014c839906080a854c043093e1cca6fdc04311ea22f275ccdfb1d712cd63c585f31669335e3c584a119ad429e3c58a92a14b1e2c20f50a38f16217a680c5eb07663402850c5eb0212335a84fc5eb046942762f58028a13717ac52f50998bd61bba84bc5eb014d42562f5828aa12717ac1214c67829a21946335091829a284c0984c39829a161461c4c0b829a12ec605508f829a1ae2846c14d1569422e26b81db1871422626b812518152b1e26b89e3158d34ae26b87cf1a55421e26b861aa10b135c1a6508389ae1db2840c4d708b141fe26b845ea0fb0e641d58c389a970e6403c8d4aa0f70e6433b8ac6a0f30e640698d2aa0ef0e643f7507581be239c680507381be055c59a4b0381be21f45814e1d81be0c8470e507181be0b8c66b506f81be28e2836c0df0d9941ae06f822496ef27f44698b76a0d327f44a88b349c0327f42808e00a0cf27f412d506593fa1b22831c9fd065d41862c1824d1a952f862c1856717c1417e2c181ad1a5541762c18a34a0b7160c41350598b06066282bc583052541562c189a0a0a7160c52e4e8f877a008c7475051877a17c4633504f877a131c098504d877a1f5c5f0504b877a20045635049877a14f2823c3bd03cd41161de80f0a0870ef43875041877a13ba81fc3bd089540f61de8a72a0771a8c1368b02a0731a8c1bb50378d4624e281ac6a30a9540ce35187e4a0631a8c34c502f8bea006c680502d8bea185c581502b8bea090470050298bea24dc70e50278bea23dc66b50258fba0a5418850238fba116c26a50218fba286c6534f37946e1b1c1ef816a96cb28dc3638b651e6d407e415894f18cd407641580131871406e41589db1a95406641585b71815405e41582ad17c1405641586bd1a55404e4158488a02320ac0d84e9395723a4a807c8691c0140364a98e00a017056c70050098ef23802803c7491c0140160798b76a00716045bb5001866a34027ffc23f16693ff62058b349ff713ec59a4df3929237ca7fcc1471c393fde2728e1c9feb213c70e4ff38baa38727f8c5ed1c393fbe4ba8b029fdb05ec5814feb8a4e2c0a7f4c80b19ad3f9e2cb8cd69fcb01bc66b4fe382aa319a7f0c33918cd3f7e27e8c669fbb02e40984fdb91b630e27ecc66f1a953f5e2098d4a9fab243c6054fd3836a2f827e8c65317c13f3e4dc8be09f9b01fc5634fcb8c9e34aa7e4c8ab14453f1e52d878c9f8b07a44dd4fc3912e02f27e0c49107293efe46f85729f7b04641ba4fbb88b604ea666ca75199931ee2898c7a9f73258463dc41918f5381e6c88e0702b13ca664d8f28998b35ec6624ee39b0e3b8a783cd751e0d3c366b78f0c962335bc5884e219b36388276ccd911db13ede6c880049f6b366c0344d8b9b160bd27d9cd8b09653ec66c588209f5f35d45074fad9b2a0a9a7d5cd770e493ea66ca85209f4f36543074fa59b2a25ba7d1cd9504c93e866b788829f3f35dc2ac4f9d9aee00ea7cdcd7d12453e666be85c09f2f35d44174f959b4614e27c9cd9109fd3e466d187e69f1f36444334f8d9b2205627c5cd9106753e266ba80989b27364c47d4f879b2604327c2cd8707e13e0e6c38a669f03361c10e4f7f9b0e01627becd870bad2b1e56384969ef7368c53c4f7997f603327bbcd7d04a53dd66be81669ee7368c32f4f719b4603a27b7cd771529) (q (ReplayFast.packedGroup 6 0x308460d8e352406455c8a58fc314fe023c7a9914923fe42ba901cd951836308471a8b0517aa32945d38e531ea63f0c10385f91d6238b485f8e911f76408c53f808f1b5647fc6ee8af9174a3cdc8fc8ed11c6238ec77d853f0ee647e47688ae11b9a39c2900d1670216452c8118e53217e3d4c78fce2d1f863c7c7585167999e0fd478e8cd11e4a459c72951ff9ad2301a888c4c9168a3d1a603c3cf1cb2049c8468e99097e35845d28d5918e60bdc4838cbb0c2243f4603911098e735648f38dbb18e6184465d51fda3f230c48558dfaa3f72cfc2238592a3f33c746438c971ea6459a8fbcc21183647d66b58f92a3e715bc7f25111a0c233ac8884ed19f8a30c461a8ed0a3e323bc68890df23df3ebc8f6d09510b147ae1428aeea3d344c47118cc11c0638b42fc8cc32245479e6108c1d1f0d479668a90eca3c72f645eb9014a3c344fc5488aff15fa2bdc89090b317b22f5c5e78c89217237e28efccdd1f2d47765a78c9f0c11476e7998608a3b32cfc5a191c71ca9475e1a4841d1f69475635b859b200d474e6ae8aeea3a3313c72f8c591b6d473e29790cea39b2f4c5e88d2aa243408c8908ca6a397262457751c995ee2bf47378ca2a38f3ae475851c597b641428e1cc5f1f9d449e60581dca3833ef48e08b651b7a408c85a89e7224d470685e8ee720422f3c4f38ca2a37f22440f78f309b1f09544af9023173940ce7458f530d86394c1fa8ed51c8237b27d1cadd15422c427dbcec11f6e3e8c23f834f2066363a7d1cec11f6e11fc7d151bd9cde328a707c58d12860b347c08e35106239fa736d0bd1dce2f3c6514ef79dee076439d8e6c9d3b3a74008856f1c1d335666a8e9ca3770d6c64c5133a17e44ca8d7d1af192946e67188e60a36f3d4c767812d1d1546d67928e8aa36719c47ae51b19a223d9a8d7d04b073546b668790d8a357443c0438de8a3532fdc5cc8a190e8e4324577830f1a593efe6de8fbf1c5a469c5e78e6ea34f42fc6f751a596ba3fea8d1cb611d9944be7de8dbd0936106c89751a18936106c8cfd0b31bdd465e85f9196a33b30348cdcd5d1759466677390bd15e2328a8cbcca7231a40828cacc111aba377a8c9cfbb152242cc57890b6a3232afc561918f94e2430a8c6caf11cdd325e6438c971ea63f0c76a518b923244028c4ca4516c21adc28a900719ea437a8c3c6491c01461672e8ccca30734a4880518195ca45fe6718fe49d871b0c7618f331d5945f65fd8bf7024232828bdc3bf200d3b5e29f8ed6a2f345a48b791771e66394a8bbcc3322eb320c85451739f7a45c672e8e2296cb2e647748b65157e2b0c861516f9bf630cc855516d986e327c72f80251c7545ae7e28c33186e3b428b4cb99190e325c7a98f5b22cf3f0c8ab4f43986630dc5228f43169e325c7e291671c623b428b3ca450a7e41bc6d78efb004a347c8075165986630dc7e291611da1364e4188d92a2c7391c6528cc3227e2a4457b90b9179e452a7e3d16116ea2dcc5b78fc71cc23cac62e8c611d0d45868928b751c61457e89f8a9115fe2bf457b915f22ba2d928afd0bf15fa2bdc899515da04642e45e790b2a2b72d245a58f630e9a3d82899d021194e2f3c7375159969a2d245ae8518a2632bfc57e913122b22bdc5e78ca317ae2bfc85e9131226545665b28ee6a2af081c74f85f922ab38bc8955153994a2d9480e51519ce2398c8a2d1451b6d453e57b8ca3227e2bfc57e90b31bde32945b28e471cde45362fc8e2ea29744fc57e90b32042408c7378ca5227738b4723913aa2932dcc5b791479df63abc8a2cc5b1b6544e625288111c7639c25b2cba32265450e75c8eb11c5a2bf457b8dbd2262388c72e8eff198644a68948e6ea28344fc57f8afd15ee45048a18aff15ee2f5c5e782110b922d9489a8eb9226e37ba8a1c6b5053e42cc6f78b9ca28344fc57e8af7228244fc5488aff15ee2f5c5e7813d21722d928a0d1412042322c57f8afd17a2450c7168eb10bf23ae466180c91de244e45b2514397a22bf485a8e231cba39bc7408cc301923bfa5cecb65173a1b1c36f816a973b2e5c5ce8c92a28342cc653513f9916207c7788e2d227b330c89dc5f91d6144e68599022a26f38bc85f513595fe2bdc6618db90bf23cdc75890b71c5a207c54851339bf236e2898cdbd15fa2bdc7de912fa24e42d2896cd55219144ae57e8af71d2144a685f9127979e37ba6d3cb0115fe3a843b382291b4d44965b98b6f0a7e39e2891d12315fe2bf457b90bf1cde2f645eb8bcf191237bc6fc512395fe2bdc6de8ca322432f4c5e88df919113a0640f8afd21663eec57f8b651e6e36f46dc8e6e9b2336446ba8e809dcb361c6c88ee498f70194278893f146e1b1c14a88430e9631ea726cd811b3639326d3ca7100ca369a775c6031ade2d047828eeb11053ee603284f1127e28dc1ef8fb8a23f0194278893f0d8e012c63d4e8d8a22361c7464de395be378a664cce90f16003c664511d964a1e2c32e8a3ea23733a42f58aa91991446667585eb0eb21b9a72dcb79029a283472d511799d6037c49886e6a22b2c9406f81c3147d444e59289fd138228fa7bcc58313563de2888c3bd08ca3de2887cb250d4611ec51f510d99d217d439c8cc8a21733ac2fa83eb0dcd442659285f50fc628fa883cb79105612f472d4efd90561c8c77e510590561f1c7bc510399d2) (ReplayFast.packedGroup 6 0x32b460e8c2118363f0c6f68f531e4a394c71a89131cca3bd426986dd1efa36746628e552456471a77ac4f91de9493e1038eff1a22437c4088c80a2733adc5a78e5322ce40cc7188f531c6a3f0c48982071cca17e477f8eb11a2249149248d9d198a395447f8efb227214fc52290dea49b47f46188e531ea63f0c1038eff1a22320479acc3523fa397c73d8a45168632e486f81ef1e69492e66783f51e3a30d46108c1b24963adc72f8b4f1c76493492483231b9238d47928fc3040e3bfc5a18c80a49744ac78e8cad183a308460d8e5322ce3d4c71a8fc31226081c73285f91dfe3ac459d8e5509f2492a926ccad186a23fc8ec8c80a4971b747c05249983a306c7c284d31ef9491e60e8c1b0dba23fc7c2524582a631fc919885921bd490e6e58f80a4832b84588523f986a2d14640523d95f62b845a08d1b247a2bec57c8ae11682346c58e8b1f04124374114814b065a4194673910f166a1a4491d523d9e8e1bdc3b28a6d20d6419404f8e4da1be393467889eb235548ee4f58e12a4732d0471692350ee632d291bce85218948d68fc8ed122c24892919c53f0b360da473c5231986a397c73d8773168232d2917d1070aee3dc2916d2291d6e12b45908e130d6e3cd2915d2291d6e272452290dd095a2c8470986b71e6948a675b859b06d23cd2913cba71522322c778522597aa30d473d8e5f1d623adc2fc92239ca638367068206a44347e47688ca515fa44fc8a1916121661dcc7dd921716822b8465a521ba436481a90fce2d217d481e5d38bcf194a36f47378eb11c59486e5a091f91da232945d38eb11c5a42fc8118d1124321dcc37b87651cf6419465c90df1d9a07bc738521995c22c4290ecbd5199e0fd47208bcf1b2a32945d38c351cbe322c73d8ef10ee629145488c73040e3f0c90e8c73040e30d472f8e7b148a2f5466783f5160a36549098e2d238e34446408b431972437c0f78f34a43b408c81290bf2166485c71691c71682487457d8af9242e30d472f8e7b0ee62e945cd91111bda4864640521d8bca48746f6921b1901487660e8c1b1736250c90e8299018e415c73e9206a43b2d045ea8ccf07ea307c60d884518b22b8465d8f47163a132486e8eb31b4a249c7da521b95f62be45d28b9b243337f47dc82091e8948566888fc31ea630d472f8bd5199e0fd47208d95184237b44a19111122638e4172888f215e48545a18c80a42f2e946ee8b9b223f3cdc55f8ac3158a447a90ac5e51cf629143938cb921be36947da820d197636cc62c8efb1aca43e2909c7731c822e9c5d28c211bba2e6c85f8e911f762be457d8f3715c23a4c6f69111122638e49088fb9041232f2908c01123013a4e5708afb15f21dcc65e82090452432e66d91f2a223250c9044c739e3a48362fc920d1dfd301e79285991bd93c565ea8f1d194a2e9c72991671ea63f0c10385f91dfe48348fe810b2046482e85f8eb11c5948365828ca5174e2e9461a8ddd1cbe3ac473d8e2d0ee6291485f8e911f76408c57c8f3716822b847828b1d1e8d48065f18be7160a2f545d38ba5186a37743e186b5019248047998e5f241a482c6188e531ea63f0c10385f91d6238b485f8e911f762be479b8ae11e2a3ccc7298c351cbe39ec3b98d951842306c1dd888f180d3c566d58f151ab22f54799920d241630c47298f531f86081c2fc8eb1160a38b47488ba7217e3eec61a8e5f1cf61dcc6ee8ba515f23cdc6078ae11b2a308460d920f1c6a459c406903318e6359465d8687239e44440064c73979e2e6c6df8cbb0c22316472d90fd21f2266c215871d1c864824639853705ee432c87a8cca9e2b3c547998e53186a397c73d87731b2a308460d842505ca301a78acb4f1c75301e81991671c6a244c888d2090a6e4442905cc351cbe39ec3b98bd5199e2c146ca8ba7174a308460d8ddd13e229fc0478b4f1c76482c71a8d691226301c8578f531f863a2c10392090bf23ac471690bf1d223eec57c8f370a6e2b84888520b986a397c0478e3b1ab2398c53f810b13e239ec5ea8ccf07ea2c146ca8f2519a23f0c74590af040e17e47588e2d1d22303c9058c351cbe39ec6828d651b6e1adc5b0917b1901482e6df8cbb1b66184462c867121fa43e48838e731c86482439b920b18e614dc86784531b423c546408d7f00b63a4a888d1111d9d36fe6078d59120e1a1c6dd8dbf239d483e6078d59097e301c75d8d6519761a1c8e751ffa3fe38d2906cf3317aa32945d39023217e38b475885f9040e3f0c7a98e5318622d3c5d38ca5204642fc7168eb10bf2081c7e18f5319163bc45e790b31522409461a8e5f17aa333c1fa8e411b2a308460d920d1e4a38d448992031bda0d9434290af23fe38ea618cc3122e9480e6ee8ba515f23cdc9019208a41b30d472f8e63174e329481190bf1c5a3ac42fc82071f863d4c6ee8c8b1de22a448128ba5179e42cc57c8f371cf627245ea8ccf07ea39046ca859901de263c47c8ded215e38ec901920901221d149058d65197636dc48391e71b32384c1df8c80a41730d472f8e7b139231cc4838db30ce2384c2a28c80a4073f0c5709202a41339948408c1d18362e6c903cef5240b3df41878d2ea40730d472f8e7b0ee614dc7599111a2223202900cbd5199e0fd47208bcf194a2e9c75b91fd169e48048fc8ed11c622f5466783f51c822f3c6ca8f1d174e))) (q (ReplayFast.packedGroup 6 0x33cc6878d111f8238cc9168fd10422301c85c4cc5840e17e47588e2d234e3f0466c8d1121be2dfc5738ff09dbb30d472f8e6316d636cc5d38c8b1de239ec5228e29199e0fd46ca8ca5174a30845d08c1b1dba33145d38c8b1de22a4466783f51cf629146528ba51742166c86f8cf31a1e34447e08e2d1c663ac42fc8207245a3f44108924f21713316618864509b245548268ef51c5a0f3c1fe8d111d6238d486f85f91b4a081c7da8fc3041a3d4c792888f215d3b7661a8e5f1cf629147148f33194a2e9c7298f531f86081c2fc8eb11c5a42fc8d391550422408c6888cd921be2dfc5738ff0a48f192492f5249986a397c73191bf190144de61892698c8a136477a4fc1994a2e9c85f91550422408a933d20123f23b446528ba71d6e2d3c3618e3107ea39049338eb70d860fd472092011f82308c9348fc11b2e308c9008f1d194a2e9c5f4821117de04f489b8eb723f23b4492b8e531d722d2c6da91611392384c4088e70a26f3d4c7e182070bf23bfc89b8fc3040e17e478e915723f23b445a78e311d6e36546568d11021627c453f808f22ce40cc6d58ccb01221a242158e651b9242349248d9d248e3f0c10385f923f23b447188cad148a3b7466286dd24ba166c1b49146998b307460d84f91f01491e29f8efb1d62491c76e8e55065a2cec8518cc4a4d3453c8aa8e531c5a3d4c7e182070bf23ac2933d1fd0c8a069c26c914f22aa38b464591c71de23bd47588d110bf2081c7e18f531ca6317c631925b1dae29149309058a4cb119c6939006a4c7344465c9261a3f23b445a18e70a0b347e476890591c61497e66c8ae71fe1416686f8cb91b66398c6d781ef1ce143d65b09006a41b336c114521d948a3c5490e90b31bde483486e90e1165a48fe6798ff09dbb32b46108c1b1ad2491c7c78d4524ba47e47688da510220da46dd8e71120e3b7292ed0df16763ac472a4fc19d6e1b0c1fa8e411b2a308460d8fc1040e3f0c7a9925d17b62fa41088bef1ca6458c0858a7f22ce48fc857525d9f82081c7e18f531d6e1b0c1fa8e4123f23b445a78e312402453c7298c5f18c63b5c5d38fc1040e3f0c7a98eb724021b0c1fa8e41229e394c6458ef118c6317c612925723f23b445a78e311b2a32946108c1b173649746f790b321ea2e9c7e082071f863d4c75b92010d860fd4720914f1ca6322c7788ca524ba37bc8598a45169e496c8aa8e2d23f23b445b591e7053e471c2568de11ce143d66d98daf21ea3ae414f8ef5021629fc0478f25215e416477d50f598c6317c35b921ca3cf2e9c7a98eb70d860fd4720914f1ca6322c7788c5f184a47e47688b4f1c6236546528c2118362e6c77a810b14fe023c79290af1d5e416671a84bf079e416472c91e719960bdc87a525d974e3f041038fc31ea63adc90086c307ea39048a78e5319163bc492b91f91da22d3c7188ca524063ae414f8ef519b2493a901ca4518c6317c78a9202a4b7318c62f9259a4a2398a7e0ceb7240217e492b8f531f862e9c2fc8fc11de23adc9008d95194a2e946108ba118363b5492c813d053e3bd408591671c6a2f8425f52598bf22e9c75b8ca524b22fa41088bef244a44da92cced51d6e3c748ab8d9b2402365460e8ba518422e8460d8fcf209a39940fd83cf1f5638d409c91670b3240cc27c8f80a4a349446db5155994a36f45d39254a4af495c5ed91551ca5495e6528dbd174e3ac471692559cde2bc48d352539d5e3bec928cb6b1b653bd654890b920462bc4859524f95ce28947f85203a41a43748708b2d19e628947f8520d9e2a27245228ae7144a3fc47098cff19e62e4c86f8db3165e47546d74c07819e3fc45999006a43b3c544e48a451c2619c45908db321ba43846d78b2f19ea401a78ac59b06d248e66d98daea45720446f08b211c2544de89b9022a44b3c748ab8ed51b2a308460d810b14fe459c6d5923f9c6a493666592219cb20f3a900cbd5160a2f9c900922108c20c4c9268e2d238e48d44e4923f1c5a30d489c8b43190148fe75b91fd247e47e47688fc31ea6394c5a58b491b6a384c4088e70a47f081c2fc8eb0a44348045ea8b051e3a329461a9221144248fc5d38c8b1de22f3c5ea8c35217e38b48e390b315fa3ac491285f9040e3f0c7a98e531d6e30c49158b43190148fe7dd9217247e2c148fc8ed1168248e45709230a4732d3c8fe8e3115c248e4748923d24661dcc65a523f9dfe471c8a182071c5a3f0c7488f531ca63adc72f8e7b0ee648fc9205221a4022f3c910920117ca2f9c5ea8f1d174e3c5490e8eb7169e394c7a98fc3040e17e477f921b242e482c7dd4f15a4022f5466783f517ce2f3c6ca8f1d1842306c7b681230b62372471a8f151d6e30c4603810b13e238e4103920c980f2e9c6458ef115222f5466783f51c822f3c6ca8ca52046409485f90b31c5a3ac42fc82071f86480c603522d9f8639046ca8c21183639f474c8e351e4a166447c8ded248e38ea89ccbd51e663ac42fc82071f863d4c7298c31245248d45228ba719163bc45e78ca521be3444811922b2165493678e8ca5174e30d489590bf1d22408c926912b199e0fd47208d951e3a30d408589f1011e44e492590331bda3adc1038e5f1dfe39ec6889229148a272491690e0a27347e47688f1d195a308460d91391e3a30d472f8e7b148a493c61a8e5f1cf6054c66783f51c82) (q (ReplayFast.packedGroup 6 0x43547d1927f99e63f9290cc77315c23e8493b8fa32301499e5228773168232945d390bf1d22408c7828b1d15c23e82900d20124ce486493f9287191649fc5789279174e3eec85f90b31c5a2f6c7588ccf0bf20fd41038e411f863d4c6628c35169e49e493f8af11f7642cc5ed8af71f863d4c7298eb71cbe333c1fa8bef17d22a446ca924d1f863d4c5a7927924fe2bc47dd90b317b6333c1fa91f91da238c45d390bf1c5a49b45f78be9152236546108c1b125a409440683bb1e4a42bc66586891b924a02926cc3113e216641b28685204a3c948578e3b249a32ba662cded198a499c5a7927924fe2bc47dd90b317b647e47688e31174e42fc716926d0472333c5f78be9152248646ca892d204a33646888faf13a642bc6659111012133169009267169e49e493f8af11f7642cc5ed8af71ca63adc6678bef17d22e9c85f8a91243236046ca8c3124de3e7c812890914fe39cc6625287a3f23b445a78e31194a2e9c61a921716822b7c91687730eca29b473d926d20ca397c71690bf22aa4a14811892d23fa48cc86f8cf3144a40a2942d06515ee3364688902921be32e45bf8b76a4df30d472f91f91da238c4716926d148a49bc6488c80a4df340c6898d0f1c7638cc47f8c0d14a649ba941d1bf21bd4a0671a8d9724bd49fe900921924ce2d3c93c91f91da238c46528ba7234e38b49368773152242dc6df9216a4fb3e246478f70a4f73ccc7148e529b7f2d045708cb4a4f32e9c6458ef0a44b3f0c7298f52a43348649128e2d24e7081c2fc8eb0a43347e47689201169e38c49128e2d24da27246ca8ca51f863d4c90c92251c5a471c93391f91da22d3c7188e2d24da3f0c93992171d6e1dcc61a9279245a2d146405279a4ce47e47689201169e38c4716926d1f8649cc90b8ba71d6e322c7788a911c5230d472f8773194a37bc93a8c311b7e49e290cc6c324ae48641fa8eb916962bdc5a48f33227e3904548914f17da2fa45f785c9108e42e48fe8a7f011e384c85791491b4a332c6ac87951d76303c86752199f863d4c8fc8ed12402499c5a78e31244a38b49368ca5174e394c5ed925b19163bc45489219174e322c77891f91da2499c5a78e311c5a49b43b98af121663eec90b922d168a39c290ccdef216e42cc90b877323f23b4490c8b451ce136fe2e48dbf217235640478e3aa4f32e9c6458ef1186a42cc9208b45190136fe5d38c8b1de22a4466783f51ea636546528c2118362fb45f48bef0b9242e40858a7f011e3c948578e3b199635a43ca86891d76372471a8dbf18da303c8674dbf986a36fc80f527795b22e945cd8af904123ee293acba719163bc461a8847216649045a28c80a4e72e9c9008b4f1d6e322c7788a911c52333c1fa8c351cbe3d4c6ca8c2118363eec85b8af121662fb45f48bef0b92211c8128c31021629fc0478f25215e38ec6658d591ad2303c6df87950d123aec6e4901f219e31b471a52718a8a0efc47e9146a26f47e47688dcd1ce149be60e8c1b246e3e127a2cf45165a32f2936d1f91da230d473d91611cbe3ac475b85f9040e3f0c7a98e53180f317c6318ed6a44b47e4768920124ce3c746528ba7186a44ac85f91a722aa3eec5ed8be917de485c56f9225240245545ed8ccf07ea499c5d390bf1f76485c5f78be9194a469c8958b4f1b2a3c746568c351842306c3b9922d165e2cf45a28c07249e289467f8ce519c2336481185c9238e3ae477f8e55040e3f0c7a98f2524ae3adc72f926d195e38d471d867510f2401c6db52259cf6397c75b8e531ea63f0c1038eff0b92211c81191fd19b248946cb902914da48b45a28e70a4db3f0c7a98d5b07ea39046ca84bf079e38dc72c8f891996294c9364c07986a301c6408eb6980f2f6c78e8c351ca63d4c7e182071dfe211c64091fca45b2b7c65a5267969e2e9c9338c351cbe322c7788e29199e0fd47999201194a398c9168c9f1b6e36cc6038e2d1d6217e41038fc31ea6394c93792671e6638a461a8e5f240248b47318c9f1b66301c7168eb10bf2081c7e18f531ca62e9c6458ef1194a49ac89b92671e6638a461a8e5f240248b46db8e63193e36cc6038e2d1d6217e41038fc31ea6394c9148ccf07ea39ec4e48a4520fe3c940778e13172643745a18c80a4df471c09e829f034e3bd4618810b20fe3c92791cb5d093941fe5e18fc31ea6333c1fa8e411b2a2e946108ba1183619d471a8913097e0f3c83f8be11cb23c8c5f48bef09f2332c936cded06ca42ba935cc351cbe398c64f8db31cf629146888cb9168632026eccba51742307c60d84d91bb241fc7e74c07986a397c73d8a45194a2e9c8d391551f82136409e8c071a2232e45a18c80980f336478e8eb91dfe081c7e18f5324ae493c618522d986a499c72f8e631cf638a4799920116d636cc76e8c81245a2d6c7168f1d194a2e9c8d3915509b204f475c8eff040e3f0c7a992571862033c692917aa45b2e9c6458ef1199e0fd46ca8ca5174a2e8475891c70bf204f414f81a7040e3f4c77a8fc3211a3d4c7298c31021629fc0478f25215e38ec6b489071ab21a1c6dd4cc5999642ba76ecc351dba2d0c6404edd986a397c73d8a451dba365c92490df19ea2d848034edd986a397c73d8a451c523ccc6528ba71dba0e4c6628ba719163bc45488e7b148a333c1fa8ca5174a2e847e18f531ca630c42cd90df19ea) (ReplayFast.packedGroup 6 0x49e45488c2118363f0c7a98ea51c52333c1fa8e41186a397c73d8153191648545828af115e648046c68d9524f230745d28ba118363774496915521663f3c7dd8e651e6e2d049468ded1f023df45298d9d24993a9691390b317d22fbc7528beb17de2fa47e18f531d6e38a466783f5240236346ca92791522307460f92811d6e38a466783f52402365490c5281a42e40941dd90af1996024472b8fb103f23aca752cded2412244c0488ccb215e3a9490b9025111e4a047924f01840e17e47588e2d217e455449692269d4b3adc7148ccf07ea48046ca9218a0af307460d8b9b20ad489e61a8e5f1cf629147318af3194a2e946ee8fbb20463cdc66c8d1116822b7c7f890df19722dfc798524da49a38ca946cc3506be320290ad20124f22a446529215216e4a345a792271d4a3adc36183f51c823c0493991429e03480490a9279152242dc9468ca5174e469c7168b4f244e3a94780921524f22a4485b928d169e489c0d38eb920b13c068fe8f011d4a3adc8fc8ed1169e394c92d86271ce13c067a98fc3040e17e47585273827a453a752cca5174e469c7168c351e6638a475891c70bf232040d382071f863d4c72986271861489e93c8a91242a42dc9468ca5174e469c716920123f23b4478e8e3124da29149138eb70d860fd47208ea524e6455c8a7821109b2322c85c91fd1a22042c0478979033a437c8b391491bda2cec71985d11e0149ce75292271d6e32945d39215234e38b47298f531f86081c2fc8eb0a0b348546528ba7234e3ac47164ea5a44e47e4768920124b63a9493c8ca5242a496c6318c5f174e469c71691f91da238c49368a45152242dc94686452172344493090589d4b47f43138e70a44f49e45489215216e4a346528ba7234e38b49008d8d1b2a30745d28ba118363ccc7148eb11dba333c2fc926b07ea081c85c8e411f86191409c82111ea63f3c7298e6518623e044bc8deca42b2f5478e8ca5242a3adc91392151d6e2f9c5e78bd524023a94230831323fa25e40ce9273199e0fd472091f91da22e9c6da916122962914688926121bd49ce72990331ea649ca913d227251a032477f9143244549ce0ce8fc3040e17e49398e7b148a3ac4716924aa4e747e476886271ce148565ea92011e3a30d47999215186a2f549008ca5174e3a94230831324e6081c2fc8eb11c5a42fc8118d11252630d43138c80a5273cd46405215a44e4a3423080c91dfe081c7e18f531ca630c43138c80a4e73ccc7e18f531ca630c461a86271901492e6c08d95194a2e9c85f90231a22042c047924b21bd489e5d38fbb217e38b46ca8c3517aa2f3c5f38be3244e322c8e38ef10f861ad4859902515fa3ac42fc82071f863d4c7298eb7169e30c472f810b14fe023c8ff8e3aa51b32945d392011d4a485c94691a71c5a49cc90a8eb7251a36547e18f5324ae3ae4948898723f94a467e18f530d860fd47208d8d108e26a41e4914f1ca6308c6128fb50bca48241419032a42b32945d3928d234e38b47998e291d62471c2fc82071f863d4c729928f130e30c2947cccf07ea39046c68d95174a2e8442389a91f9e48241418deca51b46fc78e928d1d6e2f546528fc31ea6394c8a187c3130e47f2946c2071dfe1f0c4c391fca0af0a6482b80c6a3ff2f5466783f51842306c7a98f2523fe42ba8dfcc3503163202752cb4f24f22a4475290b717aa49e47dd8bcf21662bf45d390bf1c5a3ac42fc82071f863d4c7298eb7186a46fc5a18c80a37f30d45ea92791f762f3c8598afd174e42fc7168eb10bf2081c7e18f531ca63adc72f8e63246a291490091bf1862067406090dd21be16542568cf5200e3cc2752cca5174e3a948d3928d23f23b447188ca5174e3a948d38e2d24da37bc90b928f242a36549009289242d4a3e93c8cc521654a3610385f91d6238b28dfcc3517aa49e47dd8bcf21662bf45d390bf1c5a3ac42fc82071f863d4c7298eb71cbe398c91a8a45152228848128d1121be46fc640528b83de48e2944cbeb17de3f0c75b86c307ea39046c68c1d183e306c5cd8283130e047c6f6928923f948568fc8ed11c6232945d38ea5234e38b49368def242e458c7148f33194a2e9c8d38e2d1d6217e41038fc31ea6394c66783f52402365490ccbeb17de3f0c7208d8d183a307c60d8b9b0506261c08f8ded18624a267599205925a3ec40c4827f20af415c73e92051f01458e90b9279198a42ca752d21723f23b447188f1d1d4a3f0c7a98bd5199e0fd47208be7242e2d048fc8ed1240236346ca8c211836458c90b92011d6e4a2461a8e5f1cf63f0c5ea8ccf07ea39045f38bcf242e2d0493c92011b1a36546528c211836288490c82832429486681190b3050637b490489131c6a48647925289930e30c28b1d27b1ca644ac8b08e2d148a3ac42fc91631f863d4c93d92011442261c8fe5163a2c6344486f8da5033a47f41418ded2412244c2f28e351f6a459c44790af07ba047c7594ea5840e455c2fc8ea5240230d475b8e5f1d6239ec71692671442261c6184ea59d4a30d472f8eb11cf638b46628e909d4b3ac47168ba7217e3a445ea8e5317ce485c9008d8d1b2a32946108c1b0506261c08f8cc5206647f4767853f1442408c90489130bca38d466882e5111e3bec7528daaa2233954926cd0f21b53a9675283dd1f693316522877316822b847d08b1d24ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c75b8c351cbe39ec5228b4f1cc6485493c8a91174e24b46579227217e38b475885f9040e38f48129287242e2d049308e3b1d6e38a466783f51c824862657d163179e3adc7148ccf07ea390461a8e5f1cf629143b98b4f1cc649e45488ca5174e469c85b8e2d242e3ac45a085f924c2081c71d92191b7d38f675b8c351cbe39ec11c8cd92361486690c82831c79458e75b8e29199e0fd461a8e5f1cf629145a78e6324f232946de8ba7174a2e848b18af1160a42cc737904d1f76489c71683cf242e3ac45a08adf0bf249841038e3b1f8632bc7928ce10f923fc28b1d163186230d475b921520fe189c640507f986248a461a8eb71cbe39ec4e48b4f1cc649e46558f6920fe485c7dd90b30ce2499e6d986b7193d41fe9148c351d6e397c73d8a45169e398c5a090dd172636cc8c48c9ea2c73adc61a8e5f1cf649e45488ca522c63adc7148ccf07ea390461a8e5f1cf6485493c8a9117ce2f94510907f1c5a3ac42fc82071f86499c61092011d6d308690b90251842498c6f687a5190130860f28aa11b1a3adc7148ccf07ea390461a8e5f1cf60b045a78c21183e306c9048c350f4a3202904cded2412415c48988451c72316466e8ed91b6d499e61a8eb71cbe39ec5228773169e398c93c8a9124ce40946889282a2c737bc85b9162a40330d40c58c80a4c73d4c61a8eb71cbe39ec52282391c52333c1fa8b4f1cc649e454884e10a4a0fb471d90af1e4a344c9308b41242e3eec81290b3117e33747b252619a2632e486f8db3004a327a941cc8116864a0a933d21716822b8465a507f974e42fc933907ea42b3c7490a8af724c2498c9008e0d169e46fc9319261242a2c1494751bfa3f23b447189215160a4554716926d237e48049319261242a2c1457b9279194a3f0c7a992571ca649ec75c8c2323fa0a7c8f392471de946fe10385f91d6138365ed813d1c1948069319261242a2c149008c351d6e4a3c618862719014a3e0d384d9238e38b48aa5263969e485457b920124c64a3c8df8e2d24d638b45788af324f22e946ee90b31f763cdc78082070bf23ac28dfd28f24c6498490a8b0515ee48046c68d951e3a32945d390bf22aa3eec5ed8be917de394c7a98fc3040e3bfc2e49023237e47f44bc8a7f206636ac9048091199549ae5ed92919ca63ac476ecf531dba17e2780cfc31ea649ec4c391fca37f2bcc6ee8ba5237e3cda947d26323f23b447189261242a2c145788af315ee48046c68d9524f23c746528ba51842306c6ee928f22aa42cc7168fbb24da3cdc56f8f011f864a447a98eb924ad3c061038ed51dfe394c4d48ef519b23fc46cb8283206648244898e350f923342947cbdb108e38367298e0d1dfd3b767e18206a4c7498490a8af115e648046c68d9524f22a445d28c351842306c6ee8eb71c52397c6678e7b07ea39049318eb71c52498490a8b0515e2480493c8edd1c5a3ac48e385f9108e081c859928f20fd3b7675b8e29199e0fd49309215160a2bcc9008d951e3a2e9c5d28ddd217e45547dd88471e6e3bfc90c8206a4c730c44bc80c124c638b475891c70bf2081c7e18ded1ea63b745f48bef0b9248244898091199642bc385898f14fe38ec79290251ad23cdc7c78adf19ca3fc276ed279174a37748598fbb130e3cda931d201242a2bcc5d38ba51bba42fc7dd89871e6d41fe7dd9216a4c32d3c93082070bf2485457b907f1daa394c90092631dba47f47808b051b1a16b4767926b1d6238b2935cd95183a307c8aa8fc117d22fbc5f58a7f1f6236ac13f8e731995498690a8af720fe48049318edd23fa06748fc8ed11c623f0c7a98e5318be318c92d8ed7148a493c679926121bd3b7683f8f01242a2c1476e927b24d63d4c78f8fc0a4c741fc78091f91da238c490a8b0515ee136493491551c5a49b47588a450bf2081c7e18f531ca6317c631925b24c636cc9238daea0ff3c0490a8b05186a3adc7148e5f1dba39ec9358db71f8238b475885f9040e49a4618924f1f86333c1fa8b0519c241fc7925269a4f249a46524f01a3f23b4490a8af324022e946ee8f011d4a4a3410385f9243e3cdc82c921515ee3c047529201251a3b547298b05040e17e490f924d20662bcc6ee8ba51e6e36346ca811f1d9e48148aa8eb11c5941668fe819d01821c1491f8e7b1ce14a066cb858d1fe233846685205983a307c60d8b9b17de2fac902524da42a2bcc9008ba51bba0a0c79b521f974e3eec758921ea51b1b0c1fa91f91da238c45788af315ee365493c8ba51bba3f0c7a98e5317b6308c6128c5f18c642cc76b8fbb1e6e0a0c73491fd033a030491f4e6995be363461081e5247e3fc46d28ce11f6a39a471c4ea59e0248545828af315ee48046c68d95174e30745d28c35183e377472f927b1cf63d4c3b981531f86081c2fc8eb11c5a42fc8aa8fbb244e2fbc5f58f3716822b7c1419033222221446e98fb11d9e267c7d05111995a307460d8f811efa294c6ce91109e0348549008ba7186a3adc7148e5f199e39ec1fa8e411e0230c44bc819d018248fc90b8fbb217e38b475885f91d4a2e9c90a8c351d6e397c73d92011e0230c40ce80c1247e485c7dd90bf191636045828d8d1b2a49bc7cf920902453a966f68206a47f29145a08adf247e437a780ceb7242a2c145d38f011d6e38a466783f51c8230d472f8e7b242a2bc49008d8d1b2a) (q (ReplayFast.packedGroup 6 0x394c7a98fc3040e17e47584c7389ba3b0289bcec51736485c570921524f247e47688ca5174e44dc4c38c731d8a2e6c90b9137130e2b8493c91f91da2329490d8b4f1c623b7493691fd198a47e47688b4f1c6249b411c87731682485493c8ca517aa28848b190b3240e408c2fc82071f863d4c7298aff16023e848d88f4115964832662cdef198a42ca90dcb4115c22e6c90a8ca5174e30d471690bf234e3a4490d8e2d198a3a4290dce7b1cbe47f451090232436344458e8b1721aa47b47a0521b9f423bac0308b19212a3d02639d25718e6261c5709215194a2e9c61a87c30d6a47f472f927b1cf63d4c11c8fc3040e17e47588e2d217e3a448118af915f6486a639d1a71bde38b48598b4f15f22bec7188edd24da47f411c89a91dea486e7a081b70452336c5508fe4a2c72f548b15137a26e3f0c10385f91d6247e47688ec51736485c90d91371f862d3c7188ed51e3a455c6398ae1242a32945d38e2d217e469c7488be717c61ad457c8afb204649dc29f8e7b1b9a1bdc536806120d6425404f8f41163606dc45f8f631ed208a46d586b709ba336c8138daf1d9a459c2b7899123ee40cc77d8615241d37368fc8ed11b9a39c289bcec51736485c90d8c7315c2485493c91f91da232947a98c7b169e38b4718926d0ee627249008e5317aa496c6f79137216548065a58b491ec531ce90a927923f23b446528ba718e6485493c91f91da2329493d8c7b169e47f47168e3113521f0c9368ef51bde1dcc11c9201216531ce7a98fc3040e17e46398b4f23fa38c44d487c31dea469c6f78e2d216649b493bc77304724802639d215194a2e9c61a8e5f1cf61dcc11c8eb11c5a42fc8d38e910d6a31ca90dcec51736485c570921523f23b4478e92571682486c93b927923f23b446528b4f1c6231ec716926d1392456c7298bd518be318c6f78f15247a42ca93bcf531f86455c5a78e3124ee38b493687731969486e7628b9b242e2b847628b9b242e2d048fc8ed1243638b45a78e3124da1dcc65a521b9d8a2e6c90b8ca5174e44ac8d38bd51ca63d4c7e182070bf2486c9189216a4372d3c8fe8a21243549de8fc8ed11c623a4493b9233247949de57d8b411a362b843b989c91e8e2c7c93b923d1ec6339c1b4859b13d647fe80291151ff531ee6528ba72256469c5ea8e52a4af3c746528eb91dfe450c1038fc31ea6394c5ea92569dbb49ec76e8eb0973749e45488ba71f7642dc85f8bd5179e38b4859916395fa4a42937cd151ecd3b16762926f22c63adc61a8b9b242e062c6404b9b95e230d475b8e5f1cf649e45488fbb243e42cc75c88470b9230c48128c2199b2493a762d26f1d8a49bc57891631d6e30d472f8e7b24f22a4490b8fbb243e42cc75c88470b9230c48128cd9249d3b1675b8c351cbe39ec3b9922d168a320283fd0cf1b8247aa937d279152249bc618907f179e42dc90b89871d8941fe9378c3124f22a44652907f24de30c4610898717c62f9c8b1921524f22a445d392171f7642fc8598e2d238e1ad48128eb7174e485c7dd90bf1c5a3ac42fc82071c52333c1fa8e41087637b475b8b4f174e485c7dd90bf1c5a3ac42fc82071f863d4c57d8af9186a397c73d82391c52333c93c8a91174a2e6c7a081b7117e31ec8578cdb15ca3d9c7f28d19002238ec37491fe98432f8c5f3926f1862458c75b921524f22a445d38c211f7642fc8598e2d238e1ad481292751d6e38b475885f9040e3f0c7148ccf07ea390461a8e5f1cf649846f68e9315f62be461a8eb71cbe39ec4e48239169e49e45488ba517363d0458d81b7117e3d8c63d84dd19b647fc9094c21a42e3adc61a8e5f1cf61dcc5708cb5168a320283fcdef216e485c4c39279216641fc75b4ec59d6e30d472f8e7b15c21dcc65a8b45190148de91b8ec4a0ff30d472f8e7b0ee649045a28c80a43333fc7b25213a4263d9a749cf53186a3adc72f8e7b13922d3c7318e29199e3a4a930cafb15f208e493c8a91174a2e6c6578c7b1c7b336c913cae523e532be0db8f40a427346471d4e939d2619c42498db3215e327c37486b71c762a0c6554e93986a3adc72f8e7b139238a466783f5169e398c7b18f690d6e137464f8f251b6617444c88e3a98e7408c900cf45162e3d0293acc351cbe39ec3b99241168a3202937d163186a3adc72f8e7b04721dcc90a9279152232945d28b9b1b7e49bc8b18dbf24ea2e9c3e191c71c5a42fc7dd921724023ada93ad27522c63adc7148ccf07ea390461a8e5f1cf608e45a79215194a2e9c5f38a210f8631cc8e382071c5a3f0c85f8e911ea63eec81192171d26484c6578deca4eb458c61a8eb71cbe39ec3b99279152232948aa8def216e38b490b9275238d49be8aa8def216e38b48599217238e2be457d89a91dea3d0458b81b71f722b747d08b45190148fe0db82289e0708e466e8f029b7f32945d38bcf108e469c8e38e2c995f0fb429284e11e4a42bc71d8cdd117e34647b251639d6e38a466783f5186a397c73d89c9242a2e9c60e8c1f1b02458c5e78bef17d632bc61892291b7e28946558f5d247e36342aa92171f76487c85f85f9040e3f0c7598fb10312416c9378f9e9b7f32bc6189163179e49e454890b7242e261c75b8c351cbe39ec3b98dbea4df3f0c75b8e29199e0fd47208b4f191630d472f8e7b249e10ec6708ded1e4a24cc9374cafa2c6) (ReplayFast.packedGroup 6 0x37646184ca5994a38b461a8eb71cbe39ec5228c8125062c14762926924f230c48e3924f19e63242652cc351d6e397c73d9283160a3b148aa8fc109b233649278c309b33344466c8af1144a2b9c7fa8e1d205241946cc89fd0a61366604f83d70f5e43846558f5d1eca2e4c2d68d99154a438a6cccd991696093a948caf71d6217e41038fc31ea6394c62f9290a4f349e4652813d053e3bd2941cca5174e4a0c8d38e2d183e3f0c8fc8ed1194a2e9c94191a71c5a2d3c66786c307ea39047628c1d24ae04f48a78f531ca6496c7388c6318be4854718926d047249e46f790b315220a7c85c926f191638cc6aa8c171dba48348fe89c90c4e454481986dd09f248dc47f9271247d307e10385f91d612c867908627247d3c862a283bf247148fe7b48cab0ce21adc91c526f95f62be49378f4119b648fa8a8cafb15f208e46578e3d045130766678ca5174e4a0c8d38e2d169e3b7490691fd23f23b44718926d148a37bc762921524f22a4460e8bdb042242e4688915121be2d0c7388f211d6130768fc8ed1169e38c493689c9148a1b0c1fa8e4124f2453c8598c1d23f23b447188c5f18c6496c78a8b20983b394c7a98fc3040e17e47585151a3f23b441b488110b364542590ce711bc22c843138f68a523318c78a520d994a2e9c94191a71c5a2d3c66786c307ea390476291f91da2069c26c9257229e48345a192911ce148369418ccf1d8a136490a8ca5174e469c71691f91da22d3c718926d047249a40d3925724f237bc8598a451e0a2c647a05291a4b64a42941cccf17aa47e47689283241a189c60e8e2d1ce236d49484c1da41a3634941843b0b5a189c8fc8ed1199e3b141898be517ce32945d38c1d183e306c89590bf1d2231ec819902322c63b3c7388e7b047232b460880a51e361cfc5578dd31baa3ecc42288b918b232ea906d283199e2f5490a920d1c5a48d44e492011ca63d4c7e182070bf23ac2906d1f91da22d3c9418ccf1d8a032492b8313242a48341b488110b364542906cca5174e42fc8118d111d2244ac947920d21be43847b48b2f095a2c6408b869110323b3484a86b724323802947c14b20ca1a447b48cab0ce21adc7664f319686204486f5283999e3b140649257062611846528ba7186a47f493d8f531f86081c2fc8eb11c5a42fc8118d111e6a3202667d2791522329466792831e6242e475b8c35251e189c640528f986a3adc72f8e7b148a2d3c7628c31251e344492490df24cf2d0c6404f319d8a118461892831d6e30d43138c80a41b32945d390bf1d22408c5908d1121c132b657d8af91d8a485465686dd1e8239540db920d24dd48a668890dea507333c61a8eb71cbe39ec4e48a45169e398c762921524f22a446528ba725062f3c09e84d9234e42e46188e2d238e34449148f691956438435b8b931e614a0e6678c351d6e397c73d89c904722d3c7318ec5242a49e45488ca5250603240d38def217230c48599267193e3d8c58d8f40a507333c61a8eb71cbe39ec5228b4f1cc649e45488ca5174e4a0c6678c351d6e3b142308ba5238e44e45a18c80974b3b142308c31199e30d475b8e5f1cf6272411c8b4f1cc648546528ba71c5a42fc748902324ce327c7b18b1b1e814a0e8d390b91c5a471c6889282993f3adc5a78c351cbe398c35b8c9f1b6615146404ccf986a3adc72f8e7b139238a466783f5169e398c762921524f232945d28ba11aea1914189829f027208447e08c311bde3f3c71690b31e263ac48e385f92452081c7e18bc31822499c6c685ad1e36029475952679ed232ac3389266a26f3bbc7b74b9ba4b639c2762cec5186a2e6c57b913717b6394c7a98fc3040e17e490f9217250e211c6df8987031632048fe4dbf97362bdc762913717b6394c7a98fc3040e17e490f9217194a2e9c7588e2d217e4a1c2e4902319b2211c573921523f23b4461a8dbf1cf6397c8fe8a25205229b49168b451ce136fe57a8af30ee608e49168f451e822ca46df5287974e44dc5cd8af71d8a2f6c7298f531f86081c2fc8eb11c5a42fc582921f242e2fac5f78ae7242a329460e8c1f24ae4a1c5a08d8d130e047c1418ecf20663ec40c4827f20b639f47cf8f531f86081c2fc8eb115ce30d449691fd1cbe39ec0a99111243633527cfcf9f2046481466c8d1107da3d9c66887af0f9240a290dcce10f923fc289bcb9b160a2bc4762927923f23b446528dbd174e42cc7378fbb1c5a485c5a78e311dba49b489b8b9b15e22e9c6528dbd1cde38b48fc8ed1169e38c4936823924f242cc7dd9217160a3b1490a928724360a0c7168b4f1dba261c8fe91f91da238c4936861d1cd2081c2fc8eb0a4373bd466c91b0a26f495c89b898723fa26a477a81e524bd44de5788ba7194a36f47378e2d23f23b445a78e3124da1dcc9168b451c5a2bdc89b8fc3040e17e47584dbf959608a289bd1f91da22d3c7a98e5324b639c2734caf70d860fd47e18f531ca6308c6128e6897373b1490a91f91da232945d38b9b242e44dc5ed8bcf234e38b45a78e311dba49b44e48dbf194a2e9c89b8bcf234e38b48fc8ed1169e38c49368ec51dba2e6c90b86c307ea390490a92791522486c4c3828323fa24b485c8d111d6217e41038fc31bda4a241f68f031e49486e5a08ca5174e2f3c8d38e2d23f23b445a78e3124da1dcc5708cb49b7f36fc8fe89872402))) (q (ReplayFast.packedGroup 6 0x4c3611c8773178a3d4c7e18ca9198e39a46448cdb15ca324c74f8f3d1a2a3f947838d9526163e7c608881d0bfe13e478d8015019239f470c8b3b22cd4c2e59e8fa2a6133b5c5bc8db0a60f38ac1cd53059ea63f0c6548cc7217a36f47348c931d3e41647738ca31ac22f1498287731ea63f0c6548cc71cd2322466d8ae519ce3a7c79e8d1520023f945958d1b1f4638640648f9ea60b484c69c8c0d0c52144480c87470a3e215c96290c90f22353c86653038e4e397a980cd5517594bfe44392fd196a490456f919ea5fb20143c4919ea5f70c4c108914ea5f341bc04f52f784b20b6c8de52f58936106c8de4e579cae3ec2979ccf7204d4a8e7018e05207f40fc76f92a2a5e30414041919ea5df42cc4f38deea5db2fd45fc8d63226b316480c51df901a477a939c0c924e53a065d18e81179e44d2975cd1925d14ab65fb8e95254e4ab2974cf6713a63eba973cd1516ae436a972cc6318be3b5c6438dfb18ca39845a78e30a1632dd48588f2aa5c722047c452e19cfe3e2a96fcd951ea60fd41b28599215e3c945278d331f114b7631490c8a5b71ad42e491c8a5b3172435a914ea5af1b0c1fa8e4125aa394c5ee8bdf191239a49698e470bf139a67348ac51bf14b568918e2d1d62391c2fc52d39b7a4b3457b8af11d62394c7168bdb1cdd4b4676f8f9905ee4b3e8218edf20963e6462490f2a0f717fc5e1891f20f539de7438e76a16314fc5b98b6f1d4e316c85852cda59a394c57e8eb11c5a44a2966cbd51c5e469a965ce551a9e4af2963d2c923922f645eb92c6a5932f4c5e892c79cd2324a962c629254d3b8e2888ee31d1a454a961c887196a3d8c835809ea25344a46de52c19b2a37248098fc31ea60fd48578e7f111e3c942c68e38a57f48b47298df519614af612a881d178630446ef8dd7002a242478d83311f554aee4f89032a57324245539136a56f2d8c5b4902ea4971f7c380924b1f994ad66b192b398b24222958d2b10f5d370e5e184f90dba370c78d52b193ce264c5a79284a55f342c1c58faea55b2fdc5cc8e95210234b489652a79aaa4a9a955d10b205d47b653d91ec9f9337147c04db19cf614fc1f18e5f1b623f2462e8c6116e23a1a770c53f1dc14a9e953912ca3772fec5fb91baa5534324953c30f15dd4a968b58b4f1c6235845fd8bf517ee43243a38be308c2406c8b7810b011e33446b48efaa547328464c80bb21ed4a866688e0f87da383a94fcb5521b54a76685856b1f5d4a6e477856b23dd41ee27c88311e3641ec00a51ef9a2247bc86a52999ae63eba94bcaf120b239745b28e23216a36f294acdaf004a3bea949caf91995492e6238e1aa4473a7c926d26b16ca45cc811526ba4d6408282ccaf11d3e498a946c6b51e012b1e096827b158d3a967dd8e9f22e5441667591049e3f04b413d904aa2e345c46624ccb9cba388c85a4f019bea33126eecdbd24d745c485e51e7981a46fe4af86291929415e4af8c94a4133b546638ca90e8e288480b52639bea3b9a909ce5d19993a4e671926187223f9293acc55189e4062918ca711f7148f663f8060a41f064c75451f7a2d630dc73d8e5f169e45bc9198e309cef3cac73b516782a63f9486d8d831b3a3e0a6e6c49521f547b6181904aa2db30dc72f8e631c7645b40c98db2a40f42e45b29132998b328c7de90bd1bde2d92781d0d50e9a435a944cc111a06343c6ef8e549cd346446fc52059d3e334a888ccc719523a7c79e8f9f222236f45798e5d1e6e388c6498b992179444674f8f3d1f3e2f3c6f78fbd22ba388a7cfd191173948b66fa9130a2bb3a7c72e513fa27e2a4457e8af722b936fe6bb9282a4db2034936518180224602943c833242f2d7c880521f862e3fc25d0cdc91c6934fe69f8c98a27321bc8624ba596be460a64fc6b71a3e2a0c81552499e322e246ff52198d4e3ca291acd1d1ff532ee68a8b3f088e436a7d9cd1521b132b659f80b521b5458e66f856f18f7335c7fb4e918a8a0efc766512b8d0a26447b44c1b884e148c76b523f8e1a36da91bccf119de3fea8a8d11320d1483670e809ea4df12a46554c1d96c2403a667d0651fe9307e6d290de9bb319245738cf519e6461e8c38ff4986341a467891549e6b344486a4c358f9233848144e0d99f641a26e1cdc321914a066118e53250139e629f81ef112239e27e0cb6123a9455629f8b4321be32e40f78e789923398c1b4859b22894a4659d8d0f197149a673186870c22494293cc5d11ef947f66b29106a4af1adc803521585ae3d8a762c6b716c22a0c7624edd9dba398a762cd1f200d3ade68f8eb69dbb0b9c1339250a4372b9c90d4eb78e1a401a936c9bd1d5547e673184270a46494278ecae1050632d2941d2831e3a38b48fc8ed1169e38c49368eb71dba3b1490a9257034e47f4582927919b2493a90ad1f91da24a0c78e8e2d169e38c49368239242a49a466c91b0a4d34a0c75b8f1d1c5a3b745828ec524d24a448fe4f5d819e2d6c8035291a5063adc78e8e2d23f23b445a78e31252249b44e48a45242a493c5128cff19e63d7464890e121be39c45c98b2f1cc647548a24f1d9d6e4a0c5828af71d8a48548fc8ed11e3a45547e084d91c1a344461a8d9999b2493c6cc8e7b102239c261acc3523fa3cd46404ca589f23c6a75bcc351d6e397c73d8b4f1c524a0c5828ec5194a3364923924f1b6e) (q (ReplayFast.packedGroup 6 0x364a996c493131e3d8a995c98713524b9276dcfc31e4a390476d8deca653164468d8b4116223e842ca8b1d26323c12935cca9198e40dc7348c89157a3e7c98b926aa64f2d0468d8ae519ce2af46879325264e3e842ca8b1d26324352993cae5167a2c44992cb3d15ca339c55e876514da0ea48138cf722262d7c834532388da3dfc746932180563f6a98fc9871e8d2dde74a8ef9175a00ac8454ee3981a18a482b8e0b08da0e6c3a385371e3e00b4771531d981a4322982d3051682346c1418ae519ce2af465a876522262d7c83452198ade2b945af9218a62f32a466390371cd2322474f93171c324c145a08d1b245a2b946738abd263a346c5728ce7157a1bdc3b28a6d20ca443c6f48b6105be409c6798cb9169e2dda98eccb51f422a842ca9319263643546799151a2a23fa298dcb1d24c54c660a5832d221e2cd298bc6b522e14c56572801119c6409a800c06121323d5a982c49b1dce397471153098e8e44d49894eed8936435281bce9f1bb949ae55e8e9f24d649dc7cf8e9f206e39747114d7d95ca339c55e82df1f461d9488990689fc715bc66b50379d3e40c46548cc724ee39a4649922d192e3b5466d8ae5157e3b9c66292130b2235845e28d390c52303481b8d39178a35847298cdb15ca29b40309027212a360c2b78011253a40cc6688e170a22278469a8d4f21921d1c8098dc924ea407c6b59266a06f47bc5978b41168a38646aa9037181a34e45e28d611ca62afc6c18aa10ade00447a2903319a2132496289e11a6a3b3c3a38e0b1bae14dc8098dc924ea11b47f18ee31ad635f281bcfe72142335c838903714b2005c318929d1c2e3bb413a8d55181a34e45e28d611f8a14fc96287471c16375c93a846d154e407c8678611169e4c2468c8efb1d7a42b2776d03305063d142648b171dda3ebc7a0851919ea27c440690e516f24c4c5d68d9d22054c4e3a38dd724ea3f8a984c5911e0e3ebc6ca8b171dc6363465e51ef981a18a42c88cdb1d3e2b94673919124823e847d190330b2a35b458e8b171fd2335c8f786311c324a747d792c51c2e33bc1cd827520d238ac5928262a4cf3e346becf930c2a39fa818d2631f032cf468a8cdb15ca16447c08591167a345466d8abb0dee1d94030903120c642546f590d89f033e849858b1719ae18c47d74deba53a434293bce9f1bb94c3616f9026a36f1dcc5738ff1116e32d28c8cae105062c425b1cf331c52394c7a98fc3198e3a7c72e8e23217a36f47348db116c63ccc7148e531ea63f0c7118bcf198a32a48c88c8896c73ccc7148e531ea63f0c74f8e5d1c4642f46de8f3d16c6416465191b71e6638a47298f531f864c3474f92772426397471190bd20b2328c7738db1148a1dcc6548cc71b7a39a46448ae519262d8c60686290d6a37ac70c839b09362d047158cd51d9e09ec45c89ef1afe1be486a8d071c2d46de1898f9e99ab047c2648f46a4ef3ccc7148e531ea63f0c9868e9f1cba388c85e905919462d8c6de8f3d24ee39747118ee71b621dcc7998e291ca63d4c7e18ca9198e42f46de8e6919122b946308b3d1622062c640527786263e7a986cdb11e6638a47298f531f86331c6548e9f1cba388c85e8dbd1cd232249868bcf23223312986cf331c52394c7a98fc31d3e39746548cc71c4642f46de8e6919122b9479e8db1148a1dcc773930d166e30446078c0d1f3e3864909849b1a1e3b82986cf331c52394c7a98fc31d3e397471190bd20b2328c5e28b631ac23b9c6548cc71b7a39a46448ae519ce324c79e8db10ee64c347998e291ca63d4c7e18ca9198e39a46498c8924ee2b946738abb1b62054c3b98d751e6638a47298b3d261646045888fe519a236342ca8283023e33dc6798ffb2066335476791b721b22c9487f8169059a09ec6bc90971f0243442368d7d20a641741318cb3219949de1898f9ea61b484c69c86290d6a37ac70c87471bae346c93a901f18b23f541898b251f3e2d047fd85951621464666f8ae51fca20246bb8ff09dc33e8458e90d49b6336c45b68ee096c73ccc7148e531ea63f0c6638ca916c6318474f8e5d1c4642f46de90211cd232245728cdb1cbe39ec71e903323222f3c6628d771fe220247f2519184723d4c7e18ca9198e42f46de8e691912336c6498e9f1e7a464482c8ee719462f149869213181a18a428892771f3e207427c8f1b1b862abc00a8d031aaa353c73e8e191c2e3b8c477856b1b2a3d925b1cf331c52394c7a98fc3198e32a474f8f3d1cba388c85e8dbd204239a46448b6324ce2f3c6629309261e4c4c7cf52679e6638a47298f531f8632a46638e9f1cba388c85e8dbd1cd2324c6448f3d20b23b9c6518d61178a4c245228e3d20664c349098d39181a18a428892771f3e207427c8dc31e3635546a78aaf1c32385c93a88ef03ee499c79a4b639e6638a47298f531f8632a46638e9f1cba388c85e8dbd1cd2322466d8ce719260f8c9818c5518a2313c7188b6316d22db46d88e3d20664c145e78435198a2d1c8008d111a2a38646668c0f258a18a49838422a6273d4c7e18e9f1cba388c5e78cc519b62b947f2880924be279c09e8e18a6232abc6e4873f208a389e7c98e271f194c3e66d8ae50cf63f944048ff0a4ef144471e82390ee6336c57285911fca4a746c18aa11c2e49dc65e8d4f1b2a13248648ecf236e382c29b846d1f01) (ReplayFast.packedGroup 6 0x35dc7e18f53190e453c7e392732296118477f8dfb26964d646f689f108763f8c1779200a69b394c5ea8c5f18ca32c45a78ca31dae388c7588e2d215a39bc8cb8f2b19b64d347a98c87169e31947e290ad1e562af49aa8cb10bf23ac440e8c1118be3b5c5e18d77257e2afc36183f50bfe13e478d873f155e005478990451baa37246eb8e7d0246307c0d38e0f1dfe3c9400890a31caa18a470481971fd1307e6328f53190e3f145a790ad196230a46118bd50d860fd49728fab258a395468a8c1f1e4a0b344229349167e3af29a6d0330ade3f8c318929d1c064d3497281a71dfe428c965523b98224a248eb8b3b1caa356c6ef51d7a3ae48ec743534d99b615bc5728fe713e210ec9a68e911d793fa60159152a147346c66d8ae519ce2af48518b3b1fce3fa4743910f16c241a29acce77103a30445e185ff1e361cfc55793579a22336c55f8cd71f5e35cc8f68b5122a54d5636183f51c824b248a78e5317ba2f7c9a9ce6919253a5e74b92dea6a33c6c990c0151b9e375c704819726413f8e66d8ae51fc54d3e6ca8a7f264620c48574cd799b62b9431883a919ad4d3666d8cd70c620bbc7a08b1b1ed139de5ba8b7316de3f146178c5d1ced4d2e66d8ae51b1a13e46f6856f13e241c404f9200a6932b9459c8ebd07524d162628f28a11f49ac8479344a68f3154628808c997f31546288422a11f3a7c1899170a68b4d1491152bb903a30445e18d3904aa18a4131851f1c56406439f89651e354d066888b3b21b14c9e3d791b0983f336c6f893150f5d4d169358ca9198e40dc7348c931d3e207460891711ac22f0c9168c9716c635dc06484611c3234449a292ab2686484c59d91d7169e346c66d8e5d183e388c8518ee6a68b49ac74f9171019238642308be71aee40dc9168ca9198e39a46498b4f268a325c7e2926b1a224c9c90990ad04aa20746088bc326822d0c9958ebd1dae3aa49198c59095a438495d8f1b26722abc0ee8ddf232a423c6a38cbf220d4d167738e5d1c454d0e6288c551a7218a493a851f0845475e68d8ae519ce2af48eb52bb9b1a13e495d928ea65739ec6fd8e711cc14d0664b8fc5215a346c5728ce7157a4d0491d932b21be052c8d19318a683346c5728ce7157a4c947548cb916be4c6291dcd1b15ca339c55e8cb90ce20da483293190d22165491d532b9d52204475e53279a22346c66d8c9715ca339c55e8b3b1cba388c77390a31d524c9460f91d796c2166c8eb4c1f95ca339c55e8ecd200a400c7f3911505be2cd28ebd31921bd4c968dc8dfaa1472cec6888d1b19b64a44256929b21454cfe1b4859b1d0d4cd65ae8627020d4ce66eb80152587207478d52ab985e38fa95bc18d1a9e4aa2851ccdb19ce2afc19684f321464adc94f92aaa4d749ac961926b15ea2bdc36183f51c82391c2fc93391f863d4c72992d318be3e7c76b8d7715ee3f0c7a98e5318ca325c7e28b4f215a31ec5a28ebca673416493552c3a0b23f0c96b8f52a66715bc78e933da142018295ccd55254e375c95c4c7b99be2b9c63d8cb514da409c404902898f7337c57381e5154231ea935d26b1f863d4c96b926b1f863d4c95f8c870d860fd47208abd15ca391c2fc92d31f3e4cf45a58afd169244c4892914f1f8e3ac49648e2d1cde4ccc81092c31c82453c5e285f91d6244c457e8e2d1cde40846b08b7516122b946738f53190e3f140b493391caa4cd469c8629181a3bfc64a8d1b16821d1c9849275164a42b499d9034a58737b49618f53190e3f1c5728b3d266e40d2961ce551ab6257c35a8629181a3bfc64a8b411d2a22046bb8a211bf64b7c961533da4d63f0c7a986c307ea390472385f91ca62f5462f8b4f19463b5c7588e2d1cde4cf47e18f531ca631946438fc5169e42b45ef86c307ea390472385f925a62f747348c9318be3b5c55e8f9f267e3f0c7a985f91d6232c45a78c5f1dae31946138c2518462b9495f86c307ea1d945368061264a419498a90991caa3c946ad895f0c52303482b87471c163a546e484f511023b6c2b790a119e6475c7a98c871f8a42b44c392df1d5604bc75e51d7a5ca085c4d48e351dfe35dc8eb8b41183d4cfe99f8f530d860fd47208e470bf23ac46588e2d17be4b4c5ee8e69192631945ea8ae5157e4afc0b4932718ca3d4c6438fc5169e42b462f8ed715ca4cac5888b451d794c9e77f92f516824c9c66a8e551dc63aca99fd0331bfa3af299ecfc31ea6394c5ea8ca30bf23ac47168e6f18ca321c7e290ad17be4b4c5ee8e69192632c47118abd1f3e2b9467392bf232e16447c08e55267a336c5728a6d0752409a99ed3291dfe4cf46068cdb15ca35549628dd72572381494e86310752335a99ed0331bfa3af299dc76520d22d7475e533995ca3d4c6438b3d206a4cde59e8ae519ce2af437b876514da443c1d4902719ee2d7c83453359c5a4b6a81acd77144232d44c38dfaa663351c7c653338d860fd47208e470bf23ac4892913116ea2d345a48afd15ca336c9998bc519b62af47e18f530d860fd47208e470bf24b4c9648d61257e321c998903519b62cf46bb90e6a06b395481a8c0d1a72336c7e292c50e8e49d48568ebd168a35dc87353339bda0a0c2b79027214229b452c8519165e35dc87350359dfe180c5a090e795ca2aec7d08cb5023e2a8487390351fcd4cc666d8ae514da0ea4813532f949e)))) (q (q (ReplayFast.packedGroup 6 0x1c0420e8eb321e636342b786451aee32c47118bd5157a4b4c9aa8c8715ca339c4e48ce3243639cc795881d182235fc0fb89ef1c061b649254f2b9e562d0c5cd859909ba4852795cd1b0c8a35dc658881d1822388c1608a4521aa33d46838e030db2492c2118b251ff62d744f58f2b173543ce7928d331c6a3e4c01681791a82412c92590f313de31247cd90cc9e571664760532f967648626e2d0471c5635fc0fb8e030db20d848f68e1b13dd40d636183f51c824bec7294e579c4e423c95f8e9f0d860fd47208e4725ca2d8c72b4fb1825a09ec29b8fb09caf3f0c55e85f925a64d5495f8c8715ca03ac3b986c307ea39046bb8e5712be356c81a8bd5184630946138c290c523034864874707363a547418dc91ba622046e28e57181a356c55e85f925a64d544af862921920e6c72c87471b9231946138c2518462f546bb8fc3257e321c5728abf13921dcc36183f51b0e3b8c76d8eb32436047c7398cd516822d1477f89a9265e2e6a6e2cded050615bc8f98cbd230232d466f8d6d1e4a2d045a28e731dfe13244d48eb317364b7c7ab8d851f9a3ec4016841d1c6940d66ad8abd26aa257c69c8d77257e2b9467387730d860fd47208e53229e35845e286b51dfe18a46068d1b168243249848b251ff6165465a532f85ae13749968f63215e36549974b9b98ca37ec5a78b9b1cc1395e6bb8fc3157a17e49699355257e321c57287730d860fd47208e571aee3f0c2fc8ae5148a1dcc7208b6f16e62dd4898914f1d6236cc35a8a211caa3bfc59e925d230240d465a8da51e4a42ac4c38283185e4c946f68e9b1b5d395e7298bd5184630946138c2919623ac472a8b3d230231ec7d08cb51ce635b42648d8d05063acc6f68edb025a395c4894e27a5ca1b0c1fa8e411c8e423c95f8e9f1c4e2f0c55e85f925a64d546c98c1504aa371412a8c1517862afc8a7914b1ac238f46f6881d0c5213e49a18f1b155e00546eb8e09032e00ac8a94dc59ca62f546328eb11c5a465c40e86291c7a37b49a8c4f926a1364e6bb8abd0bf24b4c9aa92bf04721b0c1fa8e411b2635dc5e185f915ca44c48a592731d6238f477f8e551bda304440e85ff09f23c6c6e28f2a9b27394c5ea8c23184a309c6588eb11c5a39548cb8d1519b638f48c08faf25d23d9c6f68d73215e36546c992211c71389e2fc92d3157a3e7c9aa92bf15ca08e43b986c307ea39046bb8e2717aa32c47118eb11c5a465c66d8e3d261e37b47f28e731f464c2c94e8b37168239547018ea71dfd389e6bb8fc3157a17e49699355257e1dcc36183f51c82394c57e9131229e452c7588d6117c62f145f38cdb1c7a48446f68f2521ce0b3459b8b3d1682395477f8d391c4d3a9e3148275257130f65438999203939ce6518e2f1cdd4d3e25f8c3f9c6e3e2299fc5d123af35a47c5508f9ea63f0c82c8e9f22e2423c91183131ea63f0c847922324ee2af47cf90591d3e45c45e28d611952331c93b8e6919263b545728ce725ca29143b98d770d6a386468d8b4123ae484c69c8c0d0c52415c9848b251ff60b7c99f526f850632d299fca450ee63e847f2931b19e643528ebcd0f1f424c6c86a508f9ea63f0c82c8e9f245a49dc8b88ae5157a4b9471e9033211e3e7c0648f531f86386427c905924ee3a7c6088ca9198e39a464985ff22e22f0440e8f1b002a39f46eb8aaf1ac235dc79592130c524d0c704819700564072795cd1119b608e459d91b11b2a459a847cf531f8648446688cdb15ca3f946c190591d3e45c469a8d611952331c93b8e6919263b543b98d7717ce2f948188aa1242632d469c8c0d16823864713d2c50e8e4c4c8098dc91ad6389a972d2e50d860fd47208abd1c8e17e48478f2b169e475a795d0591f863d4c9699354a5cb4b5c7a98fc31952331c81b926b9cd232228ebd1d724d6191414f8d770f0a423c5788ee71c462bdc64b8fc519be1b0c1fa8e411c8e17e457290591d6239747e18eff1ea6304440e8e5318be319497290ad144a3cac814933f09e6497472a8d5b0c52377c6e18e952066220421d92df24dd49766bd8d0f24b949be814926ea3af423c57b86c307ea390472385f9160a2bc4773926b23ae4b4c7299059257e3ac46118c25184e30a462f8c651c5a3b5c8cb8c3f0d860fd47208e470bf23ac440e8c1117862bdc7298c65192e3f148568cdf168e2b946738abd010628947fb90291fe644747f184a91bda17fc27c8f1b1b9e3af45ae86271d222cd46558b3f269e395261fd2e5066220746088bc3160a2afc6bb81a71dfe30fc6888bc319be0fd47208b3b19ae4ba47d78f67215e35cc6ca923b1bda17fc6c98e731e3530fe72a82550c524af478d8d431a9e1cfc55780151c5641046ea8dd7219a382495d89ef187e300c8a98c3d1089475e8478f531f86416291dccdf168e2b946738abd0ade458c85089eb21fe3ffa9a6cb5d0f4a47ea739ce730029423e55e908f1f863d4c36183f51c82391c2fc92d326aa4afc6438fc515ca339c9358d7717864d343c2829f06264bec3228eff198a328c72992e51a36388c62f8c65169e3b5c7588e2d215a39bc608881d1e564cfc91d839b1bae005478d8ebd09f21c045ae8b432632475c86e8d031a1e341c6898d7f095a39547018ea70c521b64968534d957a423c7e18f530d860fd47208e470bf24b4c9aa8d77257e321c7e2926b269a) (q (ReplayFast.packedGroup 6 0x484c98b86290c620a0c916852f181e35547f6922d18c6164494e8cbd1c2e35b42648b171d9e3d0445c83bb13de36ac43b80ab123e38447cc53179c322d043018f1ca3df3d4c7e1905923de4c5c91151ef9ea63f0c74f91ef1cba388a8f7cee7206e336c7a98fc31952331c88892771cd2324c74f922d15ca3e0490991ef181a18a42c8852f258a3554847839b1bae35b45d8827b1dbe2a9c76790cf18de047c7cc8cbd1c2e018484a929ca3df386468d8b411afa4cf48f7508f981a18a429792c51aaa0e6c6eb8e2b154e27bc63890cea22344448478fc325ae3d4a847d08f17ae2f648888c891cd23a7c6ee5111a11e1b0c1fa8e411c8e17e48888fc31ea64b4c55e92ab1f3e2f6c7298eb11c5a2bdc6438c8b1de22a445838bcf1f9a423c36183f51c82391c2fc91111f863d4c9698abd25563e7c5ed8e531d6238b457b8c8b1de22a445838bcf240e423c36183f51c82391c2fc91111f863d4c9698abd25563e7c95f8bd917ae39a46498435182217fc5e184f91e361cfc7158aaf1aee2fb409e934726ae3bfa903c211240d3f366f68fcd0ade2dd47e28ae519b6432c83891251cee1d448568f2d1d793f361089206a5b32b9453683a9204d4aae84786c307ea390472385f917b644447e18f531ca63ac471692d322622d345a48af716964afc6458ef115222b945838bcf16c64aac5978b37167a2d0472a8eff25b2481c66d8fcd030635545ec8bd71cd2324c31484351ea6321c1fa8511258a0e6c6eb8d7717d2211c715904b23da3c7c5538e3f13de36144188eb3219e261c6cf90af1b4a3d2c53f8f69214e0bba7e6d0931bd94aae8478bdb22223f0c7a98e5322621b0c1fa8e411c8e17e47588b6319163bc45488bd917ae4b4c7348c931c5a4afc9558eff1f9a395460686291a3610d457b8b07179e4cac903850b12be356c82b839b1d2a412c4408d85208a423c5ed91111f863d4c7298c871f8a2d8c6458ef115221b0c1fa8e411c8e17e496991311d622f645eb8e69192638b495f92ab1dfe3f3472a8c0d0c5210d45838bcf15ee4cac9039057073638ac65f90ad0a16257c68d8b7515ca339c55e91ed125a38fc66787730dee4494887933aa08b37b4141856f208a33947c48d771b2a40049375093850615bc83887510a3141161418ae5261a35dc65a530d95ca339c55e930ca657346c5728ce7157a336c995930d8dee1d94536910f261a41a27e6cb731b662bdc7e18ae5160e2f3c1fa8e41266e4cac9038fcd19c63c9466790450a1610d47a98c87125a05a45b793251bf636bc6b586751bca42ac8f683cea08b37b46bb926e999f261c28a8cb49f9b4cdc5838d7721cd4cae66d860321cd4aae36183f51c82391c2fc8bdb1f863d4c7298eb11c5a2bdc5838bcf25561b0c1fa8e411c8e17e45ed8fc31ea6394c7589131169a2d2c66d923b1caa4cac5ec8bd71cd2324c3148c0f030610d45838511258a0e6c7418d7717d238ac7e690e71e3e27bc6c286f71d66367c81c811f1e954cae6f68d7726654aae2e49206a477336c58393371aee439a972cae51b8a45841d48fe4a223423c5b18e9f245a4afc64b8f5322224b9472e8e23217a48ec955923b2222423c93b8e9f18222f0c72e8bd917ae39a464984af0bfe13e478d873f002a07747158dd7027a386459d8ccd0c5232fc7048197005630e2955ce8b027a38645a18211204238f487984d925564caa91dd111211e3a7c9728e5d1c464afc7a98b072476444484792771d3e30445e192e51cba388c85e8bd917ae39a464984af245a4afc5b185ff09f23c6c39f801503ba38ac6eb813d1c32333c2578c110bfe2f0c27c8f1b002a39f45578dc90e7e2c1c108904519be325c572902123823ec484992a11c1e428466887c91ff1424e687909319ae4a648f65093a15637ea667cccd0c52382465f8197005630e291dce8b027a386410891c124753ec66878cdf15ca2aec5128fb1199e424c84a8c7f1f5e4ba49a089df15d5333e66790d4a1e72b9412c8a2522c54c9695593249f63020c5128ff89b8b4aac7308dfaa5cb423c74f8bcf198a397471152a18ade00449509032a65f3484881511195ca44449978cdf1fca20246bb8ff0a65f423c74f8bcf198a39747115111a11e4814888932f25ca37145a08fb0a5cb423c74f932f1cba388c902911124ee4afc7a9922d192e2b945e78b6325ca31ec59b8b3d16822d146668e1921e6060c5ec8bd71cd2324c31484350a224a9c5f4839b1c56411c8f68f1f1c3627ba879ce8b22c628944238e7b1bf64aac7388e609b8b35dc63d5325969e4c927d8c5c91c314cbe8478e9f179e331472e8e22a06b37d485e4e2799b63f92999cae526654b9685e8cc50cf640829aacbcf18f633148ae8e22a11f423c81bd2d71ea63f0c6548cc7191240dc734526f95ca49ba72bcb5f1ff5423e36183f51c82391c2fc908f25a62af472b8f9f26aa4b9495f8e9f1c4e40d46588eb1103a30446138c2317861e147e1829f1dfe4cbc36183f51c82391c84792bf1c4e17e49698abd1cae3e7c14f8eff1aee4d549728e9f206a32c4758881d1822388c6148c27184a308c5ea8bc30f0a29146c384f91e361cfc55780151ba637246eb8fb11db64a2490d8e731b8a435459d8e550c523c2a997cded265e39546ad86291bbe1d1c1cd8dd71d0637247158edf2082410c82380151e36) (ReplayFast.packedGroup 6 0x4b649948cb52166395477f8b37253a4ae2999cd7722222e7c5cc8c9317462fdc5fc8e9f26662fb45f59205223e4d5496c9329166e38648c292a7073638ac1315333a2222e7c5cc8c9317464ccc60c91111d3e3b546bb8d75173e2e646498ba317ea2fdc94b8ea51e02447c5e292d9230a355460992a923524bb41cd9313207a38ac78853339c324ca499550cba066432c73d93332222330c2fc8eb11c5a207c6698e9f1f863d4c7298bd517b6464a999d11f26662d1473852b99c0a4ae2995cea5223d4ca668d8cdb15ca339c55e8b41261a4ca49954f118a5e3c4296cccdb167a3e0496c90e6a2231b0c1fa8e412222318c7938e5325aa391c95f8e7315ee17e49668b011f8a3e7c09e8eff1d6238b4108915f1aee30445e192c7095e3a7c6438c61262e37b42ff84f91e361cfc9ab8aaea62f336c57290cb1fc63f1c31893169f8b44447398c631e4e394c36183f51c824b5472385f91d6238b45728c61190e3f148568afd257e2d8c6bb8b752222318c7938e5316021b0c1fa8e4125aa2bdc72385f9259a3ac471692c71ce644c421a92bf1d3e2b945a68b4925b6457c66d923b1caa423c81b8ded165e424a5baceff16824cac8af892d16e93b3e98389eea47744446318f271ca61b0c1fa8e4125aa39cc59e923a96eb36d45ba8b4916963b3c65a877320d64584892809f1b8a3af44088e12a06f39cc5f68d770d860fd4720911118c63c9c72992d51c8e17e47588e2d16022bdc96692c7257e3a7c5728db516922d2c6438c6116c64b6c6aa88471826457c66d93331bda2ddc0068ecf219e40dc65a4e739e4e1b0c1fa8e412222318c7298e470bf22bf457b8e731f7e452c36183f51c8244446318f271ca64b5466d8fbf1c8e17e4758913118222c0457b92cd1c5a4b1c40e8afd1ce62f0495f8e9f15ca31846438fc5215a2d8c9398eff1bd64afc36183f51c8249cc77f85f915fa2bdc739846117ce2f8c6bb8cdb1aea3ac46088b01259a38b4963881d17823f0c6438d7b19ae4b946c991b126964c9c04789f11e4a42c46f682cd1ad217fc9888f1a9bd7395412a862926a237b48658fe30c620cb46f5514b8626452a993ccdb262a042c9934fbf9e4e1b0c1fa8e412222318c72992d51c8e17e457e8af71ce62c0496692bf190e2d8c7cf8fbf229617e47588e2d15ca339c6308fc5215a36d45ba8b011aee4b6c5108eff1a362d047678cb50ee61bdc892910f26753a5e74b90569f7f3c9c88886c307ea39046318e5325aa2bdc72385f9259a2c047cf8afd257e3efc8888c631e4e394c36183f51c824b5472385f91d6244c466d8af7259a2c047cf8afd1ce638b496392bf1d3e2b945a68b49190e2d8c9098cdb15fa2cf499b8d7721cd484e72a92131aaa303c6da8b49169631848478b771ada35dc3e1800d1d9e473c81b8cbca42737b4141856f2142296428c8d77165e4cca7dfceff16824caa81bcda50ee641ac8b0809f1c263712793d1111e4e3d4c7e18ca9198e40dc5838fbf1ea63f0c93b8e9f157a484c7cf90371f7244447a98fc324ee3a7c55e92131f3e30445e191ef1c3240dc6548cc71cd2324c21a922d192e2b9455f8b0718b631845b190f31aea48b45838bcf167639747118cc5238248647d89033182217fc21a8bc309f23c6c39f8c9709b22fa46fd91ed215543ce81882550c524d4474590cb1fc614fc7f689e721e6458c3248daf09b24c927dcc21120693efe6448e691d3e29c479e8fbf15e6334c7dc53179aee13648d889f11bf5484e7a98fc323de38645a09037179e3234662915d1c4547be7a98fc324ee40dc55e91ef22223d4c7e192771d3e40dc5b19213262e3f0c6548cc71cd2324c21a922d192e2b9462d930f0cf614fc63d8b3d2062423c7459163144a19246d7884726494c5e2e49034a4273d4c7e19037179e33148ae8e22a3df04f47cf4c8d883631ea818ce5d199940d681a9020a4c707dc9315037a06e44447a98fc320b23a7c8b89277157a40c47cf8bc11952331c7348c93245a2b946308c8d103a30441899223219640cc2ff91ef242618a49a84c8da06e44447a98fc320b23a7c8b89277157a40c47cf8c6116c632347a98fc3206e49dc55e90311f3e3a7c82c9171262e40dc7a991ef1d1615bc8888fc324ee2af48188f9f1d3e41648b8922d15ca2afc7938cdb1fc6409c850863114060544982934121a23fbc6bb929ca60b3d4c7e180c91c314c5e1899222991b484c6468f5317823f0c6548cc724ee39a46498e9f103a304412a862926a23a2c0648e19245a325c66d8fe30c620cb46f54c8d8626488a6f5cd111cf635dc23091b113e2371499291551ce147be7a98fc3206e49dc55e90311f3e3a7c82c917123de44447a98fc3206e49dc55e90311f3e3a7c6088ca9198e39a464985ff103a41648b88bc109f23c6c5728f2719b6032470c8b3b1cba388c77388ef17c62f9c6f588ef1a361cfc76f80151ea63f0c93b8e9f1952331c7348c9315ca339c55e8c611b06004416f8cd126324c4479a8d471a8232346bf81f720fa385c53d8a05194137ae8138a0302a21ebc6f59340a3df0c4c9114ecf930e062c7675031a06e3d4c7e190591d3e40c491191ef1d164c5c9828e189d9f39c46e253178d6a45c2818d0371ea647bc745856f1f8632a4663911124ee39a46498e9f15ca2afc55e905919b63f8c8138a6d2062))) (q (ReplayFast.packedGroup 6 0x2c248b491650ee62e647ad91571f863d4c8b58db519962d1479f5329a286346c68893291682180c66790d521be369c65a8fa12346062c5668acb221e44747d78f4104d606146768da921c6208c7bb4ccb95c235dc65a87c3226f261c8bc5307a2d639ec7384c31a0ca346c5ae8c30a50b343c94890d921c643528b9cd131972437c0128ecc9e9b03ac3f48de70faa3d3286ccd0921b14c3686591111d4a2f6c7298f531f863a7c79e8bcf23421d9c5cf8b9919262e8c902911f15c22c1c5b29209261a44445b28ea5179e2f6c7298f531f863a7c90490cb1e7a46843b38b9f1732324c5d19205223e325c8b9928504724c1c59b8b3d230a4ab46aa828f226e19ec66c92af1c2e2fa48dd5137979e33148ae8e22a60f44445ed8e531ea63f0c74f8bcf260e19ec662915d1c454c1e0a98ae117ee2fe47d08f1d1ada2b348198fb3230a304c9538183260d4a165b28bcf241245ac73d8e5d1c4633149428b451ce14a1633d8ae122d632d40c58e70a61b38645a08603261a3cf437b876514da2d3c942903aa61b3e84565930d198a4574711530d9a2233649588faea60f4c1c13151a195e63c02775ce23198945ce5b28bcf24122b843b98f2f1b6239747118cc50cf633647fb8a25108e45ba752d3331c5a207c8888c9722d62e7c5cc8c9316ca330c5d18ea5180e464c3b9911f15c245cc7758e9f1f863d4c7298b4f24b646847a98e53192e2d3c92d916b261a2d14738530d9ea62b8493d930d1aee32d28d0ceff1682468465a818b1ce13bae75292bf1ea63f0c94b530d992e261c4d4916ea2e7444486593331c5a207c752928d173e2e646498ba32326447c60382390ee62d9466186c307ea3bd48b98e9f1f863d4c7298c23184e32c4711930d167a39547758b651dea2e7c5cc8c931746464c88f8cc30bf2303c9568d550246003448991371c0a332c1c58ae10412164465e929d1e820a0c66e8d951c71332e8598def0cf633649574eeb96823bfa8b9d11122e63bac5d18b9f22e62cdc59e9185255a3f3c72e8e2319613bae5a08e191f864afc7a9530d95c21dcc98690b31dd637ba946cb65191a42cc6f78af315ea1d9a646caf915f61d9a8b9cae10ee63c04775c67b19b23fc40f28cb49d4b432c8888b651b7a2e7c5cc8c9317462f547298f531f863a7c7528f3d2526447c3b38ae11dd61dcc8b98c8d160a4a32646ce19191a397471151739dd629143b99111173e2e646498ba317aa394c7a98fc31d4a447c5708e9f16ca36f491191731c3234447708cca991b2d046de90b5225e3232775d111173e2e646498ba317aa394c7a98fc31d4a447c57090cb1d3e3cf45b28dbd25261d9c64b8e5d1c4642d41048eeb1c9a2c149464e4d9c322d048978fa10dee1d94536906b20ca027c5108b411a3636c48b791f71c993bae8888b9f1732324c5d18bd51ca63d4c7e18ea5223e432c74f8f3d16ca36f494987671cba388c85a8209169e2b8491191730b2206dc70c8d1b1a222d04775930d095a1bdc3b280611d9a443c84a8b611c1a3eba999d111198617e47584c07a222325c8b58b4f1c62301c7298f531f863a7c94bd2971e0145ce60c8ae12196444464b916b16ca36f45fd8bf5186e2f545828e531ea63f0c74f8f3d252645cc3b39121178a303c999877325b22d946de8c371cba388c85a859104123e845a28c80a5b32d3c96c8b2f167a2d148c292ad1aaa00348d48d7717c61f0c9768fd722de3f7c68289871ce2473c65e8db71b4a08247f586b71c014b663b98ae116ca36f498690b51cba388a999cae116ca36f429f8e7b1b62397471190b50b2208240db93331e7a2b8437b876514da018488792d9182635548d492ad22d62d3c7188c1917f62fd45fc8bc520324bb45f187c3167236bc7eb916f1ce20efc35b8d051c014b6684a918516462cf468a8faf19ee2d7c6f45333997a261c3e1916ea1b3229486c51a384721dcc5708fa1196a2b2c2ca8ffb246e33ec7d7530d8b2232361048fa0a65735a47eb50cba222325c8b58cc30bf22e7c5cc8c9316ca2e8c865932b1f863d4c95f8e53169e2f545ed8c5f18c638c476b8eb11c5a207c8c98ef5223e32347e18f53198617e47298eb11c5a207c64b916b24f62d3c7188c5f18c63b5c5ed8bd515ca2d949868987135245ba986d30d22d62d3c7188c5f18c63b5c3b9925b16222d14738530da16637bc66f8fe510123fc497e930c991b3bfc8db8def24fe42ca995d0cb22222e7c5cc8c9316ca2e8c74f932b179e481488f92090b9238645a08c8d198a397471151b796822b9466f841b236d4c364d4916ea413408c6fa8fbca65744448658b9f1732324c5d1932b2446444474f8b651b7a4a5c9468e19241249fc85a8e5d1c4548265a08b651b7a2b9464b8bf71b622d3c72e8e23216a44bc99b91851ab630349048d1b15ca339c55e86f70eca4c34887906519e641a465c91a2a413333c8c8916f20664824954527f948a1dcc5a08d1b15ca35f493f8ee19682126c77053379682346c5728ce7157a343c99b8b111f42165458e931921a946de8db8fe4a197336c5729111192e45ac5cf8b9919262e8c6bb90cb1aee336c6ba8ae52222325c8b58cc30bf22e7c5cc8c9316ca2e8c5fb93331f863d4c95f8e53169e2f545ed8c5f18c632c47188e231d623b5c716877304723f9440f88091542464c7f8911f1bde) (q (ReplayFast.packedGroup 6 0x2fdc5fc8bc3027a38649528aaf002a4bb480f8dd72552350c6a28d471a9e357480c8f430dc2013411c931119a233748c092930ecd3d0e5b292091a2245ac29f8e7b169e39747188e23198a47046d78b610c923d0c8aa8e70a527397470b8e2323824aba952c4f917862fac78d5223a66638b440f911116ca488c865916d266638b440f9111192e1b0c1fa92a52526489474f8fc31ea649ec7298f05148a08e48b58b4f1c62496c6138c231c5a207c5b28cc325de361c7db8e231c5a207c60a8cc30bf22fec5fb8b991aaa4a9c3a3839b1aee069c6e4916f2546342c9478f411ece0e2c66d928ca5df3bfc9778d1118c6317c9458e709e0b40cc5a7925b18c6317c5b28cc31e0a35dc71e928d16ca2c640d3916e9e0b3bfc9778d1122d62d3c7188a45251639c2912d11125263edc72e8e22a4473bd49118bd524494a2e5a18cb92516437a947cd95021638e2977c8ef25dd2c6611c89f1195e42cc6108deea5274a9411c90cb22da444464b8b651b7a2f546b08e531ea63f0c74f8f3d2526032470c8b191a222d946de92931e7a291411c8c15186e397471190b511de4a3c8198e3d0ece06dc8ef8faf19a233947828bfb17ea30cc5fb8b99185a35fc0fb8e171a9e40fc1cd842f1fb22bbc6b48f3a9e0b3c145a18c8096332c645a78d11148a30548b58b651b7a11848b7816d23ee42d472e8e22963340cc71e8767163227c4230916e963347c485a8e5d1c4547c64778caea3ef47dc8708de1192239c2947cb651b7a397471190b5186e47dc7828b43190147de5fd8bf7173235fc0fb8e171a9e40fc1cd92a8a54b432c8b69111192e45ac73d8c0717aa394c7a98fc31d3e032470c92a5168639c2952cb651b7a2f547298e5d1c4642d4952903308c223bc6888c971b622d3c8fb916f21be10ec4f8928ea54b325c8b58db11cf614fc36e846123ee4a945a18e70a54b325c230916f254a2d946de8e5d1c4642d44778d111a363cf45a790df23e2052c279928f19f6443c47985951bd147c64778d1121be47c442c8b19212a4ca2952d16b169e38c460a92a5011e357477d53299a22305494d8f071c2e353c952516da2da29148889329179e2f6c7298f531f863a7c8c28b2316ca482468a8f3d160e432c09e8e191a362cec5a78b5f1cba388c66291c115ce491c65c91fea2db44449948bcf17b6394c7a98fc31d3e46145b292091a2a2c1c64b90cb1b6239747118cc515ce33648b6911116ca4ca45e78bdb1ca63d4c7e18e9f241239747118cc519b22b9c5a38c9722d62d3c7189185164634548d08f3d160e432c6c3813d1c322cec8e092b11f5e4ba47b392e715ce25040a8906318fe491461a83e710b245cc7d452e79f662b443b392e716be45428b6d033027a386459d91c125623d9c4f884d922dd4ca689b932920664ccc716881f2222325c8b58b6522da4ca481990cb22222f547298f531f863a7c9118d150192386459d8f3302a61a9c86d4f3396ca36f468a8f3d1cba388c85a88ef08c23cca8b6cc071dea054c65d92971f863d4c7298b4f24b639c27dbcb651f6e36f289bd3331caa461465892251d3d332e35390daa52f3a7c94b5329a66638b440f9111192e4ca47e18f531ca62d3c5ea8cb124b6301c72a8b651dea34540a9916b19962cfc7385329a196444476a8e9f2446394c94b932921963a7c0649296a653386464b8b65230a36f49949137167634540a990db22da2d541828b5f22d62d3c7188a45047235844778f05252207dc58c8e171f5e3d046728cdd1b2a334416689e11d02451c8ea846122dd44de85a8e5d1c454ca668a8b651b7a3cf472e8e23216a23bc2308f32999745ac86d84c51ce145b659d8d1502a6436c52282391ac22d946de8c372606397471190b511de3c1486f929103ee2c6470b8faf1e82339466e8d950502334416689e11d0245b45b691469d032fec5fa8d691aa6381a799cc9722d636c45a78e311676346c59191f722de437c922814b065a13cc83290db221e1a445af8b55166a46ac479902b1c2619c47664fb7a16a2bc46624b6796ce3eda865d111198617e45b286c321962c24799916922ca1dcc7588e2d1d022b8466593290b92450c5a08ccf125a45ba994cccb198617e47588e2d1d022b84584916922ca291436782390ee62dcc5b78b0115fa2d948af9329198617e47588e2d1d022c248b4916513922e647ad91571f863d4c8988b491696060c6079137167a39546aa92ad1aee003477790cf22f236944c38e12a26f330c2fc8eb11c5a457c7408ae1161245a48b281530ee645ac5cc8f5b22ae3f0c7a98db5226244dc68a90db098a39c289bce551aaa4ab46bb800d196a3bbc89b50cba2222e7c5cc8c931746432c7528bdb179e2c1c7298f531f863a7c9028f3d223e46843b3930d1bc64c342e48ea49bc738646f18b4115c23cf464b916b0ee61bdc3b28e7b221e2d3c81d8e31083630c47384de39cba2b845a08ccf1aea325c5b28c3717ee388c662912f1bc63e846c6828303162b34819930702a6486c8d68cd1230a0b346ad8c0d14a64aa46408ee5250245ba665ccc30bf23ac47168e8115c22c248b491650ee63ccc5b283f51c82453c66586b522862d046678a2122dd332e66185f91d6238b47408ae1161245a48b28a450d9e08e43b98b7316de2c0457e8b6522be4ca466185f91d6238b4720914f1d02) (ReplayFast.packedGroup 6 0x39546849179967e131486d4c4b967e436a65dd197154a0eec7cb5165a27a39846458e2922223b2c8558e53169e38c492d8f5b02a62e9c6318c5f184e308c5ef8bdd17b62f5480a8c931a561d1c2bb8e691226456c71a8e2d1b063ac42fc8e4522ca494c6b48f8b1a8a34cc77a8e71197638cc60a899915de312c7c851659eb634844199216a24f06ec90b505b810646f2829cc1104aa18a47044b099cc238a45a78e311eb6054c5d38e2517b62f5497d92431dfe471c7228e2d1976465a921cf5b148a318c62f8d0f25154bee6458f5b148a38a45d38cb118c6317c5ed8bd51caa38cc8e391971a224a2a729ce531c52444476590ab01ce4bec2ff8303059a490a729c4f9191644f48888e290c1242a47658f5b04722e9c6328c6318be309c6118bdf17ba2f6c5ea8e531cc217fc8888e291d9631946318c5f1612360c608881d169e46e4855925b060629ec8b48f7f08da0c8c06b90531b9e416c6e4908d1e3630048938c2718462f6c5ea8d69267e35146998f711f223eac3ec9164a24f494c8c58e709ca740546498d2b1f961d1c2bb8e69122638d46c189d5187230448dc916922b638b47588e530bf2494c7238d69267e39046a28ce51a66472c7c88ef51c6612d49788d1525d23942729ce61169e496c7ad918b1ce1456e6de8e29174e2f6c5ea92549eb739846318c5f1dae2d3c7185165988a18328c5cb591a42462a8b4ce61169e496c6318c5f1b3a18dc9298e711a422d648804b09a2223b2c7149243060642aa97dce29174e309c6118bdf17ba34ac48982cd1c69490e6138c23248638d289fccc30bf22d946838d111c06408c7118fbc958b1d147b851cf981e473a83bd0771d3239fc71a4f9f9dd23e7a8abcdbd257e388c85e4c979e72397c3044b9d9dce42f46de90c3027a2e72768caf115f242f46628dbd01922e72643d0591d3e45c2730c3e31cc230bc6438ed1222242ac7654e61990e3b448888e611d953d4e5ed913d17aa464a778ca91227b207c716913d19163bc2643cc871ea63f0c64b922da2ae48b2861cac3157e29c456290c29d5b2e9c61b8e5e974f2e9c7569110a4e732a4663926aa3732d3c8dc513b95ea2bec89d9128a57f39747238efe9f0b3e144aa8f7ea19742a43048c83098a30bc64051118d860fd488890cb257e39045b2927325f644fa939cb6524e604f48a18b0922d245944e48b991eb6455c7e18f531c82456c66185f91d6244c45848bf5186e2fdc5fc8c110d2e394c72a86dd224e4a928adcded22b613648bc515b887627c48ad5127a24e1cfc7158f4320a149ce72092fb198617e47588e2d22be39048a78b6524e6450c584916922ca29145cc8f5b22ae3f0c7a98db51a2245a48b5846122f239c40b68f309ca73444584916922ca054c8b58db51676436c2628e70a4e73904939516d95ce337c8f94f4380c6098a893cc591ac62f0c89392a4a57f4afc7a1821121954afe8888cc3257e45b477f8e9f1f863d4c7298bd5180e27240a98c9722d649ec5a78e3118c6317c6138c231e864ccc716881f21962d945fb86c307ea40cc865911119864afc8b68eff1d3e3f0c7a98e5317aa301c64b916b24f62d3c7188c6318be309c6118f43266638b440f8b6517ee1b0c1fa8d87226e29146588c6318be4a5a89bd137182a356c7858dc30e8e35dc3228dc922de3b6c26e921d0b5a02947595033a066332c89b8f0b0e8e3724322916f08763c548cf9203243a37bc26e86b721663c946d78d331b6619c47b4912b1b2a475c9294ccb9a1e2cec6655297a2d62d3c7188cc30bf235dc322925d1e2a45ba8b6cf43053e432a95fd2bf1ea63f0c8b69296a33f0b6c12c919ea4cb2d8493252958a7e4a5477d8c5b241d45b67a183132195488e6938c1ca41b3364573843b13e228949068b869e873d0c819911124462f3c5ed8e531ea63f0c74f91a116ca482479e8b07219645b464b916b027a386466893111a9e35745a78e31230e38f43b38eeb238245747114eeb84723bac2128eaf248e3c02988ccd124462f6c7298f531f864444865916d1d3e2d949048f43027a38648198b07182a4c445b28bcf24122c1c5ed8c3717ee4c0c6d8925f2526397411c8d9d1c462bbc66291c10e8e0e6c66c9247203e3b7c8d88b7b14de45f42129146a6234c448e0915d1c454c465ed8e531ea63f0c88890cb027a38648198c9726222f6c7298f531f862f3c8888c9722d627c46cc8cc522ba388a988c4d922dd461e904853f1b5e4a5477d8e5d16c2347c7118cc523822b9c66c8649230d33469118bdb1ca63d4c7e19111219645b474f8b65179e48247a1813d1c3240cc8d08f3d160e325c6688d4f1aba4a4c98882391c7a1d9c6bb84d922de27c4775cf4123620e2c66c90bb1dd54c468b58b4f1c6214fc98888331df54a4e8d08b6524123cf46d88e5d047238f47118767198a33649494cd1982a2f0c9768747179e46845b292091e7a2c1c5fb8aef1b3a497c988823901d638f43b384d922de05b4569c43b13e23d045698f58a62345ac5a78e3116ca48246888b071cf6397471191c11ce22d745a187a522aa39e419690a50b25497e5b292091a22468479e8db11cba08e40758e3d1c461d9c66291c119b2497c7d781e510122b4c6f34f43a4462f6c729916d192e432c36e9111179e3d4c7e18e9f23422d949048f3d160e2f6c60a8bf5186e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c47ad88cb0c1232c46318c5f257a2c8472a8b3f16b23d0c929916521523c8431385929e872cfc0a98d1721b5459659092bd2492459418e8f42964339848888e290c122c848548bdf249238b48ad90c317ba37e46498255182a32245a78e311eb629145d38e2518ca318c62f8bdb17aa2f0c198881d0c524d4478d80151bae377c8968c951a06465c6bb928b1c7a3a22590ce61249238b48b28d95169e38c46bb8b20a57b39849248e2d22ca36547149111169e38c430492bd1cc2318c62f8b4f1c6224645849252a57b42a46bb8b218c4e317c6318f211eb627247148ba717b62f546558b21144a46f2584cbdf249238b48ad90c317ba37e4649916517b62f54270831d1aee069c5848d5d257949267308e291d6217e472392491b9e39ac8888b4f24b639c48b28d951c623b2c7ad82c10c12318c62f8b591a5242ac6148e451556462c880916924a6131427090a91b76460c5384dbb991638a45d38bdf17ba405464987471cd236ec8ad4c299a522d644618f31825e4402924ce611c5244445a7925b1ce23ac42fc8e471c623d6c465860918c6317c6c68701066213e478b90a91c8a3c840978dff00b6449c6d98d251b5d373e7308e2922222d3c92d8e711d6217e48b28e310c12318c62f8dcf1cc22d3c92d8e7122ca36547188f5b073a232c6318c5f1e4249247308b4f24b639c462f8c631c623c847988eb10bf2391c72091651b2a309c61185d1028625cc6b48e451ca214ec6148e991f2635147308bdd1c522e9c5ef907914e2375c62f8c63169e38c47908c6516a22d6483e91fb182a26645d64c299eb6232c0758c29184a09fc0dd812f1bfe32746cf8d85048e362c78b5249a4a6189c7628daf123249246d94dcfa1521d6c1f692531c8a3d6c0dd918a980f1c346034f319cc238a48888b4f24b639c475885f91c8e39048b28d951c623d6c4e4860918c6317c6c1815d1c8a2d648c5812f24a644043ad89731a4a42a47288daf1e4214ec6d980fb1aee3da27c3c4dd1cd5460e1d48ce309ba34a47604e899c8a3bfa72ccd5b218931ce671801118e53be67ad8c6318be26447629238a4f738f46f64c739a4623e463951659cc238a48888b4f24b639c48b28e310c123b5493d8ef91b1a0cc438090a91cb2398462f8c631c623c847ad88cb1daa3f0c0978dff224e34a46928e891b5e016c6d94e599bda39ac72c8f169df3398493d8e29169e496c7388b5922ca38c47ad8a45174e32c47118ed518c6317c5ef8bdd17b62f5477c8e61169e496c7388b5922ca3d6c73591831cc249ec5e18f87169e496c7388cb117be2f74262812f1c8a17e47588e2d1caa456c60a8d5d218637e46498f3104aa375c00a881d1e35460e55591829df3391c6f685f9025e3ac4716915b218637e46448ef7220233d46bb928b257e0a7c65d4e5998be318c7908f5b1392499426e8daf1b661ffc6bb8e12a4f739846458e2922223b2c8558b4f24b639c45ac8f8722ca3d6c5d38bdf17ba18dc93d8e611c52444476590ab09f23e1c31b8e590bca2d3c92d8e7116b245947188f5b1962388c6128c2314e217fc1818f7f08da382c77c8dcf1c4235dc32292fb2486131495f8e6b03b2460a6e7ce611f0e38a48888ecb215618dc2ff84f906063dfc2368e0b1df221446e98dcf169e496c7388e590bca414418c8745178645943048c6318be42a472484f91c52444476590ab16b23d6c4658cb11852309425a8c451b164ccc4e48e411cd63c5c728869b131e238c6bb8f68a667391c2fc8eb11caa2cfc26286270b2539267848f49182e207478d527ba02a324c3a38e6922b638b475885f91c8e39ac6948aab220213146ddce33182a357436e90c49df3357477c50519cc238a45a78e310c12318c62f8c251846369479090509cb338a45d38bdf17ba399469585ff06063dfa7c3ce6118c6317c5a78e3124a6496c73891651eb62f7c5ee8f871cc2318c62f8b4f1c62494c92d8e7114e23d6c1d4918a9f0f324c734915b1c5a3ac42fc8e471cd62aac8c550519f6a42a2603cdaf1ca718bc6d951659cc22d3c718925b1eb6318c62f916514e2394c9298e710752462a729ce611ad245945388e2922223b2c8558e53169e496c6138c25184639c46038d451aba354c6af8f8b20a20f3c25a84451cb23e1a603cc071b92309c6b48c231f16339471a8d8322ca29c47ad8ae51fc9301e7308e2922222d3c92d8e711ad23b2c8558e5318c6317c2bb84df180e305c60a916b1e9235dc3228b08980f39842bb876b1c5244445a7925b1ce22d646b4916514e23b2c8558e531c623d6c0a98609184a308c6038d9d188226646dd8da524f6137c6318c5f1c9149ee7a18eb10bf2391439d91fb220242a467a83311c42312c6bb92fa980f398426f85770e8e38a48888b4f24b639c46b4916514e23b2c8558e5318c6317c5d68f911ee212d44128e4920a13cc66588d9d098a04bc72285f91d62395460a8baca2d736ec6208f709e873d6c0a98e29174e32c45ed8bd51c5a39548cb8d15189547ee6458f5b119638a45d38bdb17aa14ec8fd8e33197738f48cb4e49853e19147a4505196b23d6c82885f91c8a1cec0978e4919fe4402724cb591eb6054c658812f220233d46258e551c92322c7ad82391c522e9c6588bdb17aa39547198cbb198139267588e511c9217e2828cf5b02a632c47118eb11c06) (ReplayFast.packedGroup 6 0x38947308e2922222d3c92d8e71168a36946588e311d962e9c6318c5f17be2f740c58943181a39a46ce891924a642ac6ae84e123961d1c705901508da3a32712ce45025e0d7c734cf5b11962d742c94cb1991639849249111169e496c6588e691caa38cc758915b0bf23e7c7388b451c4a32ec7308c8b249239a4719915b1f3e38a45a7925b1ce22f7c8618bdd1bf232247ad8773174e2f6c5ea8dfd1cde45b46514cbb9c8a36345ef915b21862f746fc8c8915ba3d6c3b98e29174e18245ed8bd5196a2c447378ca30f12250c8544e25991639847148b4f24b639c45ef8e691c66456c8618bdd1bf232249248f9f15ba32c472a8eb10bf23d6c3b98ba717b62f547128c8b1cc2318c62f9111169e38c465d9253196239a472a8eb10bf2391c719915b24923e7c74491689c4b39147128dfd1fca39bc66f8ca2a2d339845ef915b21862f746fc8c8915ba3b546498e29169e38c47658c27184642ac31b91691b0607645d78e6b17420c8a8b4cbdf22b6430c5ee8df919122b747ad8fe522d2372c82d4eb796b63ada712cc8b17be39a4719915b21862f746fc856f191132ee6458e6117be39a4719915b21862f746fc8c89169e496c7ad83a9231639c28b4cbdf22b6430c5ee8df919260c0c6448add1eb638a45d38bdb17aa45a47138f7f02d2465a734ce69075232ea734d13d1cc23a249248b4f24b63d6c0a98bdf17ba2f6c5ea8c8922ca39a459e8e25227a2f745ef8c891cd2456c7168eb10bf238a49249165167a44447ad81530ee618245ed8bd525fe39845ee8bdf1c522e9c53890150ed649248b28b3d22222d3c718925b1eb6232c3048c6318be39c42628b5d0316164c8288f21128642a297fce450d4e4bfc86d90a91a1e26a48e34e259dea345486d84c51ce12cbe13a90ce9df3348418283a922014d3e6af8c27184634cc9a7933e99773d6c0a98cbb1cc22d3c92d84c51ce132ee65d8cf51df2054c7f28cff19e6440459790da9df32cb486d4cbba42e3d6a945cae523e633fc893505b984e308c6728ce31f1639aa76acf5b1ad239ac67181d91fc94bf67308e2922222d3c7188f5b119618246318c5f1b1a2d642c98f21128642a28bfc8250c6e3c22744ce61169e38c46318c5f1d12494c8bf92fd227a33cc92491111eb61dcc714860917b62f5468a8ed51c5a3ac42fc8e4720b63bd418e81430d7642a47358e452516459459e92fea0b7391c9248f5b17be2f748618df91f3e322456e8fe503b239ac2e8873b1c893b5692491111eb638a45d38ed517be2f745ed8bd522b6416c8cb90c31bf23e7c0a18c8915ba3bdc7f252fd9cc2322c6318c5f169e38c47449253196239547198eb10bf22f7c8ad90c317ba37e46448e291c8e3d6c5d38bdb17aa4bf48cb8cbb17be456c8618bdd1bf232249088f5a997739ac2e88e3d1c894bf65ef915b21862f746fc8c891c8e3d6c0a191811cd54a2e8c08f5aa2ff39846318c5f169e38c4744925322fe4a2c89e924925fa459465d915b1c5a3ac42fc8e471eb62f6c5ea91811cd617440a18e451c7a3bd2945ce61191645fc6318c5f1c5244445a78e311d12494c6ca92491eb603ac3048cb117be2f7472a8e331d62456c2fc90c31bf23e7c7238c89251642a44c38ef91c8a174471252fd9eb6054c59e90da99773d6c0a98f9f167a436a77cc56f1d5545fe645917f1cc2318c62f8e2922222d3c7188e8924a6182477c90a909c21a9c72285f91d6238b465d517f9c6632ea77cce61191644f46318c5f169e38c4744925324923d6c11c8bdb17aa3be465d8e611916318c62f8b4f1c623a249298f5b17be2f747168e331d6217e47238e4116ae1a9c72285d10d761ba47358e5122fe44f47ad823917b62f5497e8ef519ba4ba28bfd0c31bf2322456e917e9df33e7c8ad8e2d1c663ac42fc8e471c8245943538e450ba21aec3748e6b1dea394467192f125d145967a98bdf17ba29c4590d11f191132ee7308bdf22b6430c5ee8df91912318c62f8e2922222d3c7188e8924a63d6c5d38cb117b62f5465d8b570d4e2c8265dce551d6217e472391811cd617440a18cbb1c893a2664592491ea62f7c5ee8e891916365492491111eb60b047148ba70c122f6c5ea91651d6217e47238ef919e6345c68c8e33232e456c7cf8add1d2642a46398e6b126647cc7224ef9991636548b28eb10bf23be47308d95169e3d0c7184ef99c663484730924922b63e7c56e8e291c8e39046ca9111169e38c47ad839d05822e9c3048c6318be2f6c5ea928b215231cc7628ef91cd636bc7ca8e671b662d5c3598e271ca205e48cb4e8994e23224734911f22b638cc59e8d171eb6054c18290da9d272b747238f5b1096085c7228e931cd54a2e7238f5b25163d6c7148ba717b62f5471e9181232e085c735528b9c8a0fb4712d2111cd545967308b4f1c6232c47a18e54a49339845a7925b249239c27a1cd171eb60e746318c5f1a420c147ca8ebf170636cc6d78b7d0752440282dcbdf22b6430c5ee8df9191236547ad82391c522e9c3048bdb17aa138435d90a9232e336c68a8f671e0e416a590cbdf22b6430c5ee8df919122b947ad8e29174e3b545ed8bd516422f7c8ad90c317ba37e46448d951eb60b047148ba70c122f6c5ea8ae5257a465c18e81432152460c7354b21a57a37b435d9196a57b336c7f252499cc249247149111169e)) (q (ReplayFast.packedGroup 6 0x4b246518e6f184b2f645eb935298cb20245508e129c6b309c7384c23a2222dc45b58ead22ee36dc71d84951dba0c7462c8d65245d309e5988f5396e22dac62e8db6966336fc5b98bd524920fd47208e46a37b29c4894926b259246f287fcc37186642aa8aacb5d19e62b9c8aa910f0cfa43fc7f9515595ce2d746798cf120d241cc7fa860721ff07940834fffa1fe3ffa978cd1b02a6054463f8e7b10b22d3c7188d8925e243fc6bb8e71168639e45ae915521ba33c42568de915ce2cc2640cc811aca3164133849523fa1d1c44485771ee63dc418e887b204242f472a91cb23d63ad2975cdbd1f3d2cc66df81531cf64584576919307ea390472385f91d6238b46c4894119d640ea978cdbf02a639ec5a7916115da464c1fa8e411c8e17e475889411d9a2d847168d891c6241b46c08e711cf24bc4573808719d62cc467a900ea5e3054c5a7916112823b345b08c7f1b1243fc0a88d1b168633a46f44cb194e249ac96491989903357c6ae90211caa42f2675ce7b1d5a2be46754d899b7e39ec8b08aed23260fd47208ead22763ba2935cbd917ae49aa576cb4f1c6231746308ed699d744a48614b6998b63aa47184f5f86264662629c083249d2dbe5b78ec51cf6464a5a6cb49169a14626eacbdf24732dbc5b99238a58717fc9615011a02237546298844a4cf244c1649266a3732d2c5a48f609bf337e461791b9169e38ec8a4919299c31f246708ec0a4f30b3493c4f3995ee2bf479c4ee392be430c771529f99ea4a7a598cb31165a3d7a6f8cd7519ba37c2667cb4115c2333a8c4cb410b364622943cd2103764a1a89ccd5b182a44e2918cea124614b1e5808b65258d445e5b491169ef333ac7bc511995da4462885cb69221544165e5910498a7314c5df8d88a15737e464090aa9cbf37e472f90aa97ab32043044bdb9cbe18227dbc9f11e813d360fc8f4ca68730349a1522b85b648aa6e1cc151b8533565708cd4a53707dc94d516395ca458a8bdc447189538965a28e249977180c65d521f99c2487a962cc0d25894ab660992ac9bb32d846ec4f5d877e3d728e5cc0d23952d6e5ad917aa2fb354c8be4ddf982a377a911c46724454a2e353928aa54f304c9534e2795ba389a890cbdd224146b659d91aca28336048a0512d982644b28cccfb723312f765ee90c2a31f3ba48c752c99dd24b22714c6a7224d496e7dd925b216d47ce56f80cf1b631e247f84ba7974e36c41ce89191f2934fe69f8f88a4ab49546de4c9997922f2c64c4ed5a49218246418db7185e397a62fc53f22c23a8a631d165198a3ac472a516595e23ac472a8ee69eb70fd47924df99d9644466df9110a1730b6c12c816d2172408a5eed02315e62be485cd0b924b72f3c8594e33979e42e28f5cc0d1a9e47aa812d067093947463d28592992f344c86b4e5994a6396272bcce91cad49660c585929e7342cc6f74ad795b62b5c7fd4ef996be3be25efcbdf169e3ce46418c2f24b2325a91acbdf1e72325c8ee92351cf5464e5ef8c96a6132f7c984531397be4c4a89ed13d23252ce65ef8f39169e182459c8c4f1cbe39ec0dd91d11a4a44040978c809c9f2f7c57e82db1c9d3bd689e8ef49cc32f7c3618e4f23b642a2738ce711cc145868b08e609de33bc48124be197be2f827e7cbdf1f9d41365ef904ca16744f48594c8b991638ca7e8cbdf1fa1319e5ef8c669fbf2f7c7ef4fe197be3f8280fcbdf203d3f4e5ef8fd2a16f3bc485b501797be405a924cbdf1e7142e677890b89c6338c4730515b9a1e2cec86d52839cc239c49348e3a995b345c6564b6d8e4e39ec0a98cad1c762db45b8914697bf2f7c6bb9282974b2aac5d24cbb96822b743b98e27154232d25efcbdf1cc232ec2fc8eb11c5a456c9248f9f169e496c0c58e7097bf35dc7308b4f24b639c465d85f91d622f7c716915b21862f746fc8c8924923e7c56e8f5b0ee62d1465a4cbb9cc2492465d916515ca2d3c7188f5b18c6317c76a925323e6398489e8c6318be38a48888b4f1c623b549298e471eb6492465d9165230239ac7cf8e41047218245ed8bd519620fb4499861521523bd472892f119b64baa658d13d19622f7c7a98bdd249232ec8b28abf1e6e324c7238f5b230239ac5728f9f184e308c5ed8bd51c6a492465d83a922c938d67f28cdb1dea356c71a8cb11c522e9c6328c0d16ed38d648982cd1c6947ce722856f23e633fc9434ed5a27a391c7ad9249197645948c08e6b15ca2f7c7a98bdd157e3cdc6498f9f19622f6c5ea8ed5184a44f46ae8ae51a723d6c6138c2317ba2f6c5ea8e3d23e63bd46728ced12be050c6028f8a984b391461288ff0ba214446ae8c27184634cc9a7933f176641844894c259dea336c1d48fe4a0c33a548634c05922612fc74a8e371f122ecc36c90571ef230148304ac59d2a2b1265dcd771c5244443048cbb2152261c5708c251eb61dcc65a4c259cc22d3c92d8b451ce132ee7308b4f24b632ec5a28e70997739846bb8e29169e496c7ad8773174e2f7c5ee8e71197641e45388add031632d2712cadd06be32d265dce61197639141168b4f24b639c47128e3118c6317c6128c230316250c7da84e124a624647308b4f1c62318c62f8c25184639a4603925309c24bf47da4cbb9cc22d3c92d8e711aee3d6c3b9835f15c232d2603cc6318be301a712ce611b4a2d3c92d8e71168a) (q (ReplayFast.packedGroup 6 0x307484a921d1eca3fd42b58feaa2bb20cc7554eeb9a3e2d8467586b71506023c804921d1955461e66d8ae50ade409a64fcb61193d37066aa91cf1b82472a988cd191b153346784920f8b5e397a87ecd1f2055373e68a8e8907ea39047238e7b1d5a480c77f903514423a241fa8e41240624b495f8dcea6673a241fa8e41266546d6270875b23693e9e08289f11ed14cce99991fb1bda333476d8e5c96372c54709849316363ebc7d34b1599562c547b04e999ee231bc7c84ceb9d120fd47208e470bf23ac47168af319d5301e73d8ead1d120fd47208e470bf23ac471690bf180d445e9788d0f098a43a283ace8907ea2d3c718853f1a0a35a46b28f251b5e119c8154ed7969e38c417382671dad307660e911720e944ae6ae91ca9a9735648e752e1a02637249704cc98ade14fc5a78e31252a2da46d78d1f16c220cc66450e58a7e2d3c718929516d236bc68f8b6110662a0c35b8cc920154a564199295233e1dc294ace7b15da2f6c94a8d2110661a145af81bb221a0d5465b5295a1524a54690883321ca2e0c68c9203106634845c192951a9636ea872ce7b1d120fd47208e471d5a10949018eff257e40d4711892d1442466294acd211066368c5a78e31252a344c7bd8b8d16be06ec88684f31aee43827a7c8331e9e4394419919f0ee1439697d8cf51e9e1e943178b5d10663c645c481bb221a27a46ff4f4f8f4a18bc5ae8b7118b22dac4198aed1cf62f6c6c48685084a128c8548d210376443488d91030ee227a452c801709d2164c6ff8b2d166e2d0c02d8b891cea3d3c7bd85191a064394582912b1a723a648388a709d33372c6dd8e991f86306c87e51d79d120fd47208e471cf63ab477f9157206a19147cf512b9cf63a241fa8e411c8e17e47588ead1a2e395485e912b2041352e538856f15ca20cc5af8c9aa33f2d7c8cf4ebfa20e1d1a6ddce8907ea390473d8ead257e455c6dd4b839f2a2e0c75f50fd9ac63a241fa8f251ad623a469990f921f643f46a58bcb125a28845f08bbd17724222895c92d14424662901ce7b1d120fd47208e470bf23ac47168ead13521f0c4239196a33f34840dd910ca5f718bc97d4f159a420ea4886521d9b124584082921c99973a241fa8e411ab2357495f8ccca43b020c81d533395da39ec9994e25a0d62b946c491612322389481d8b0b20e144466ba85c919654c866df9320a6a336fc9a8513b9b7e44ea643cdbf190d432e8659110a2af36fc8ab52bf9b7e4afa61ecdbf187949de6df927696ef36fc5bb52d59b7e4b52991cdbf264541666df9058a3c736fc8f151cd9b7e473282fcdbf20bd41e66df90789c2b36fc70a50a9a15244428bbd1772221391e6df8e469fb736fc7ed4ef39b7e3bca80ecdbf2039422e6df908a987336fc61c4fcb9b7e3f2a695cdbf1a5539166df8e44a02b36fc80a4edb9b7e3a7a70ccdbf1c3136ee7118c251b75301e6038e98a2df316488352979cba388c7364c1b969e306c7185137a20a406a819c7851f3d4cce31b8e5e9c9323e473351af981a257c8d752438a22382297dcd211f29388661291989b17023c4c88d211f2930ae69d8c2a993b2d3c71886870c223b5a8fdcaed1cf6266472f4c2b8e6e30ac83ecbc71796406a7c9ce0b1fb94a966df91e3155e30449524e999b7e39ec7568e8907ea390472385f91d6238b485f91972046309282dcdbf20b536ee73d8ead217a46646de92c89b9f388c8cc4b0988363e2a7a1caed1cf63a4e0cb8e5ea5d336fc73d8ead1d120fd47208e470bf23ac471690bf1f763e7c6b88b311e432f64828d11f19254bfe88687709b9736fc73d8ead1952331c93b9352a0b72f4c5e8905e974336fc5ec8bd720bd456e978915a9d132bb4744516999be09649274c7b8cf631ea744ce7b22c2464a987d0bd1cda36f4810930f1f3d46364a0815124d7443c6f451659caa42f46de916525923312890d0bf20464084890926b23194bf66538c07a0464b2256dcaf315f23e2a729cc5b18ba2d3c72f8e631ca638ea611c4d908c246628bad17522212f766df8e469ae33e7c92a913d1b71309e6df8b5d257e3bfc6668cd3167e12740c58f9f22ae36e65cc8ba3223e36e271acc831b6a49228aace7117aa36d49244b3197ae2f44717ce2f24a940a66df8e9f1bba49ca5b8cb7116f6317e76b8e30960743746df8b91095a2dac68d8b03148a0cb42798e7b1b12317c8528ead1ce20fd45ae81071c8207944798e47263217e46738cfb1d6240a471691bc960744445c885a7095a2dc45b58b7b1a364a4465c8cf51a0633c46798d111a262c0c5988af5249e2b9c8aa8ff11ce243fc40489eb1ea63fec5ea9115215238d42fc8eb1220636746db8c811c752cc66df88cb16e62cc45998ae511e6041c73890ff237a38b47588c270bf12cc65988b5d266a201c7fd8ad71b3a444c7f58abf158635c45ee8a7100ca308c8de8fcb1c5a322c74191eb19812cc65b98e7121fe3d4c59885f91d6238b472b91bd15b6444c55f8fea960736fc6788b6b16e639ec6c48c5f1ce20fd45ae8e411c8e17e47588e2d22aa33ac5818fed1fd6181c88e810711e641a2734cabf157a2dcc16d82591fd541867388f5317a92ece71690bf1f7649545ec8bd71926136479b51659caa459485e8bd917ae36f49a9534f9b7e1d1c1cd90191dbe2ef464c9014980b370c6f64f8ba252) (ReplayFast.packedGroup 6 0x330c5fb8bf9257e3bfc711924d1c2e37e433886950ad637cc6b692ed0a3e098a948cead1cf6291466185f92522381c7018ccc974f35dc5d38cc30bf23ab47588e7b148a3eec6698fbd1dfe4a4472a4ba7986635945d18b9f04ce2e9c26c8bcf1d5a39ec0a98ec307ea39045b28cc31e7636e495f8eff1bde333479e91a11c2e482459e90d918f61d9a5d3cfcf17ce316487c4bef969e30cc7568c371fbe35946b18e631b6646ec6bb85e5001a39ec11c877316ca330c5fd8ba317ea2e7c7eb8ce517c63f3c5f68bef1b9a2e9c7de8cc51f762bcc57a8aef1dfe385c7ad8267125a136490490c11b721d6c4748adf1f6a4abc6c68767196a2ca47a24f5b9d5a46ec619800d186e3f7c5d18b9f17ea358c5fd8d651fae2f8c7e78bed1b9a33945d38cc51aee39ec927917695df35dc7568e7b1e76493c8bb4f3b9aee3ab473d8a45125a136489f8db9168232e25d3cb4f1d5a398c6d98d771d860fd47208cc30bf2388c7018ba7169e388c5d18b9f1d5a2f8c7e78e631b6635dc73d8a451d860fd47208847125a4afc89f8cb9168643fa5d3d177257e341c7034dcd8c22303c8674e07969e3ab473d8a451922169c87051bb851e30cc5fd8ba317ea30dc5cf8d5322fa3f7c6b18d651fae2f8c7e78be9237545f661986f922f939266a68b2e9a47348c7244b6d9a262d0486f51b38ce246cc43a8f689ca7346491fc4251f29421e32490f59a3e43d2619cb4f1d5a38ec61990ff210e394c91f5087969e3ab471d90ff210e24647568e7b11962d742c98aa12315421e5a790ff1d5a38ec5a2908716da381c7e15087969e2cfc5a28b43166e246476183f51c823ab473d8cc317ea2fdc5fc8e19257e3bfc7e18ccd19a636e45e1918b250e2e946c188091bda3c9475b86dd1b6e358c62c92ed1ad619d4844874724ce35148644c2d908e1f0c6b84e07969e306448c8ead1cf60e744658e631d860fd45b28bfb17ea34848c58ba51b062a844048f251bfe3adc6db8c5b1ad619d46d98b891e323dec6ca8d031a32381c6998d351de23bd409e8db896db3ab476d8e5d1c46360487f8b6d169e3ab471d8d1916ca3b6c70c8e5d1c463ef4888902296db2db45a78c0f183243fc7568e3b17ea30cc61b8bf717f230b46aa9087001a37347ef8ba718b23cec0c19199178a40645774ba79a422e9a5b6cb6d19992bbe3a3879d15dd37365a78c0f1d5a316c2978db71e76347c5d34f3b9f7a2d9477791772222023c81150879aaa30cc5fb8c2d1d2a421c577caef254e3cea5f0cba3186e2e7c8e788471fa62f846338c591aca373274ccd4b1ab22a9c7218e989bf342d45e78cc49c67471c716912919863bfc72e4defa38e38b48d38def19863ef477f8df4a06729c455f8e891d863f9466d90331916363c12a895f216638cc7cf5033a25240cc89951499c6245246fc8c832491438e4c090e29fab34e46098fd496cf39845b38f5a9da32d3c76a529f9c622b946738abd148a14fc6d78b6126314ade60692b69c632d3c718502f9cc22e0262fcb4f18bd442e5728abb21a2280c1d49026a5e3345466d8ce7157e2aec68d92f116764d048688a0322164a7c8174b9d9da22e7298fcae1263d47fe570898719694ca65de8bbb04c54d4e6548cc724ee4d4a8fbc9871e8940fe705846d1f052c664f391bca37f46fc1898e9519294a3688e8b3496272c4c86f528f9abe050c7b852ef9686437a589cb1321ad3e3e79b8c92a5c3372480992e11cfe140c7c74f0597da433a912c41722dd42ee2e88f709b8f3dc46e38f8c9b332cf44c392409c4342f46de92c91c414a4e33a916e965f303c597507f84ea41fa63bcae1100a4c7a6c8c5af05ce3c226c2c2cd1bd94d0e66d80cf01062b8c7f84e979aa604847b94cb397b22f5c6954c1d977a2ee480c4c95972a2e5c7e74e5b9c0a433a8a6cec311860764722914d22412b0671a8e5e977f2efc5dd8ac0a6073a245a792871bf2320c718914924912c865388bd917ae2c82975d0bd18464baa92fc53b0a8a37fa74ec6371c6a2d3c7188e5f18ba31846ea4eed9a0e07dc7764b17962e42a45cc8a71217a288481083a91c4d2c5e898924907ea2e6453890bd179e3b9c93f9181162e278474e8f251c4e3f0c92f9020962f29c456e913124922e645e78ee7100a1dcc93f898716222cdc7a28b1f162e29c48c083f51392316420b93031fca360c6328e9d101236946b58d351ec6396c6ca8c94962f132458b8d6d07ea3074538913124920fd47208e47173242f46598cdb1d2d32ce53883a91fc930765e28a71230239047238b99217a35844e480eb04723d8c7a08809204230746598e191dfe3f0c6f690311e4a3acc7ab8eab1a7218a49a18d5b12be36146ce9057235e1d1c1cd8e951c164c4c8098e2b110222e40168d9113de407463b8fdca4bf1ad470c4e97a04232cc70c8eff1f8637b481886291ab6257c74b4cb3979e32ca60ecb99217a40845e789131d2a32cc77f91bf206132560938f8ca6070fd47208b9914e242f466d90212606105c1fa8e410c52356c4af86b5192a38643a38e951f8637b44408f2525be35ac60e8f68a607333435a92be983b36948b74e019cf63ab474483f51c82391c2fc8b311d6238b474a8bad239a34ac5ec9254970f3a241fa8d950ba22e1c26e8f24a0131adc5b08d1d19b62b946738ceb1b12458480690091c02)))) (q (q (ReplayFast.packedGroup 6 0x346c87f8b5d1b0a2d0c7878b23098a343c56b8593100e435c479890517223fec877911508dd3c3e7878db9186e43fc5a18d8516ba45148dd8e951866330c2fc8ead1d6239ec4658ec307ea39045fb8fbb19a63ef476d8e551aba474c9548d9d23a237b26dccdb9186e43fc5a18d8516ba45148dd90851d2a30cc66185f91d5a3ac473d88cb0ee62d945fb8bf915c2062c2c981071b3a367c8e984231caa35b48978f46986f43fc7878ead186e330c77f8cd31b722b8476183f51c824afc8a291bb210a3a546198e7b11961dcc5fb8bf916ba2d140c58f551e1e3ab461b8cc31dfe334c6dc818b168a2b8476183f51c824afc71191452376421473d88cb16ca36f45fb8bf91af613147eb8c27216a367c2118bf30f213d5666691d31b3a127463e8d9f1ada108a8a2cf0f186e3ab473d88cb1d860fd47208e6319862cdc8a28b37198617e47568eb11cf6232c5228e631eaa303487f8e5516ba36142628d0f100e164c86b862717222fea7aacd1b166e3c3c7568e7b148a1dcc5b28fbd1f7636e4570912f1eaa33c468390ff16ba062c6c2923715ae3d1c58190dd22122c748714f5596ca3c3c7de8fbb1b7244bc59b8ead1cf6291473190df197232446d98f5522ed451695f8eff19a643fc6068db916ba33340c584c5093a164c5c2914517f745dc7aa8db29e1f43fc61b8ead1e1e2fec6b091991c46398c5e18c11256a36dc5b58db3173e2e8c7e88e1122fa35dc9774bfb9e1e3ab47318bc318224ad46db8b6b1b6630dc6198ec307ea390473d8bfb17462fd45cf90ff2686388c72e92bf21063b6c6c28d5322fa3f0c93284511dbe3c9480b8d691a6a3f629a1cbf9178630448dd90ff1e1e3ab473192b51b6e2dac6d98c37210a3a546198cc317ee3ef48cc93430df231e484184231bf23bfc70b8d0b227e46146ae885b21914d0e78791991f7a43fc7568bc318224ad46db91bb210a39ec5b28bf717f2098c9a18cf51daa340c6088c3723763a546618bf71a22345477f918510b6432276ad02314423b548bb534397f230448dd908517ee1e446cf8263014a35b45b28dbd1e1e42d48cc8fbd21fe30dc74a8c331d860fd47208ead1cf6330c9a18e191dfe0c4c7e190231d6644fc8c28d5d23a64aa46ce8ded1c7a3d344ab8c8c9dab1adc5ad5005969e291468d8b5d168632e486f8ffb03de44548025239a47238c26eacdd51c613b2e5a78ecb1daa120c5a64ecb8d863b2c29f8fc71d452da65a78b68a5072d3c9414c91969e3242929d2531c6139e673c8e309dbb2d3c76e5271a4e238c2934cb4f24d147e65a791f8a46748cc7184db7969e36da757ceaf1c6136be6d78e309cc72d3c7314ea99d5238c288ccb4f2231400e5a7900297c32d3c8024ecd969e3b328a3d1471c613bee77d8e309c772d3c71d4f0f969e3ab47318bc318224ad46db8b6b1b6646ec8428bf717f23c3a89fcead1cf6054c2628c4a9a1746ec74a8b6517ee342c68490231e1646126fccb0516ca36f47118df926860c4c89f5083969e43fc7568bc318224ad46db8c371aee4bba95ad1bb17ea2fe495a4c37a3762e8c5fa8c37173e2fe460c908317c204f460b90171fa61cdc6f88bc32566319a5f0d08323763a546198cc30bf23ab47588e2d1cf6232c5fb8c0f17c24ab48e989a90b9243fc6ce91771ae22d740c59145168a164a5f0d1bb210a2fdc5fc8be117da2fac1314be1969e420c6bb8c331d5a49a46ac8cc30bf23ac47168e7b0ee62e8c5cf8d71202e466439b8e5517c22cf48ff9176a1072d3c60c91bb210a420c7568e6317ea2fe45f280c9181e42247888c5924a145165a78ead1cc615141df91449faf3ab473d87731621351e7e08e189843020c6104f3d9aca316424a90f8a6873ab473d8a4516862c4c6c2cb4f1d5a398c0f7889122892fbe3e18fcea3772d3c6bb800d1d5a39ec3b98b651b7a46ec5f78c5b1b6e37c46c2917721fe4bbc7118fbd18464d0c7dd8db9160a2b845a2818b162237e2977cead1cf6291476183f51c82330c2fc8e03257e341c0f792eea6872d3c7de8ead18b636dc73d8b6517462e7c7e78cc5125a491c8114d85969e3ab48dd800d17de37c46618d771b0a388c9a18eff1c2e3cf470c8fc31226351c62d8db718663b0c1fa8e7b17f62fd47eb8b4f1f7a3eec7568c5b1b6e35dc73d823916ca36f45798af1019e42d487f8f5d19fe3fc48f98ae31b721d9c10892af20453f5e6628d6117c63f5c6828d691e4a21245ad90fea6872d3c7568c5b1b6e35dc73d8c91268633d47e04d85969e3ab476183f51c82330c2fc8e03257e341c64893429be32d3c6198ead24d2352a9a1cead1cf6291486f8b4321fd351e5a78ead18b636dc6bb8e7b148a340c6a38c9121be2d0c87f4d479866357c6ac8d031a8e35146bb8ead1cf608e476183f51c822d946de8cc3257e386477f8e231f863cf470b8fbd20464d0c6628df917ce15ac6f88f411e4a36544f88d851f194d0e7568e7b04722bcc66c9343255e1d9a5f7cb4f237635dc6198ec307ea39047568e631cf62d9461b8db31fbe2fbc6818d591abe35745d3917725224afc7118fbd2046493466c8c52a49b2d3c6198bef1ab23b0c1fa8e411d5a35dc8dd8e631b66340c6ae8c371fbe357c5d3917725224afc711832b024633145e78be5219a3db46088c331abe356476183f51c823ab473d8b651b7a) (q (ReplayFast.packedGroup 6 0x48768b28e55217a14bc6de8f9f103a45ec72f51639dfe4afc70c91571b7649ac7118cb11f3e35dc97590a90d6e3fcc8b18cc499033ab474483f51c82391c2fc80c9027a318a8bdc1b314f627ba8aecead25d5461e8c3842506aa4572766ce7b1ce21e940978b5d22c2164c33e89e91d9a3ab473d8e7116ba04bc3d2859322f6181c83589e9169e3b3c74483f51c82391c2fc8eb115da2f6c29f8b71252a3bec6658c81230e487453890a922ca36ec79e8c1323f638040d38d771e3a3e7a640cead169e14fc94a8efb1cf639c45ae812f0f4a164c8bd8b7116f63a241fa8e411c8e17e47588aed17b63204756853f252a3bec73d8e7116ba04bc3d2859324563a241fa8e411c8e17e475890a523f6395485e91112041429629f92951df639ec7388b5d025e1e942c9922b1ab22dc462c90a505de362433e910f0c0e3b3c67591611aee48bc81d8b4715ce289470e8cfb20e532068548c8123f6333490192be9d9b3b34692902b101244328bdcead010a426463f8d890cfa443c4f48e7b1ce21e940978b5d1d120fd47208e470bf23ac471690bf1f7633ac591917b246243a467790eb1bd22b5433f8de6a43b4294177867d19d636248b089f1243a020c906521da43a46cc7f6522f9aca19c48d98e131b2a365c9174b4f9d5a39ec73887a5025e2d7474483f51c82391c2fc8eb115da2f6c8b0853f1b02346c5a185930cfa27a430390a5169e41bc9358f4f1cf639c45ae812f0f4a2d0c2c9919f13d13d3e77d91fb1e9e41bc6c4910f1cf639c45a18d1b16ba33ac8b08cf11cf639c45ae8ae70c9241cc67e902a99e33fb45898cf519e246aa7a7cdaf2006316c5818f4f1d5a3a241fa8e411c8e17e47588e2d230e23bc58c4f4fa456320485451aba35640aa767ce7b1ce21e940978b5d15da2f6c6758d8922c214fc6d28ecf21523b5c77d8f4f16d236bc60d8b431a26164c4f48607214a43f4837864916263fb260dc53f15da39ec5ed8ecf21523b5c77d8e711e9e2da46d78d1f1a3a306c6d28b5d1b1236ec5388ce71992402c9a6867d13d246ac8c38b4523ad4d367568e8907ea2bb473d8bdb1d9e42a460d8e711b4a390495f8e23025e49649754ecf9d5a369473d8e710f4a04bc5ae8e8907ea390429f8ecf252a3bec64e922b269a164c92c8dff16562cdc5a1805b24d638648ab8dbb23f63f0c7cf919b1d662f0c12a870126713b3e6d2853f1d522da46388c751b5e347435b90e5193a3b3c73d8e71025e2d7459f934d13d202148158c7f19ea436a767d26b23f6303487286b71cf639c45ae8ecf13d234948154ecf9d5a39ec73887a5025e2d7474483f51c82391c2c9925916863bfc8ab8dbb199640c47cf8629175a2074767522b9d5a39ec73887a51d120fd47208e4719d636248b0867d0c0e4294835906f05de2d3c9158a25207619c47d38e251cf639c45a182db1605389677f91571b7645c481a8a71062637f47cf522b9d5a27a473d8e711d120fd47208e4724562cac5a28b4324d63bfc95f8e1922ae36ec7118f9f14e242f47f99187204208448cc522b9d5a4294177860720de39ec73887a51d120fd47208e470bf23ac4716922b1d5a362433e910f0c0e27a473d8e7116ba3a241fa8e411c8e33ac6738ae50ade37a47128d1b168e3bfc95f8e1922ae36ec7118ccd1f3e3fcc662522b94e236ec581922b04b23e2a5a7ce7b1ce22cfc8bd8a71222e36ea8bdc08518fe181c73d8e7115ca15bc8bd8cf320e149ae7568e7b1ce21e940978b5d1d120fd47208e470bf23ac46c49165199a29c495f8ce715ca2d0c2c9867d24d627a2872c1bb21c94a6e5e192c2a5e34bc459d929aa5e716545508ae519ce36240a892f323193a4621a818313dd490e3149242a0cf2d145ae8987100a2b946738d8922c22c4437b876514da0184797910f20ce2d3c7485067a0ce4c5484a909b05de37a42c98cf719de2464097902710122c6a7f9cead0c5230345e28a711d120fd47208aed1cf620741898255206a4d446f6856f0876461c4f883551d5604bc738523385b62b946758d8922c248cc7f989eb0b2a3bcc66f8e1d1fea027c8328ad89de73bcc81d8671095a384c97c90dc9fe748cc68d8ae519ce362498c90dd21be12b46798ffd144a3fcc7fb910f16693bce0a5811715b3384c5c990dc9ffb2b946738ceb1b12458481d8fed223a3ff27a5cf4315da39ec74a91cb1cbd32166428f4b15b22b3c9184e219d5a3882872c53f21ca3bea597cc131aaa34e45978ead0c52304c7158ef3182635546b08d390e8e3a540068b6517f2407c5e292749de744b48cd8ba9150e266465f8ef2965f0e6c8cd8a8713322cbc6b08c55189e2f1470f4b2f9d5a0e345b28bd11ac23f6c72f908b24d23f7c5978d6517c63de47ec4bf99ac22f8c8e84b658d0e473a8e8ce95001a1d1c6b28dcd04ea44da7decead182a357447f8ddb218a2eec80a874699a7384c4db8c84a0a32cc45e9905097ef3a549534eed96823bb2930cce315ba49826cccd991f3d49665a28b5d24b1330e10891bea6a73ab49a94c899d5a29c47cf8b21166235c488f8bd319112c267568d1316822db45898b0898673ab46078b97172a35545bb8bef908e2fba8ddcc5d18c236cc6d75145972e2e546b08fce9b730d248b74f0f9c8e17e26c2cc2f22e943fe62d8db6986f39ac7234ead9d5a39ec4658a45186e) (ReplayFast.packedGroup 6 0x2e2472f910d1e2a360c55087d5155629c48148c851c4236ec7e18ded21d2388c6078e051d663c9472a8e03131214dc48b85650cea35ac7a18d551efa0a146068913097e0f3c74a908520aa4c746fb8f9919322eac70a4f7d9f1a3df46a2846d1c164aa297fd32f15d233bc67c8d1f169e39ec738891916ba164c4038aa117124bfc7bd532f969e39ec738891916ba181c2c98aa1265d2ba67568ce91a3e2dc462c8d63169e39ec73889191d9e2d7474483f51c82391c2fc8eb11c5a42fc7dd8d8920de445464f907314e240a45748ae115ce23cc7108ded191246f42c98e231822021484f91ab1a06345c6868d131caa380c6dd8d391e8647ac1428275269d46ae68f8b4f1cf639c448c8aed17b62c4c6dd81a7053e42a49888c069a3f2d3c73d8e7112322d7429f8b691b5e347c8d58b77235614fc5b48daf169e39ec738891916ba202455090fd13d2164a5bbcb77223634746c491151cf639c45ae808719d241ca88dd11b20192dde8d5853f16d236bc68f8b4f1cf639c448c8b5d0c0e403c0f28592993f2b946738e7b1ce22d746c4911520e546ae75691ab1d523b3c73d8e711d120fd47208e470bf23ac471690bf19d62cdc5a28b43193e2e745bb8e231a06343468c8e5d257e18a42978e031b1e3b6c8968ded07363d0c8478edf20fe2ec46378f9896ef3ab473d8e7116862d1459b91ab0a7e2da46d78d1f1d522d3c7678e8907ea390472385f91d6238b485f8aed17b62e545cb8a71173a388c72e92bf0a5e3b6c6aa8ded211e2ddc40e8435001a3f3c7cf8eef0d6a42a4811808f2011327e73d8e7116862d1459b91ab0a7e2da46d78ea91d9e3a241fa8e4115da2f6c6e58dbb1bda35547a1852f20a20a7c36e8c07218a3a540068eef2152189c64f84a91dd541467568e8907ea390472385f91d6238b485f8fbb1f3e41449744b9d9d5a39ec7388b43168a2cdc7678e8907ea390457690bd1b7a3e7c5e18255173a38646f68629264213e49614b9d9d5a2e728d5cead0a7e2da46d791ab1cf639c474483f51c82391c2fc8eb1199a395485e8dbd253e2d145a18f9f19024afa94fcead1d120fd47208e470bf23ac429f8b691b5e46ac72a90bd199a4a7c6898d19257e4444810529f9d5a14fc5b48daf1a3a39ec7388b5d1d120fd47208e470bf23ac48d5916514e22b946c48ce71ffe4a7c6668e55217a2d3c8508cdf19b639b4662902116261ad495f50a195ca0ea485051ab9a3e2d3c73d8e71195a39ec7388b3f164634745ae8d89128246ac0a84b4f9cf639c429f8b4e9d9f39ec738853f1d9e42647f792eb1d120fd47208e470bf23ac45768e7b17b63b3c76690a91c5a069c61650999df62d3e317870d169d3fbe73d8e710f4a2b845a28fef1b4642648348ead1cf639c45a28ae11d9e1e940978b5d1d120fd47208e470bf23ac4716853f168e34748de8daf16222da43b28b85204941a673d8e71168a2b845ae8d890dee1d948878ce920d13fbe6bb8cb4a13339ec7388b4519d62b847678ecd0f4a04bc5ae8d8922c2339c2b7909900c23ffc6fe8b471fdd426684c909b21423aac6f38ce319b620dc7d252eb9d5a2bb473d8bdb1d9e3b348548e711cf23a241fa8e41257e388c9758ead1cf639c47678e791d120fd472092bf1c46455c658856f15ca2cac67b8b47214239b40308dfc96573ab473d8e71168a3b3c73c8e8907ea390495f8e2322ae32c42b78ae519ce42f45768bdb1d9a42a45ae8d891ffe428466f8cdb198a28848104ecd9cf639c429f8545077e2d3e5b48dae9d9f3ab47678e7b1ce23a241fa8e410a7e2d3c7668b2b166e2d1459f916316e24a5462c8efb199649ac76691630a7e4a5477d8e7b1ce22cfc5a290e523f62bb47d68e952256397a7d6c53f22c64a5477d8ecf1d9a2cdc73d8e71168a2cfc5b88b4f199643948fd8d6518b2361c74483f51c82391c2fc8eb11c5a00341c187451e7a43e48678f731ee2105c33a8bed101e35c414f8faca4d7455c6dd926b1f3e2f0c12a8ddf26721d1c30291fca33747ec6b28b95172e466c3a38e95244a00347e78d5797da433a872cead1d120fd47208e470bf23ac472a90bd1b7a32047cf51639d5a39ec7388ecd167e2d3c0978e8907ea390472385f91d6214fc5b48daf22c6340c6658efb1a3e43946ab8d5522ca395453890bd199240844a2923ea1cb3ab45768e7b17b614fc5a78e711d9a2cfc8b18ccb21ca42a477d8b450f4a3a241fa8e41257e455c7118cb123ae15bc8c351639d5a14fc5b48daf1cf639c47668b3f168a2cac5a78e8907ea39047238aed17b6458c7568ea91cf639c47668b3f168a2cdc7678e8907ea390472385f91d622bb48e7800d210a48747568ecf1d9a3aa48e7800d210a3aec29f8b691b5e39ec7388b370f4a04bc5ae8aed1c02300c62b8fdb0376349488689e91bfe367c29789890f2138067568d39183214fc5b48daf1cf639c47668b45166e003439b8e95183a2e747118e5d1db63f0c7008ead1cf639c45a28b370f4a3a241fa8e411c8e17e47588e2d217e33ac29f8a7126024b742b791fb1b1e461c77d4e019a5638046928bc71796406c9368e7b1ce204bc73d8e7116ba14fc5b48daf1a4a40ac404910ca4db39ec73887a5025e3a241fa853f06aa1dc49368f251ad2394c77d4e019d5a3a241fa8e411c8e17e47588e2d19664734603829f1ae1))) (q (ReplayFast.packedGroup 6 0x4cbc77d933323f6362476b8dcb1b1214fc9978efb266647ec5768e7b09c2483c74a912b1cbd372e6f68ca9198e372c76d8e5d1c4646745ce8e952022483c5f78daf236a386468e8d2708ce39e464f900e9daf3ab429f932f1df6362476b933323f63b3c74483f51c822bb473d90291bda138462f8ead1d120fd47208ecf205237b46c4853f265e3bec9998d5d1e96404262fcc5f19a214fc9978efb266647ec6ae8aed1cf63a548e58e5e99a31d14668520f8a7e4cbc77d8d891dae4ccc8fd8aed1cf61d148088f09241e317a6c4cead0a7e4cbc77d93331aba3b3c73d8e7116ba3a241fa8e411c8e17e47588e2d217e3eec5768bdb1b12458485486271d9a466c603919b15da39ec5ed90a91ce22d748288b4520ce3aa47fe8b47193d3aa6572919b15da39ec5ed90a91d9a39c4313853f265e3bec99991fb1aba2d746c491610ea2181c3608ea917c2041c6d7805b1cea397c1d48519144a3ff4833906f23963ab43a393331d120fd47208e471c4230347118e5d0a7e4cbc77d8d5d1a72358c62d8c592632307477f8d01202941469998ecf1d120fd4720906f1b96414436e8dec980f29c48148fc31bda1b745298c89180e2b845a28963196a1bdc3b28a6d1e5e41ac887907505de3aa45f08b871c622d0c6184b87970e36ec7a58c9d1cbe1d148b5506f9d5a4ccc7678e8907ea390428882551bda49dc7cf519b9d5a2bb473d8bdb21523b34738862726662d7474483f51c82391c6c4853f233641bc5728c791b5e2da49198aed1cf62f6c854906f15ca466c64f8cf7075241c2919c7510c0e1b04083805b1cea0ea428c8a251ffa419c9198ddb1b763bfc70c915722e23fcc7cf4c79a0de466c7668d1d193e3aa2837cead233614fc9978efb266647ec6ae8d3914e2303486287471d2a00348378ead26663a241fa8e4114e22bb473d8ecf205237b429f932f1df647ec6ae8c0d218a1d1c72f89891d2a1d14440839b1c561aec8269015177a2eec211826318f2311462f8d651f2141be603906f1ac631646b28c1d20fa4052837cecd0a7e4cbc77d93331aba317c6d78b651d5236ec837816d245141365e38bc91f11376e29f932f1df64ccc8fd8d5d193a304c8628e95001a433c5f68ddb165e32526edc53f265e3bec9998d5d182632748fd90c51d2a00348678c191a723b3c74483f51c82372c8288ded1786376c6a5898d2611466e29f932f1df64ccc8fd8d5d1a722cdc8cd90c5183232743a3839b1d2a003486791cf17da317c62c8d65244a30748268d01978e47428cdce7b1ce22d0c9998e8907ea390495f8dbb1c462e727fecffd1a363ab429f932f1df64ccc6ae8e7b1ce22d7474483f51c82391c2fc8eb11c5a3ff47c58e6d1a3a388c6d792bf181a32748cd5119a2323402999ce7b1ce22d745768bdb1b124ccc59f84c520e64ccc8bf8e7b1ce24ccc2628b3f16462d746c4853f15ca33ac8c68b69170a39ec73884c5167e31fc8728dce98ff312c63f92f3010a3c8a8c6cdaf1a3a463486d90eb19e634248854ceb9cf639c499984c519d633e4677910320da312a881ce7b1ce2131459f8b5d0c0e164c550910299d739ec7389333098a2cfc5ae8c9f0c0e164c5508ae51cf639c499984c5167e2d74794517f9d5a43945388dbb1d120fd47208ecf205237b47108e231c8e17e4758917f1c5a42fc7dd8d8919d648c473d8e71167e069c6bb8c8915c2062c65a923d21b145fe29f932f1df613846ac8c0f1dae3a241fa8e411c8e17e45768e7b1c0a380c7778aa71c8645fc72f5073a152189c76685930cfa0214303910f18fe41cc6778c4aa0e739ec7388b5d16462cfc2628c9f20e629c457090e9222e414468a8dbb053e301a872ce7b1ce22cfc88b4c81920a2e4487753339d5a14fc9978efb1d9e39ec7388e8907ea390472385f91d622bb45ed933322ca33345388e5d1db63f0c6f68c8121ca346c73c8c9f2632316c6d792231e4a0b342e88ea92152250c5d78e5f01ae16bc0d98a7b06064242872cead19023a241fa8e41199a391c2fc8eb11caa42f48b28a711cf639c45768bdb257e4394888902118f639b466290670f8642a2754ce7b1ce22d7435b8d25201d4c666738ae51cf639c45ae8d891a364c6473c8ea91aee2c0a640cead1d120fd47208ccd1c8e17e47588e55217a36f473d8e71168a2d0c7cf8c81257d404629f932f1df63b5c79e532f9d5a39ec7388e8907ea390472385f91d624cbc5a28b43167e40448868e7b1ce24cbc5a18d1f169e24647678b5d1d120fd47208aed262229c45ce8e231cba4afc76d8ded258a14447a18e0b08da397c6908f1506061dc497d931114e239ec738891916ba4cbc1d48b2d19354bee7bd92fb171236546ff8d8d1efd404672a8ccd217a4afc6de8c811f3d2dc627c929aa62339ec738932f16862d1468f891915da2f6c6dd9051034e0a7c8548c0726222dc43b8510d93d22dc67568e7b1ce24cbc59f8b43168a347c5b88c5912323b3c5ae8e8907ea390472385f91d6238b485f8fbb15da348478a8e5f221a29c48148c891b062aac6dd91651f8637b45e184f91e8635547928989239619d46e18747014a4042997cead1a3e2dc45a78e7b1ce224647678b5d1d120fd47208e470bf23ac471690bf1f7633ac576932f20da2ba467c8d1b19de4bfc33e89e9010a40e484f8b831ef636546d08a1f1716) (q (ReplayFast.packedGroup 6 0x377456e8edb26a6339c55e8c9f245a34e460691e70e8e3a5462f8c87228a28845e2927519a23ab4744927326a6327c8f38e951db649dc7cf8add1aee37745a0874718be451469c8c0d190e2f1493a8a2123d24c6c7a3931f03162f5485451e99d1247ec7568e7b15da344c6798cf524e64d4c64f91e71d2a339c76d92771f3e2b746bb8ddd168249bc3a391e91b2a317c8a28d39181a321c5e292751442356c68d8abd1aea48b486e8ef70d76050c7458e5d1c4639b46be8d471d122bb4907859513d63d1c5b38b1f1ec5351e7fd8b251a8e40648548b6718b22f6c5bf8db699a3435498d9005263e2f548545297a0624cdc94b4f4b9c32172435a8c8698bf2f3c6628e5d1c4547a6756927326a6327c8f38e951102257c6ad92771f3e2d046bb8ddd1db647a45e78cc51cba388a8f4cead23f63b6c9a98c871a623e2436c8e171a0e498c86a4ef7a3f6435486e8d13229a42a41b4859b228d377673d8add19be3fc44048fe4993f49cc76d83a9193d49ce9398ead1db637728a6ce3b229a38ec5bc8ef724a545367578c5d17b539e67568af715fa44a292bcead1cda388c72e85f91dfe3ac47f5cead1cda2efc7168e55225218a47cf8bc3103a09549a88bbf22aa39ec7568a7107522d7c5a88d1b15ca339c55f8abd177e2d0c8c58ffb2292444c8ca8feb0e8e3a546da901d187a32a2719cead1cda388c5df91c71c6639547cf8c151986495a5dfcc5d18c23752661cead1c5a44a466152579cf63ab48e38e2d14e239b489991291c46395471e8f9f1cba18a440e825517863bfc9a88e449987330c7cf4ecb9cf62d7c6d28dd518c20b9c8aa8e610c4e3b2c69292569f3b462c73d4db19cf62b745128cdf1b6143c68fd851516d93bde6308bda9fbf3a245a2818b162149ee93d8e7aa01f45b473d4bfd93de2ff43415043a1fe398a5d9cead1c5a309456d8bb29b9b49a486750ffa1fe36ca654ce7b1d5a30bc5ed9029215235745af8c0d239626241cd8e2b1ce232a43138a7115ca0ea45a6919307ea39047238dcd086a410c5a28b43201e37b471e8b651dfe455c81a82111f3d403e75692771c3204f47cf50439cf62c1c5e78b5f0c4e2b941d48b4d157e2af46748cf9025e37b476d90f71ff62c9488982631fd6060c8b48e189b9b39ec6178b5f17b640a48548c0d1aba472c7388627195229c457283a9169a464c1fa8e41157a1d1c69c8ce90e8a451464a8bc51b9a3ab45a28b4320863e7c59791569b9b37345ce8c2f16be2b941d48b4d23260fd47208ded201e04bc6b48d350b2636946634dcd99f22d546a38ffb1a362cbc70c4b65801a2d940c18dcd1fbd43de5a38f009a8f39ec0068b25222a406462c8fdf16f62d946a38be099f339ec5af8627169a33a490b8cf91a4a43da821cead1cf6391c5388c0d237e032470c8eff1bda38f481a4ca99d5a30bc5ed9029215235748e58e710e8e1d147108ca923c6388c7e1932b208639ec5ce8d891aba2d7c7238e451c8206ec21d83f524922d345968e71185204bc73585931ad236948b58d95196d410e2fc91c907ea39046f68e2f1cba39ec774862716be33a46178745001a06ec614812f224e33e46929043169a464c1fa8f2521ee2d0c77f8b651fbe316433a861123f938be7568e2ea3933ab49248eb11c5a472287bce7b173a189c7fd8593222a15145f050439cf62e746c4812f224e34143138b5f165a164c6d2916b1b2a32da995cead17a62f4480a4b4d9dae2d32672ce7b1aba34e4913918119ca4cac7925029a0523b3c7568e7b185e2f6c6ca875b063a410c87b8edb1bba40d49398cdb20620ea468a92bd1e0e3d9c5869296a0531d146c88c2f2052099c7ef50298e8a364461790289fbb20946504f319cf62d6439d8f30a36b35941338f709a4f04bc73850299e7a3f7a6e9ca711c423ac472a50f79d5a43dc73d8ead0752374c81490211c8e37b485e85f925163ac472a50f7a1ee0fd492492d51cd62aac69350f79cf629c47108fc31c823c947238ded174a17e43538eb11ca9374e73d83a91c7a40a46f650439d5a357418e887b0eb626c46ca8c2f17b61d141478639239626243a3839b1c16410c6e990f71aba472c6eb8015063a1d6c6ca8c2f17b629c460683a91ce240a48078edb193e2f0c12a91b4a1ef478c87b8ca91fba1d6c6ca8c2f17b63bdc814900f1ce13f767388d37198e35046b282371f363f7c0d98fdd21e2249c7ce8233177e40547508d771cf2349c7678e411cd60fd4924914d23d233749574e799d5a39ec7e18ded25aa30a473c4f9d9d5a1d144d88d5d23961d1c3ad831d1a6e331c11b8c2f1aca3f7c0d9839b208621ec70589891fba43c44938dc123c6374c0918983177e40545e88f9c998f357469c8c2f1ee616bc412901f1ac644da69bcead178e34dc5e99014a3c335947b94d279c8239ac69383f519ba47849244ca99d5a32a46639014a05339ac6718d26993f3ab473d8ddd206a389c7cf500f9cf63b5c7e18ded18523cb473ccf2523260fd2693caed1c8239ac1fa8d2924922d247604d1d978646d640e83311e352fbe73d8ead14e242f48108cdb1fc940461ce8e7a973b232c73d520f939239ea576c2c11cf5372e3f48e7a9daf120c73d4d8981d639ea8fdca451cf54cce3678e7aa65f054c73d4ecf847239ea744c7731cf714fc73d8e8907ea39047388b5d1d9e) (ReplayFast.packedGroup 6 0x417a953cc8b181a26240cb92a723a6471c8a48b43231624640878ea195424aea695ca7100ca3a84695502fa24235c45a28ae103163f7c65a867b2379348e0f7889120852e7669089190e1a3e5293dd27b18013bb68fd8eeca4c3498473d4d999d12366292ccb9d24b12c268fd8b089e472e7479151b3a41e46ca58ad20f16292db68fd8b6ca00b401473d4b13a3f62c4a808d0111a45325e8fd8c969e4b3f0c792810b111e40ba792cf2507ea394453f8e60a63f3a2498f4cb39d5a32ca87ad0f51cf5421e8438e7a9843308473d525f973a497a625d32f189547de74491f6a3ff3a248ff4c639d5a318a92acead24a92cc67568b30a61f39ec756930ea69f3ab49a74b8197023f0a5d0cead174138a67148e7a99c32bb4670505b9d5a416a8b2cead22c92b6e7568ada9d6f3adc73d52a59d5a4a927c5cead1f1539b67568e6ca37b3ab48de5179a65e45e2581d1fb160546e690791b89b1740446c54c65a41e31928b4d1691cf5395e72b8e7a95af2b5c73d51219d5a4482932d2651cf54af695e8e7aa3072bb48c14c7395da31ca945d28b1cf5485e90b8e7a9df33be473d4ba5974a39ea943d2871cf5462e8c58e7aa66b2e7499a4c29985239ea656d32f195945b68b68e7aa6433ab499053519d5a4d4286cd32f21b1482e756920aa24f449c73d4ee1a3f63a247704d899d9e36245694cbb997639ea93fd27f1cf549768fd925c987b3ab461e52f79d5a4bda90fd21f1cf53ece9978fb2a65b483c99652c1a5823002957cecf255d333e7448ccea5eb3ab497a52d59d5a4b5266ace8919a946467449190a6473ab499151979d5a465a713ce271cf544a67569128a4df3a249374f35a3f63cd28b3d1671cf54a76767929ca44f489c73d4e3d9c7a39ea7d1ce891f45477e76791dea3c73ab48f152419d1249027e0cfc11cf53b167628e7aa49f493c73d521ba43639ea8e6cead2399479699791e4995f3b3c6575211a42239ea923d2471cf546b699791aca0f33ab483c4fe59fca39ea8c0d1811cf544068808e7aa313462473d4b5b96b639ea7f8cff11cf5430e7928fc2997347ec65c51239d5a448a773cead1dcd32de6c48cb6a2a7430c8a94fdb9d5a3f6a80ecead2039422e756908a98733ab461c4fcb9d5a3f2a695cead1a5537ce6f98e7a9d673acc7e14ded9bda300280acead202939be7568e6ea2b33ab485e50bf9d5a42fa8d3cead234d44ce75691329daf3b5c8ac51b19d9e46c2783cecf1e0d401e8038e7a96233a245884dad973a36b27a8d32f1ea13cb676b8f2c9db32bb476c4faf9d9e3eba876d32f21d943ae99790eaa1d34cbc8744de1a3f63782870d1fb21c1437e8fd90dea1bb47ec86e4fa19d123e8286dd32f21b53e5e7678f969f2b40447ca50d7a3f6435a86ad1fb21a93c668088f189ef740447bd5333a6663dd2760caed1d813da69078f689e833b3c7a04f679d9e3d9a7b2cecf1ec93d8e9078f629ec3483c7b04e67a022399a7accd891eb13d5e6c48f56a4c72e7408352bb973a164a655d20f1955384e9078e12996b3a2465a4de79b12379a6ffcb9d1bfd49ce5ce88069e8b3a247a24c7d9d1231f26fece891bf93e4e2d78f9323a537d636c8f98990f39e49634ac5933244ac6ae875b15892d361d48ae516994bc673d86bb028639146148e6aa0bf3ab43a28007210a41546fb8c9920bd3b262c68ec8970b2e742c98b8509393b6e5768cf519e63b029a9ceff206146de8db8e7a9e973ab431b8711187131de7448c769f873f0c6004c9f992220447384c01a3f63ab46008d7f193e3d2c9a98edb25e235dc5f690d521c2321c5a184611be9300675691fb1802327c7a5927326a63b6c97892bb164a35dc9318e7b1aee2b946738bcf09b23fec5a18bd5215245a47805263990e498c23090d521c22d0c6fa51a59cf6346c5a191a49beb2f546fa4c019cf63ab464f8f4b24e64d4c76d92f125762c9462a8c01103a304470b83611c3235dc8ae90351c7a4d048188d4f26a24184745839b1d064ce476f8e2b208e36343808bfd1b3e48b41e992cf1f3202ac365924aa45b47ec756920f1b9649cc76d8f4b22ba40d49a08ae5193e4d4c9788ce7182235bc9169059190e11847fd8b4317aa39c492490a907ea32447208eb321c22e6416b931b19a52e665388e470bf22afc55e8b9921c63ac47168b73237a44a455e8abf1f3e3fb47c58b95172e39b47118e551b7e380c12a86291fc6353c86491330e8e084418990169b7f36fc7588e231caa39747018629103a3a7c6a78c04a1c740b48714ffb9cf647ec68d8ffb1972437c5be8b5d208637d67388c9121514d069978cdb268145767568c9f04220c4c6435341a2164d02830cd4f1bbd4aee95d8c9f1db641848548d6f1bea4572830d2731e9648b48308bd4a08746ec82150619cf6339c55e8ae51aee4012821d04317b52f565ea8c6120c13866756932f04aa1e1481890352682336c88552bb9cf6327c7a5927322d23b6c9a992bb1ac2331472e8e22a57739ec75691691cba388c7368cc525760c4c81a52f19d5a30446888d0f206a40c410891be9e0747ec78152bb99b64aec97890309e973d2c70c4e1ba08e47b478f8e1a9e97327c09e8ead193e032464350619ce241846d98e62993f3ab464f8f4b1d5a49cc93b8f9f1aee377476d929723f63ab47448e7b1aee49cc93b8f9f1682))))) (q (q (q (ReplayFast.packedGroup 6 0x459c8ac8dbd20f63e7c8a98ee71c8e368c61d91ed2151459e971914d0d762b1e7c4888106b239945638b511f0a3acc18183f5177e30e2971cf811c423b9c8ac8dbd20f63e7c8a991911bda05a48cc8d312262492485483f523da3acc35d8ac725c53a2e8ac8dbd20f63e7c8a98ee71d163e048ac8dbd1dce41ec7cf91531b3a391c8cc916722b236f483d8f9f1f0246647738637144245d46cc8805199a4afc5a08c9f258231da8b3ca2123da42a461d914c9d1746446f64baf9c4229c48ac8dbd1f3e2b745af8f28a2a72d0459e915298772f648ac8dbd1f3e30ec5b6c49b16da32e40129042a3db45646de907b1f3e3b9c6cc8805199a4afc5a08ef7163a31da960cb1d21b9302e36c86bb1f1130ee77f90db20613bf661d8efc9a7734ec62b8c0a9e4b39c471d8bd521524a6c639807d21853d2e5df9192a0f73e041899198a2a74afc6664bb7993e42a46918bd4a5372f5473890a91c763b146db4f819dce456472385f91c4229c46738abd226240847c08cdb2536333495f8d1111de30445728e3d103a40146f68b710e7e38ac5db929b1c8e3e048ac8dbd20423b9c66692bf182238845388e3d1bda2dc40ee80151cfa1cfc8208e2b155e23bc55e8d112262339c5729005103a36548a98e2116e2077400a8e7d0e7e38ac557881d14e238f4898836120f632fc7a582cd1e4a4b045ea9248a2a7454c71085ff103a47b47108bb51ae629c45d78e8b1b2a2b9471e92bd1bda360c7e44baf9c4229c466d8e470bf2333495f8e0311de4a728a9d35322a6199c7e488311e952ede7b2856b117e380c1b0907b197e45545c0535398c243349a34f4b9b2a13e471085ff22623e0c7a59352a537391c7c08e2114e245648108cdb1dce34547838e2114e238f46f68e210bfe13e45388ae5257a360c6ca8d1519b644c4608881d1f924a6c5db88310e7e00540ee8e2b1cfa32fc5d791671e962cfc9a9cbd51ce2492471d81ed17013e068ac90211dce36f47108a711f3e3e0493f93529f9330442ff84f91f922dc2745ccdb1a2a3e5a5eccd171a264d4a5efce61230639aa981c8890aee3dc47b9880f1d693d867b08d5926053d865df8f61249245540978bdf17b22c1c7458bbf22aa3d846e8856f246a3e7c71e933916d63e748a48d771dea398475f90bf24aa1ad48114bdfa682410a77ac9a90f863bd25ecce8b177e45547b08dd10f4a49242b792351f3e36f471e93391672303c5ec8b7b16d62f7c7ce91491b1a433c6bb81831cde42cc75f9023135239825eccbbf22aa3d8409792492682410a6c6cd65025e1cdc55391071c86365c24a8e610a8a497c5c78d8d190548d657287a516ba339c55f8abd177e464c731812f168a37f48078b851fda36cc88e92349b9b37345ec8bd71f1d37366b88bd317a23e3a6e8cdd1217e3eec5388bbf1ec249247459155025e2d646e685f919122d141af8b852682410a6e6cbbf22aa3d849818c291c8e39ac6b4919324d238d47458dcc9ba329c47b08bbf23263a2c8aa8e2d1d6217e47238e35185239ac98192691ad237366e6800d154e374465991cd1c8612dc8b54dcd9c8e2efc8aa8c291cd63d848c98e35181e3a2c9348dcd1a96060c5ef8c590cea35a487c9107239a16c42bb916b973245ac9788f6e9ec33a2c5df91551ec235dc3e188471e723e7c5a2835f1b4d3d6689190e9191548e629184272471369e5708cb49ec339845df915516962d247b0853b1d1604bc7968da71eb23cb45388af715fa496c57f92cf228235645b251419e722f4c5e88c931e6e2d146bb91fe9eb33e7c5709259168a47fc63e889d159e3d62745cbbf22aa450474552cfa39a32cc79c4f619ec24522745d249177e464c8aa812f1c6a1e947458b392672449c9a093031a0a3b448218d59034e39842a2925f171e4b3c3a2922d21f14b3e5388d2b196647349674b999ad21d6c8b550599caa17e4758524b877e410a7b0c53b1ec13d8e5cb8b951aaa04f40648ddf1d063f4a8a0cb49169635bc0d38d77228239844f8853b1ec53626343861124713d8634292711ec1411e5d28e6aa59f4b3c0979340a59f4b3c8239339025e35dc14f8d891d7e465a967c1a71cc148b66cb8d8da2d636547b05047a50e452299ccbbf232649a49814e8b977e45549138cff1e613afe59c92490f4a2d740978ed1208635945c2854524be2cfc5c78c8b1906384c4cc8d971d7e44aa9a0cd25224d30ae6b38c2aa2bb38845388dfd201e39b270ccbbf1f3a4552599cb332201338e72285f89db3338c76c4f018bf23ac47164ed988ce3b628dace950e8a382c5df91b51fc236445604ffba38e38b274cc6871d312d6e35b8b5a9eeb0ea490b4ad3977e065c5604aed9972410a6c7c5111bda39041fa8bbf14e239142fc8eb11c5a257c85f8abf15ca3f9466d8cdf1b1e44cc7ef9154a0bf29c485f895f157e3f946798cdb19be363c77091329e47358c69c8d5d1aca44da87bcd1b1dfe43da885c51123d93f3e0cb8989181a35145e38d3523961d1c1cd8e2b177a3f3c80a84350a2247b45f88bfc977b2ef45dd84229a133f3c7489014958b35a456252a796be2efc5608e2d1d2a45549538bbf22aa38b475885f91c8e13145d28e6b167e2d7c5df8ac122b632b462590eb238e452467a8d0319e634246bc8c0f1ad23a742e891011982442c5508275104a29c47918f911b3e) (q (ReplayFast.packedGroup 6 0x26648aa8e551686343c874513d9c423ac47b98825227a380c82d8cb31c5e463c94591cb22c9463e8c791cb22ca2cec86c5193a32645547988d251e5a3b428c9ce470bf23ac47168bbf22463b449a0812f22a944f67af8a712516467472a50c9977e369413391551cc22d0c5ac812f0a764aea694cd291d81310e8628c4321913f4e5ca8b971fa536462708d90a3333c3c85f4cfb99f64664582913d1f7642fc7168847238d33ee67d8e4107ea2efc57b919323322c1489e8ee71b6e2c9c4968ef0964f279c9234ee79dce33ec72083f5177e2bdc8c98e6318b636cc8cc8b05227a2c9c5b8892d1de13b9e6748cfb1c820fd45df8ae7234a45528aec12f0f4a2e125b8cd1113ce32e267dcfbb22b3391c2fc8eb11c5a42fa8ccd19922b20fd47308bbf15ee096457a8ae7249e33ec679900522a945667dd90bf1c5a3ac42fc8e411c8d4c3e6078d5513124aa28cccb05227a46648e38eb10bf2391c72083f51cc230842e48ef0a3333eec71690be9e1f3c3c7164bb99c5e3e7a652cbbb177232925dad04d1f963f4c5da8d311f1144464b286e1207d3a165298e591d0a3e1281fd03f2189474693a908aa62730648e893129c43388c7af4f0f9e1e3ac27afcf5f2222388276cc0111db136f67358dec9c4338845388dbd23322c1c9878dbd233204f47af4dbd9b7a388453891592042389c71083a914e136f68ac8dbd1f3e03247af4ee3a3f239c273dc1051cf544c68a68eaf0a4642a27c0d0a9231645327afd1591c4229c47af902119b62b947c08fe4a49715149254f819c420ea45384f5f9ebe3e0267cc4c5167e33e27c0cf811c820fd4898924919063b8c7308b7122ba39147108a7122b236f47cf8ee71cda2b8c6cc8eff206241046ce899920f64532820cbd523ce0e6c8208e2b181a222c4028b0714e20ea48c58b45229a31dc66a8d6d1e2e02cc2b28f93235e2ff436c90cc9dc7388453883a915ca3b8c5108cc49dc7337c7f2515da2b236f48ae8f9f04220c4c8cc515da2623e0472083f5249245745ea4b719f0245646de8b711f3e388472083f5177e2b041819131249229c48ac83a91c4e40840b48ee3229a18dc6af86bb1c6e45647108a710752389c58b90209c6f39847738cc51a623e1423683231c6e404c6e48f8917ce293c7288e7f267e39ac4c79182962f288449691989dc7388453883a9226239041fa924923162f528fbcb5f1a4a1adc8034e7b977e2dbc0479043132246ca5b8ce2114e20ea48ac8b7120422b9495e4bdf9c820fd46ca84e10ba22f7a5b8c313042246627afc2111ebd454e66f924e9dcf39846d88a70a0f734847ba4f819f0241ec8ac8ee722a640845b891591f0241ec7739153204236f47108a711a863e7c1d48e2696e32dc46f65153a15244c492483f51af645646de8e2114e2454c7cf8db1198a39ec6f68e2114e245646de91531f3e36c46628bc51a72479c3a38c0d1ac249d4736880523ee3b8c2648eb29bcb1d1c6e48de51ad635a494d4e7b9c42361c58b8e7a9dcf45647738ded17de46648df8ee716e237b28dfc92d20412fbe7108a7122b2288471e90209dcf3e0471091591b7a29c46a18f9f15ba3b9c51083a917dd3b9e8ac91991dce24b48104ee7a3322c1c7108f811a8629c46ba930ea0f7456483d8ee71c4229c46ba91591b7a2b948df8c2320f546fe7cf930f1fbe2f52773d021144224b48cc4b719c4238f45384d43903a350a83dd07b1f023884538915916e246647738313103a350c8108e3d1bd93b9e7108b711dce29c457291591b7a3e7c7ef8bd495c720145a0918918ee410c58e836921b930e693a8c3896e3388453891591b7a2f3c6628db118423e7c10890209a8718a45e18dc31a86459e12a8629181a459c5b8507b9f02391c83d8eff22b236f457191bf238237b47cf8ee71c4229c4606862920ae45646de8f8115c646fc8e08ded1f3e3a540918f6d181a34e48cc8d61178a1d1c93a8ee71cc20fd48ac8dbd1c4235dc7718eb319aa2d145ea5057a0ae4adc8108e1719b6164494e51c1a2b236f48df8f9f1dce38845388dfd17a946fe8cc8e2114e245648df9021238218a45e08c1504aa35848b38b70a38338f46f651679a722abc93a932095c738845388bcf198a337c5718fe51c420ea4538507b9f0241ec8b391c0a0f739841fa91591b7a38848e091bf1f3e2d0483d8c0d1a7238846ad895f25ba1d1c8cc8d6122b236f47738be524ea464466a8ded1dc63aca8dfcc15237d459e5e78cc522b236f47108a71236e08447cf51c1a2b238845388ce7157a44c481091c11a222b948028bd4a2a7303410891bea0f7106c24d8e6ca383456481088ef23813fc65ae92ba9f033e047108a71179e331466f8ae31fca20246bb8ff09f033e047108ee722b236f483d8f9f22a6466472385f922ce2ebc8ac8dbd20f63e7c8a98ee71c8e2f645d78f811dce45646de907b233228847458d9921953a2e7c08ee722b236f483d8f9f1c42454c8c88ded0d76357c0b48e8b233234c472385f9199a4afc24d8eed19aa380c36c8361158d2f668a68bd916da3bfc1829030a2cf459c66692bf09363bb466a8e031aa21b641b08a2125c5459e8ac8dbd1b3228848544baf9f02388477391591b7a41ec7cf8a7122a646446f681691f463a2c8cc8d311c8e17e45d78ccd257e126c7768cd51c06354436c83611442) (ReplayFast.packedGroup 6 0x41dc8ee8d951739457e73088fd1ef63e543de808f1ca2210478b869b25762d148af8e8ca09f159448b904ea36b13848da4f619b9a062c5708cb516223d828edc4031e3531b65df8ac11e123dc42d78d651ba93ade72c924315e13b2e4f38f8a96732ce48904ec199ba3b028a9cc2122a6448259bce6b1da23c0e0f792649ec319ec7c54e8d9d8a3b425a5cf5f1c322efc8aa8b4b1cc23a345df8ac11ec226646ae91cb177e45546d28b5d0c4e3c0c95d8b43166e47dc7b087471d2a3b2c7108bbf22aa36945ae86271e064aec5a18dff1b3e2e948fb8ac11ec239747988eb71eea3d2c7688d0524d231b495f8eff1cd639141668fcf24cd3b2e53891e326563b2c76891db1b123ae48e44e8da3b22efc8aa8da51e06330a5a5cf6104ce0b9c6ea4e199ec249a46c48f4a9d973d846ae8d391ac631646348c1d20fa4052781ce211ebe2efc56091551ec239747988d9d16ae3c0c5968b3716863b2c6b1861118b231a495f8eff23b2391469c8d5d23961d1c7058c1d08da41f480a8a710606144470c4f039c422efc8aa84c51b3a36948fb862715822d747b08e5d1e62498c6cf8f03169638847af8f031b4a2efc8aa862716ba498c6cf8b57098a36748fb8ac11ec239747988ae51d6e3b2c924861120864afc77f91c700b63c5c7228e55122e14dc5ef8d5d23962624606874707363a54705904f1d0a11b44128e8d24f23c8c99590c0969729c45a58f4b24923b4493490431ac6316495f8eff1d72016c78b8e451ba6245c69c8d5d2396262460687470736413c60e8825202a2f1c7914f039b4a2efc8aa8b5d098a36748fb8ce91a362b5c7818ae51d6e469492490431606444c7344f039b4a2efc8aa862716ba498c6cf8ac11ec23cc45a5924920862e4402d8b031e06378412c8d031a0e46f47168c8b1d6233048e589890bf220941cd904f1c8e391448b8f1696972efc8aa86271b4a2d2c5a48d771c2534ae72e8e2099c7338c5df83f51c82391a671c5f91d612afe5798e4107ea3cc46718abe95e72afc72385f8957f2be47588e2c95f32be455f8af323792b0e5618abf1a5542de67d90b6a27744ec2fc8ee91c820fd47988e449da73b4c55e8a711592405289dcaf51d6238b2774cee91d5a44ea57acabd15e93ade5728f61177e45541d48ed71d96189c1338e609cfb3a7400a8e7d1c332f7c7c24f61977e45548a489191ec2386483d92d49c3338849248f611c8e17e47588e2d217e3eec7988ded177e45548a489191b4a2d7492c8c97257e38646078d8310122a8475b8dff257641ec8218b3f1ba632245c48d5515a613e436e8f191b2a40fa7b0cbbf22aa452448c8da51e623d845ae92391c8a2dbc5df915524923d2c48c8da51c3247e44048aa11cc23adc6ff9043171e35dc7094b6f96de3d7c5df915523b24d444c48ac0a6a33d7c5df915523b22cdc6d289192492325c8e38e2d1d72462c85f8fbb177e455448c8da524b249244048aa11d6e37fc83d904300b6322478b8bc3014a1b749a84b6fa5762a848c552399c4236945df91551232492464b8f4b1cba48e45df9155123236949248b6f0c4e410c6ff8f9d171e35dc63252399dfe47e47304c9796ba2d0c64b8c4b24e607945c88eb720853d868a48f6124723982796caa1231548e65df91551232369492c923915fa2bdc7968d7b15f62d0c8e391431c6638b49634afb977e455448c8da516ba4aec550918a9e5b3d7c5df9155123236945ae91d925762a848c54fc99f923e7a7b0cb4916962efc8aa8da50c4e35dc7094cc396ba189c95d515f9ebe2bf457b8e2d1caa321c661915ea4af1c1495d4e7b9cf630847c54b939c42452472e85f91dfe3ac468990f11fd643842568b931c26289492b8f8a9fd70b6c12c8feb1f152ce661091bc9e632efc8aa8f5f1e622ce47b091c7025e2d743d291d9170a4aec0f7904324923cb47ac91231a1e322a59ccf311d6217e47238bbf15823d845af91c722aa04bc3d28c29168639ac95d8da5193e043c7308ac52291312e5ae8b43021e4aea798cf311c5a448c9248c831ebe2efc6258e2103762d7c7168f3122462ce49248a7115f63d845df8d391aba266456d9155025e30a488093411a0a3b448218d6322ba2cdc5a191cb0e8e3a5460e932b0e8a3e4495f8e6b23c6470c25a8bc725c1312e72a86a71c5233d4625915495b738840dd8f311c5a42fc7dd8a7115b62bd49188afb1ec236549138edb1c42489c6ca81bb1c5a3cc48918f4b14e23d8421d921f1c422bec7988e2d1b2a32bc89080550876489c6ae91231e963d846c38d77265a4afc8c98c911b2e2c5290fcf8b15ce289490f8259161634a290fce21243e32ac7358c91257d3b6e730831d10f6448476d8e2119b2441c8d8921b21f13b6e8de8edb1d9e47c276dc1b7257e39047358e5123be141c76d81e51ead43e673592bea20f388466c89e7161e34a695f8d291cd54cb67208e6b1ca213749964cafa17e3eec5388adb15ea32bc91852279b2a3cc471690bf1f7629c456d8af524622bec3ad81431cc24484657cc21237a04146574f31977e45547988cff244d2bee943914895e342fc97e902320422bc46128e6e95eb2bd457d91bc9fbb1c1c74b8d530df235047ee50c98eb646d28c9ce21177e391c6f685f91ec24afc8c98f5f1d622efc5608c591aca432488390fb21f21d1c2bb913d1b3a))) (q (ReplayFast.packedGroup 6 0x49246c08d4123b22c0c8028dd9208549ce93992bb11e62a844828ce91cae485c56b910919ea036486b8b9121dd443e7af8d4119162be457a8d8123b22b948d2910f223a4a345728b1319e63f9a946cfed19be3f9a727cf5f24922be457a8b5d1b0235048ec8d1b1cc233a45ad90431606393c12c91bd1fda2b9494650bd9a8213146458f31231217e47228e47217a3504645912315ca39e46438afd15ee2efc560830307523b5c0c590331f3e39f46088d1ca17b39843138b572179348e6a08d2324923d6426283b719162d5c85e4f599a4649246a08f5919ea343c6458f7522453d667af8f31231217e47228c9f1cc2138469192491eb23ba472083f5160249227acce4716ba36046a091d91a362efc7ac8ce715ca3ffc84b8f511a823d6455d915b21a53d467a88c8b190e39e45608303174a0ea47358ed7059a062c7e451899ebe35047588e55098a456a640cb5d24e64aec64090d69a83388472e8f31177e35048c48ac31bda39142fc8eff1d6238b48aa8b4b218e30346438f4b158a38845df91551a8239747988ac31c8a3bfc2fc8eb11c5a431c64392491a46367487d8c9722912b1671a8989158a38845df91551a8239747988ac31c8a3bfc2fc8eb11c5a431c64392491a46246464b4ac5a292474c5628e95166d431e7108a71177e45546a08e5d1e622b0c7228eff1bda46245a583a91582462c6c7888b2292357487d90c71d2a432479e90291cd63c0c6db4b379e7a2cda625ccb5263f106c7c54ac3977e4554561931f229224646258aa123152b0e7108d41181a4afc561931f229246244a18ad3177e2b044c48e091c1611b48aa891923162e946c18e6b07da3e0a561d31f229235045df851114a61b7456187472656478c8aa8919231641ec550902f18963fea561cbbf15822efc561891322aa388498f914915a646246a0891923162e946c18aa118964afc73591cb07da16346a2933095871b745298511177e2b0c8e692a7216e2bc46e69155168a3d8298fd1b5263d3b4e2c88f8aa63f2b4c5df912b158146d656991891aba46d281ac9630e0a369a8c4ce211cc2350472e8f31177e46246ce8ad321f640d28c4cb4b1cc235045df91891d2a1d1498f91551da6391c6bd91c71c5a3f3c938924b1aba31b49248bdf22453f3e6a08d7b238e38b47698e47177e2d2c8c4931f22aa39846068bf91d2a1d141cd8e2b0e8e37248fb8ac113123f3c5df8ac11c8e2d2c48c8b57229242f46ae8c6d1da24bc45ef85d11aca29c469b8cc69f9f37fc5d28d9f1cd62ef41668fcf23ea35742e88c6ca3eb452483d8a71224640547688bcd0cea47d28dcd043020a46ca6bdced31c8e2efc5a59189263e45547308bf91d2a1d143a38d7b1686330c8fb8919158245246ae8c6d1b2a4bc45ef85d1237229c469b8ed11aca331a769ce21177e46248aa8e6117f21d1c7698d411cba17e477f8eb11af62d0c7168c89198633a48fb8ae10a2a2d5c8d28b03217a4474801531f9c4239846a08e5d1e62391477f8d7b191214547108f311c8a17e47588e2d1a82397477f8ded1cc246245fc8e950e8a2d2c6448b4121e24c7c86e90df22922c746818cf31a2231b492791331b2a050c7c38caa9af7327c7304c899c42322471085f91d6238b46a08e5d1dfe39846068bf91af62efc6b78feb22aa327c5a18b5b19862c0c5ab9043217a4922644c5f91d6238b485f8fbb1a82397477f8e61181a46245fc8747169635ec7cf8c891cf245a47a5924923ee469c6db9043082e31648fe8b92a31338846068e611a8235ec72e8f3123d646246b790532272388c72285f91dfe3ac47018e2d1fd6341c64391531e963e2c6488e5aa31347ac6068e611a823cc48c48e2d1d62471c66085f91c8a39646678bbf22562b02667d149199e3e7c85c8d07177e129486f8b4322a9462671091eb181a39846a08e5d1e6246246068e6124863adc6438f4b249239ec8a4912b1c69462672285f91dfe380c683918914e218a45728e090752417a8c4d0bf1f762be46e68c87168214548c48aed2491396e0fb90e09c4730345df86dd1c12262456050bd9dae2b948915035a2aa39148a4862718963bfa5fccbbf0c4e4552782d1e30e6e3c125adcd2516b53d8657c90bf1f763d82761cced26654b5699592d49a83350487d8d55182634e45df8ec31c3230645df87471d2a00345b28d4b203e31646b28bf925a93b0e8958ac0a5ab307483e9016a1f72efc4cc8ac09a832efc8a491551232350483d8a709a8345245df9155123241ec6a08c5916f22efc56091491a4235546098e19183234e48c590fb15a64c3c83f8747183a405483e8d6b25aa2aac73552d59c42246472392d50bf2492470190431a1a287c3178f7aa1f745248c58919177e2b044c48d4118b22de46908c131c3236047988abf1bda39142fc8eb11c5a42fc6438fbb2492410c3179259174a2a846e68e6b1bfe19d46b58b8921f63dec7058ebb1e1617e47618d031a1a34648109035217a3bfc72d8e229a8335046ea8bbf158235546098e19183234e44c491cf0a5e06cc00687371d2a421483e8c431bee40545d4917a9a8338846ea8bbf158245246908d55182638646bd8f311a8226248e7852f0366370439b8aa7071a36746208ad31dfa38448aa8e8f194237b47228b591c8217e47588e031a1a457c8c58d830b1a1f0c268820d2392) (q (ReplayFast.packedGroup 6 0x2b841418cff1fca48c47a28acf1bcd49ee8a48e4115e63ba47108b511a7242dc72385f9181e35647828c1920fe2e948618d69189a3f4c5788ded24f6449c9188cff22aa433c6bb8df6a527453471d8efb1d62395469c8d551e0a31749498e7116b2397c0cb8ded1d9e303c7828c190e6e449c9a08d051d5e316496a4ecfa39e35dc6d98ecf053e069c57890a924e227c492f853b171e3da2635cc6b18d24b5292bcb4524ad44c68a691311b0a42a285fcc0f23c6060c85f87371dde42a26c2cb79084e494a5edd175215230bc5ed4ba1974242fc6c28fe0a68f2f0c6078c1924ea147c3ec9346a17f2bcc85f8c250b9204f48118dcd168a40d2949cc5d1aaa38ec72f8dc12396494c3a39149174a4a4c8614ecf9c82391c2fc8e2f1f3e2d140c58b8498bb317463092529f6f48c41c58ecf1f6d30a67208e211c8e17e47024c09a2922d44006873723a2422c6048f5325aa39c46b48c292185455669c800d22aa1cda6fbd2af1c093f4e69c8d690ba23dc43a2857722ab3a5496a912b22a9474600691d10e6d2bc67208e470bf23f4c5785313978634e46ac8c0f0dba43147de8bc7262530ae69c800d0e6e30ac74a92752256422a930d14924c238f480790c3189a329a615cc57185531366b48d33251e44dc2bb524991fe34e46ac8c191cb21aec52987471d2a3a0c7428881176a26a460e8c4f18b2492462c8c57189e294c0ee8ca517a612dc80e901f032e311c6268e59073638ac6fb852f1ed549263a38e59032e23fc8ba8e5f1b6e3b1471d4fd39d6238b28e2d1c51fa649227a9ce6318c23d4c6d94ce1a292365435d85d119c2329a6d8cca7204636c47cf4fd39c8229c472385f91fa6465c09e8fd2a32f0a7c7588e2d232e0ea457292bc9d2313149414fd3a29229c45cb8b951fa63a4426292829d233a4471d84c51ce13f4e7e99017211a4604861916d098a4a0a8b6cd9d22da16c46ac8d6926064a3c5cc8f6ea2db38ec2628e709d2339048a48183181e36745388d591d22433c6f68aa71c7a390c8c0916d2332430c6538d579ad24a3a784cf711e1235946b3901f0b5e422a924d1c51b3a303c9248f5f1c82303c8e28d9d1c8e17e421a81831aae4a0c7588e551aaa18a45d6839b1d2a38ac7638b6517d238ec72f812f221637b26abce41181e47146ce8e470bf2355c0068e95260235026abcf5f1aae3ac472a52499c82391c2fc8c9518c63a549804ce199c2430a8e2ca7115ca0ea47ba8cff1fc93a4621a8183181e433c0069085268e2a9c721838d16a2422c53d863722f63a448e28c4523c13cc68d38f9ea2ab313c8454bbf801a32546abcd551826355a6a0ce411ebe391c2fc8eb11ca92bce7208af29dd33ba4720ce4122930fd4691cd23229235045df91551e6249246438cad191549267988d2322922efc8aa89191a824924821925923b23cb46458af9217e39ec7dd80c91b9939ee79890b71a4645245df915512324924821925915f2373414f8af11cf6069c73051d99ebe2efc8aa8d23229224648218b5d1a82476495d8aa123153cb65df915516ba348c8a48919167e3cb495d4f3194e2348c8a48bbf22aa246483d50439a464524386862f20854a4e6b592929a472efc6918f31238e3974730924b22a93cc65df91551e623a7472285f91d623974730924b9ebe350472a8b3f098a38b43138b5d1986492c9248b4d22453a765df91551d3a17446a08af51c5a322c75884c50bf22e9461b4af59ebe39747308b5b0d7636546a08af5237229c457283a917be33e47239058a3732bc46438c2124923e2c92591b8a6071cdc6ac8e491a964c0a74ece9d1ab2386472e8e61177e31b43a285771cca2b0475d8f8506064a9c643915516b63b4462c8d6523fa36e43028f82a54f3a7470c8d5918da4a9c3a24ebb9d3a38646ac8c6d0e8a4a9c74e8e191ab239747308bbf1d7617fc1a28c8722aa35dc924924b17f2454c5ad8f8b1da2410c62c920f245d3aee72e8d591c323a7463680071d7615dc6bb8e61177e45546078d4b219e37540c18d65244a35c45a291fe9cbb3d7c5df91551a46350472e8e55238e356470c8dbd1e623ac42fc8e451d3a31b40d387451cca42048468ac11c8e322c3e189a91aee211c7e98d711a5e2d147c289171e2e02a46d34e5d977e455472e83a9167e13145ac8ae51e5139767108a711b7a348c72e8f31177e3d2c5388abf1ab238646de8e9d18da1d149538a71227634544d48af0957f3cc472285f91d6238b489d8d1513522bc27a5ceff238e4afc7228e2d1d3a448c7a58edd157e31b42bb8dc922aa13148bc8d1515e23b248234abf977e340c8bc9154a2772efc8bc91549b7b3d7c6a08f311b2a0c7443d84e11b7a44ec55f8ded1c8a39042fc8e511d6238b472a90bf1f76448479891811b79448689092311a2a337439a8f969b7b1d6c2708dbc9a472efc6919154a4e7126c98f4d239ebe35047988d231b3a3a7472285f91d62456c72a4d239ebe2d746c08d4123b2346c69192731ebe42f46a084c51916348c6c091d919d22d5c8878ae71ebe348c26290bd19d22d5c8878f4b1c6a3cc48c485f91c8a35046458e4f09c2492472a8e4716ba2d2c6c091d91a06341c6888c6d198244842bb81c50e0e20946e4904f1d923c5c73589051e06498c02d904295cf2c4c8de8ae71a46131485e8ce91a82322c57a8d771ebe) (ReplayFast.packedGroup 6 0x34cc61f8006a52722449494cff9c8e17e467f8b571a2a33fa5abceb11caa18a46068a71233233cc95f8e3b18ba397c72385f91d6238b45ab8d9d19ce2e5c5ca905f172e2e548f387470736405c21a850b221637b40978e70a0bf2b94807905f1bda38241818747073639c480b8e2b234a10d4592919d2095349e6a18d271bd946765f882629a2b2d446ce8b97172a34548ce8747202e10d48ce8e950e8a0e6c71587470c5235746068a71197e40748bd835b17e2018c882910b203e37b46b1914919ca3f0a8bdccbf17fa45ec62291e1a3c2407a68ace470bf23ac472a51c583de451a85dcd5d11fe42ea807ce3d201e329a67fca7115ca0ea47ba8cff1fc94a4e0f791baa4fb357c35d88ff24f933ce6798e3b252647142628e70a38b33cc71d90b71c8e17e47588e2d2526471468a829f21d534565788d1522f239c2875cb5f1b9a2cf457090eb21b633d48808f7515423902679d29319e636949418e910dca49a459f8cc317b533ce6078d592526471485b8cf31b3a3e845aa8b570d4e13146f6829f15e23b0c0068737154e390c5ea8e711ea63c246ca85d109c2430c85484dd1d813b0e8678d771afe4af49188c291a2a2294957838b1d854af657292bc9ecf36542e88f6719ba430a7d0d1c52526391c2fc8d59181e3c147178f9f167a3e8494990b71c8e17e48e28d59181e3c147178f9f19e636749058b5116aa2d5c2628fb315e233847638b3d21b248c48c090c31ad23a6c9478e990aee2b3480f4ec7981e35647028e031d8e433c383800d15ba422a7d0cded15c20a0c6bb8cb4959b3d4c7384fb39c8e17e459e8ae11d6238b47d992bd24622b347d08e891e193e867698fa095bb3d4c7384cf3a16e33cc56e8b5119e642dc72385f9053e2bc468a90ed21b635e45d28bc3165a430c2e892bd246222946ac8c0f1e0a30647028ec7219e18dc1c691d11a7a4a8a56ecded15ba4a2c9188d151c52479467f8ad11aee3eba56ec29f15e14af61d492bc99e742dc72385f91ab2303c7828e2f1f3e2cf487590db19ea33cc56e9231159a2b8490b8aa118f92b7656e83a91fc939069188acd18f93b1e6078d591c0a380c867800d0e6e2a9c8428e111c863264784901517763b1a657ce3d13e232ba8ccce41233145667209158a34f390478791a69e4b45247924dcd95e63732802cee920092f767208bdc9703348c5c04fff9dd23ffa8abce411d5a455a95fce41257e38827afd25d1ebd4a8e9518e20a5bf348c96f8fc2a5134a247af511d9dd2447288acee9222944267749108a18745248614f3795e63cda723ce411c8d395672a8f5ea29f39048a74eb3a2923aca6f6ce411bd948c67748af32461380e7018e209fdb3ba45798fec9803452471c8c009c0b38147104efb9c823d7c72385f91d623952949cf5f1c82471460c90b71c8e17e460792931b3a3bec7af8e412526367460791c5216e391c2fc8c6325063ac434386e50c2238b472a8ba1025e37b4989902e98c739046ac8d9d181e42dc72385f91e0a318c83f8e4115e63ba46078d5918322f0c6b28c2b1906352c867829f034e35dc9898c2915e242a46f68e3d1f6d41fe7208b5716a236746078d5920fe42dc72385f91e0a38bc7cf902f226239048a48af31dd2303c6ac907f1c8e17e47828c1924923f4c57890c31c4e33749188b591d6238b2898cded226249847588e2ca4c339045798ee9229242dc72385f91ab23c147178f9f110e34e49058c191aee49849188f45159e08247ab8b390b32313486151319b5e30bc8958dc117aa1d1c74a90a91e7a407a77dd14d1c763ac462e8e2d1caa34e46aa8efb1b4a4a0c89890bf1c5e397c5a9812f1312472c6f687470736375c00a92571c5636946cf8bbd23ee40549a38eaea4af495c7cf86dd1a72329480a907d18d22d6c7574efb9c4239046aa91c51c8e17e47588e2d18ba3bec71d914d1b3a303c782907f1c062d4c72f8989239637043a38e9524a636cc440800d219e35dc6bf8e71025e37b4647829f034e2bc48548c211f1615ac3388dc31ada37ca647cc0f1c82391c2fc8e2f1f3e2d146bb8d551a72306462c8c1d25aa40546478bc91ec226a45298f892152365493887051ed22e3c9314f619c82391c2fc8e2f1f3e2d147b08af0a4af2d143829262a68f31a483e4d659a7235646078f05183230bc8958dc10e8e407c6b28c5925a936be7388f5321552d667208e211c8e17e470192af0cf63b4a817ce411c8e17e47178f9f16ae04bc6f6924915e2389c7588e2d205d4a4e7af8e41238a42dc72385f9252636949418eb11c5a395469c8d5516b239048a48d39216e369472385f90d0e1b949348611174238bc5ed92591f3e36bc47f89991bda397c29d8dff23ee46ec02d8eb3014a4d1a6d7d1490dca49a4343861117b6355469c8da50c4e47dc6ff8daf1b66016c75980a5268e3f8472f8e0b23952d668a68e3b18ba2d6472f8989217e38bc89892571f3e32dc72092831c8e17e47588e2d229a42fc6078c190e8e49ec898928318b62d6c757527b98d6494a65bd30f1e1637b457889f1196d4a4e7af8e41181e471472385f9252639045798ee9181e306485b8e470bf235647828c631a7249ec47f89991bda30248678d771852449c14f81a715e245d44f88fb719b61cec7b38fe519ea2cca893ce4115e63ba485b8e470bf238bc7cf91270376)))) (q (q (ReplayFast.packedGroup 6 0x3642628c809b9b33cc95f4cffa16e33cc67f8dcd1df62c447238d2b1dfe3bdc7238c151a7234ac77f8da51aba2f0c89c874707363a546eb8edf1c56220418c8015195e2d0c9948af110de191490d82851ade31d45dd8bc9179641344a38f9a977740545dd8f1b12ca3d246b18c1ca43730546ae8e471a563bfc89c874707363b7c7158da5195e2d0c9948af110de35dc3228e95063222042fc8eb11c5a34e47018d07243643848618d7f1ad2050c6999137209a3c8c5ff9015177602346388f489def38ec77b8e709623391c6798dcd1a563bfc77d8cff1b4a38bc5dc8b411c8e17e47588e2d24e62c4486f90dd1bda340c6838d7f1c06303414292a90e8e31741cd53299aba391c2fc8eb11c5a36946888ecb21c235fc9948d111c8e17e47588e2d1d96438414289891c0607dc2d38f8b248e46ec5a8901ca6534ca480a8bc719323c8c70181f71f16491c6db8e70995f0e6c7158edf0e8e391c2fc8c151aee437c86e8d071afe380c1428d6e9e17344476590dea273391c2fc8eb11c5a44e447f89991bda3c2c6d28d111d9632bc86f917516863b747384f0b95e23c2c1428e031a0e355c5a18e5e9aaf36946ab8b1321be39c45ea8f8b04b23b748544c5d9dbe38ac6b7cc99265240526e6ccff1b9a33cc6b792bf1c76456462e8a7115ca339c5cb8b951b4a303431491950e8e0e6c80b8e2b086a367c3148c0d1c7614445f88e709b3f37b4738926396862d748d287a5164a498c6cf8422a32b303453891e7201e37b474992429adf35bc12a8c15172e2e54314881d232a1d1c1cd90171c5632fc5a88be917da40748258c4717f935be95f8a71233235745728ce7172e2e546d28e470bf2303431493350e8e0e6c74a90171dbe38ac44084351ade3b7461e895f0a163e647018d071a7e2f548549169234e3e7c5a0851521bd30f66ae8a7123324cd43a38d6f1ea630f476e8b95172e405c21a8e0b08da0e6c3148c0d201e37b42888bf116a22f5480e90a90606442c6d88f851ae6344466d816d1b2a3d9272fce711ea642aa6abcb5d1b3a23fc95d87a51bd935be5ca8b971aba29c48cc93350e8e405c21a8e9511020e6c7158edf0c5230345728ce71b4a391c2fc8d6f12be142c7cc8e031a0e34fc7384d6f972a2e5c6ae8a7123324cd43a39017073618a4606900f1bda14445f88e709a7f2d0c8d290d7164a35fc1314f9986b63e644a38d3e97e310d47158a7115ca339c8d28b250846098c6388bf11c354cd63148c0d14e2479c954900f1bd9373672385f91d62395267fccf31c8e33fc6958efb1dfe373499a8e4719e634ac77f8d6f1ea6355c6ce88ff133237b48558e6316862d743d292bb170a397a6abd0b71c8e17e46b78eb11c5a3d4c6798d2b1dfe355c72385f91ea635745a18f351ace380c6838d772525355e89c87471d2a359c8f187451c06341c5ea8d571d2a1d143a390b71c8e17e47588e2d1ea635746ba8b51203a3eac71e8caf246242a41c58b9923be430a7d5cded1d2a048c79e8faa9aaf2bc46ab8645218642a46488d7724354cd671d8e711def391c2fc8eb11c5a38ec5a18cb915e235dc3228ef717b649c499a8b9116b6451a65ccb431a223b2c65c91c521bd486e683921b1cb63e2a89cce470bf23ac47168d5d182a44e48e990c523d62bc46bc86dd1c0634447658ded1c7a48c41c592af19da33647de93329acf3a543a2839b1dbe1d1c6ae8d671fb94a4e5a18e631972397c86f4f359c8e17e47588e2d182a44e486291eb15e21b747018ded1c7a48c47658f35255e07dc9494ecb91de3b2a949ccd91f15397e0f790fe9adf391c6798d2b1dfe35bc6ce88ff133237b472f8e710f4a4a4c5a18ff09adf33cc6b78e2d19c644ac6548e5ea257338c8958e5e9adf39c46b78e950e8a0e6c8248e2b0e8e478c5e18d5d182a34e47238d2b1dfe2d0c93e8c5518a230bc630929324ea35247b88f73101e3ad414287911afe478486b92f71a222f6c18e8af0a4fb35bc6548e5e9f7b07dc7c54ca99d2a1d1409188810e8e478c6548f3d0dba3ef45e4927d1f553cf674a87450e8e3cf46c8901e9adf42dc72385f91d62357460a8d6f1a563bfc8f5912b227243147018af10dba341c6f68e3d195e48c45ed838b1766477c8618d690eb63dc43a280071cbe421482e885b26a5478686e8f35193e2bc43228bda9b9b373471d8cff1c5e47847388e4719e634ac77f8e2f0bf23ac47168bb916823f7c6254dcd99fe38bc7238cf31a563bfc77d85f9177237347588e2d162237b447f8e470bf23ac47168f5319fe3bec6ae8cf31a563bfc5a090f71b0e2d446748b5f1ffe4274725818b190d392e7258ba5218635a485d87451d2a472c8454dcd99fe3bec7178e4719e634ac77f8dcd1b3a266472f8e71252649626e6ce470bf237347588e2c9b9b33fc85b8efb1772391c6798d2b1dfe37348f08b2096232d041418b1105062d0465a4b1196223e2a6b3cc0d1aba34e48f587471d2a1d146b34e2fa16e391c2fc8f9f1c5e2cc47904cb5883632d2643cce9190e391c2fc931f16823bec8f5874723c64bd465a531f9c06341c776931f200947860c58e7096432d0472385f916422d048f5874723c64bd465a4b219c063bb47c5841b19692ee685b8e470bf22b945708b2117713f7680e88251fba47826b3d1e31ace315c74b92d51ac6407a61fcd570286) (q (ReplayFast.packedGroup 6 0x4afc5df8bcf14e2391c2fc8d3b0d6a303c6f68e3d204239bc5df8a71181e37b40648e470bf2482c35a8e3d20463e7c5978dfd250e38ec7384e6f9cde3ac47164c0f977e3d4c35a8bc501922cbc69c8c0f14e2391c2fc8511258a1d1c74a8e0b24ea11b4619901d032e0c0c7c28d951e4a389c7588e2c9c4f391c2fc920b1c4e2d1466d914d1a323c1a8a6d14d21522d6c93881052366451a5a2d0231f3e2d140c58fa31f0249c463b8805163e3da2713cb05225244cc7cf83a91c4d40765a8901c9e4b2efc7388bd51e4a4a6c71d90a918e6430c69a82cd1ad6499a69dce470bf23ac472a4c13977e3d4c5e28c131a763f546278fda979f2f3c5df4b05960a2efa5e8cbd1177d3d4e6b08bbe97a72f4c5dfcbbf1ea62cec6798d17060a43a27a9cf53216e391c7178d2b1dfe305c86f8da5177e17e49188cf31df22efa918d2311a860a7c57891e51af222947018e051a9a39240068737154e42147088d6e9c5f29c45df8ef919e53d4e7a98e2f1a862efc59e8cf31a2e436a7a9ca71177e3be467950df9c8e437c7a98d2b1dfe42dc5b08cf3177e345c72385f91a8643a459f8e711b5e348490b8ba51ef61f544048aa1218643d487f8db717122e2c50f8d6b0cea362c5798dcb1909362e701829f1c0a3acc3838af1014a15946c58bfd226a45bc28f4b6199e63be45df4d43977e0c146794f5394e22efc77c8cf2a1bf33cc5df8d1721be29c46798ef9177d437e7178b3d060a43a25dfccf3177e437c843810f1ce1437e86f8f531a863bec5b08c1519e62efc6898e470bf24a1c5e18ded0dba4a949908b5f1232462c5a18ea0a64336bc4c481972642382465287471aee372480a90e1179a358c87a92651b2e430c1f68c009ac735fc69c90ff1b6e169c6b18c591c06353c9a752a599e62efc77d8d4316c24a945ea8919192d4a969438ded0dba4a9472385f921be3ac47168f531a2642a476292f721fe36dc8709293171a169c85584ad2022380c0cb8f8b218647ac8a986751bc9437e5df90df1ce1350e5b08efb19e6350c9438dec96c32efc6798b61177e2c245df8cf31c8e17e453892591ce22f546d78eb11c5a4a1c8b48ded21520c0c5ca8b9719e64a1c6f68efb181a29c483d8d9d24861d1c80b8b071c160ea46c78f531b6a34846748bbf1a26250c9918d950a4a2ee47338b810d6643fa5b0c10f210e39c2584cb091c5d437e6798d13168635dc86f5087804a064c87f4bb99772346c679908716c2469c7f68f9f223a2d0459a516999e645a48788f30961333cc72385f916123ac47164bbf9df64afc69c8cf3250e37b46908b511b4630646098d55177e3d8c36e8dc31d66473c6d28ee319e64a1c6f686dd09f235546098d211232462c4828dff1b06202402d90f521fe46ec749829f207e2bc46ca8d191f293b8e6d78ee3185e262498793210e8e329480a93472535473e6f686dd09f23d8c6aa8c131a7233cc14f91cf034e2bc498790c522ea34640478daf1b3a23f47ca4bbf9aaa304c60c8d3919e64a1c6f68da3177e369492c8ee318d633cc9438ded258a3a5464a4c6b9b5e4c3c3a391e318d52efe5dc8d551826306469c8cf3250e37b485b8e470bf22efc5fb8f051c5e453c6e08cf316be34846748e470bf224640c58b451eea36b45c28eb1200638b488e8b35168e3f7c8de4dc19b5e30bc0cb930f1b821d1c74a8e0b1fc200345bc8c59219e4b545ea8e71185235ac87f8d0d143e430c7588e2d19ba2bc44d490a91322404292cccf31a4224647ba925914e238ba635cc6b25352efe6098cf314e22efc83d8e951b3a4c026e1c0a5178635546098c191a721b746e191db13122abc61c81dca26b3b8c5ea90a8a1ff43fc73151cf9786306460787471d2a382c6eb9275001a005486791cf1e363f844c6913499bb33749088b59246132565df8c95182629c45cb8b9523324cd43a3839b0c52172421a8e2b1a12403c6388ded17d2144470d5335a3324cd25fbce49050a2fdc00653359aaa4cd2679ce470bf233cc87b8cff1d9636946e68f5f1d6238b48ad8d0f1676435c5898b231f162c345af8e571ffe447457b8b5521d1456e7238cf321ee33fc6e68ecb1b4a343c59d90d714e22d7c5728b231ffe395c88e9109162617e47af915b16aa2bdc7f68db51ce12bde57b8b0b0b4e44626e6ccf3257d3b2e7658dcd1c8e17e46798d2b1dfe33fc93991ad1aee3d7c64f8645219549ce85b8e470bf23ac47168cff19e634ac77f8b3b1a1e43dc7178bb924e6395c88e8185265e49cc8db93371f154cbe9188ee1265e47ec59d9284a35b2cec68790e89d9742dc6e68e470bf23ac47168cff19e634ac77f8b3b1a1e2bc476590d522b646b46bf9055182232e46bc8d9d1c8e17e47b38d791c8e17e471e923121b22b4470191df1e82354c8618d951ee13d9e6f68f67257a3eba65cce3b197239c282accff216e2bc47d98e2e9f5f48c486c8ad11c063ebc6a98cdd21863dc66b48f710e8a001c2bb908520aa35ba6e6ce4719fe373459d8b2319e643dc5388ae5194e4a2c1d48b5f1bda3ffc84b8b0f1a1e45e2587cb0f02d2391c2fc8eb11c5a2cec6878d7721aa357c5388ae51576456c8d691811fca367486890c319be07dc61f8ca30a1639ba587ce3b1ce1329e8cc8ae507524af47f28cdf194d2bde57b8b0f2006349480351099676343c59191a52212) (ReplayFast.packedGroup 5 0x4afc5df843b05b620746088bc10e8e375c6e480151e362f9c5f18701083a3acc16b8e131ed213746ca868521863e346b48e3aa0c341849448e5b1c05339e95f8bb714e22b943148ce7103a30446818b131bbe33d41cd8d771c562c0c93190ff17aa3f048544d03a57e340c6ae908716252d765df8f53257e2f048b384611bda2f6c21d8e71193e2d0c5ae8d27257549fe93f8efb17a62c1495f8e470bf22f44649915917ba3ac497e8b411c5a34447c5924111e63b825e8cbd317a22c1495f8bbf1c8e17e46ad8c0d26561d1c64991591d623eec716911f1f162d047768e03050a4aa46f6828324813c067238f011f152f765e88bdd1e6e17e49058fbaa3cf28845ed527f977e4afc582927f14e2391c2fc8eb11c5a3954606862923ce356c510839b1d2a3b7c5e28bbf160a4afc93f8e470bf23ac472a91e71d2a2204510895f1ab638b46618d3116822d0c7cf9129176e2f54854843b25be0b6c8d98b150d6e43fa698cbbf160a4afc5388e470bf23ac4661927f1caa479c74a88811442257c6ad8e2d1a6249bc7cf9129176e2c4c6898d071c76380c36c8f891aee36540a18b0321863b6487f4bc59bda2f148d28b4116863e7c7928bd522521aec47f90a91b3639646eb80151d2a048c4408e830e8e3a145298d5b1a722c1c5da8ca5183a30646b08f6a983b444460e51a5960a346c5db8db5110229c457291a5257e398c72385f9162643546898d071afe12b471d8e031b6604846fa51a59fda447472b4bc5977e4afc7a98d39178a2b946738bdb1ce2189c64f91a5164a445498483a923ee2dec76b8be099874afc6618b431ce1330e5df927f14422f6c5db8e71025e330a937ca711aee49ba86acbbf257e05a46988e470bf24352843d0871c752ede5db92bea1ab43546898d071c76302c70150d5a57e35dc86a527f960a4afc5388e470bf2482c7588e2d1caa49fc58292bf1b022f3c5388e470bf23ac47169181218632ec71e8cdb1f3e37b4894851111de4a7470192b70e8e3a5470590131b92048c2368e0f1ed949fe811913324fe3e7a68dcd1b257d36066c092bf977e4afc96486b5177e4afc96480c91a7645647dd4d3b97a62f4495f8c931a762bc47d9911ea57f4afc69d8a71167e4a2c6f64b3f967e3be459f8da3250636ba77cca711df238ec7384b3f94e22b945ae8b3f07524d126d7cbbf1b5e18dc6ac8a712302430c4f08d35059a17446b48dc69b5f36bc5388ae5167e2d741d484c51e5134ee69d8efb25922efc6aa932b0e8e303483c930f1a5a310a83ccbd117a62efc83c8fcb20b6304c62a8b511fb534b65df932b1432032435a8d2ca5932efc8ab92c89a77))) (q (ReplayFast.packedGroup 3 0x44cc5729108a2674afc5df9133193e11845ed5133a57e49fc5388e470bf23ac471691331aee4afc5df8c9f23cd35de6bb8f5ea2672c1468792bf15ca391c2fc920b257b4af489990231dc23e7a59dd27f16764afa687d27f1a1e4afa93fd27f178249fc72385f91ea62efc189927e9ea73d4c7588e5497834afc5e08af11a223c044778b5d1e164a4c5db8bd521c242a425691f721fd3c2e95f8bc115e22d7472385f91d6238b45ed8c9f1e162d0c7384b5d88c22efa780cb051e012f061898bbe9ea73d4c5df8b05257e29c472385f91d6238b412a8bc116ba459c2308ded176e38f48998ce716862f5485482db20c2) (q (ReplayFast.packedGroup 2 0x2edc5df8b0517ba2b8495f8d0f1dc12c165828f0097bb2f745e94b3ba57e343c59d8b12977f11845df4bd3960a2f4c6494b059a1e4afc5828d1b167629c493f8db51c8e2c4c7f6911d15ca395a723cbbf176e11845df8b051a1e4afc5db8a711c8e17e47588e2d24162b9451092bca4ff49fc95f8a711ce2) (ReplayFast.packedGroup 0 0xb051676)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080020000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080020000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j12.mpr trivial)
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,101,102,106,161,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b80,b87,b93,b102,b120,b121]) rfl
