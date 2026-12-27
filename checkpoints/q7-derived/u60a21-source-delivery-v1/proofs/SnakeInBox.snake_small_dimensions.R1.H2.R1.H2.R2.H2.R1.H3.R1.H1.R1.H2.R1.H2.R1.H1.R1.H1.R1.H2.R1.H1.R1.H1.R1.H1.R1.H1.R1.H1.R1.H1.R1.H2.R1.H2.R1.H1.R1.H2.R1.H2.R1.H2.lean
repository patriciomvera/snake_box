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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473271)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 134702591025205) (leaf 99509359386645)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4391291) (leaf 1030033819615609698665949691936)) (leaf 69827243532351)) (.fork (.fork (leaf 53008689) (leaf 112705378295877)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66527500738633)) (leaf 4407703)) (.fork (.fork (leaf 53330676293661) (leaf 464584073995)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 97318390276241)) (leaf 85214231765019)) (.fork (leaf 76425118900227) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 70926889607277)) (leaf 4227373)) (.fork (.fork (leaf 4325683) (leaf 141304358904033)) (leaf 4522389))) (.fork (.fork (.fork (leaf 42817151055) (leaf 52642485)) (leaf 4358525)) (.fork (leaf 57613155) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 42280214599)) (leaf 124808194449539)) (.fork (.fork (leaf 4587981) (leaf 4309321)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 43756789853) (leaf 62126769446957)) (leaf 4325755)) (.fork (leaf 48856629288) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 17044242358287)) (leaf 4243763)) (.fork (.fork (leaf 4424109) (leaf 97318389293101)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4227425) (leaf 1049828770395719859609753681960)) (leaf 136904298930377)) (.fork (leaf 58022805) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 56695539)) (leaf 132507192058031)) (.fork (.fork (leaf 113811198697607) (leaf 118207768879239)) (leaf 4309291))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4440571)) (leaf 4571547)) (.fork (leaf 136901614297269) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 85218258280459)) (leaf 35737416605737)) (.fork (.fork (leaf 58384665) (leaf 135804250415303)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489645)) (leaf 123709622509769)) (.fork (leaf 58384693) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 53331750363153)) (leaf 45501833335)) (.fork (.fork (leaf 127008828317795) (leaf 70926889590881)) (leaf 4522493))) (.fork (.fork (.fork (leaf 450892194535) (leaf 140204578889967)) (leaf 56138415)) (.fork (leaf 4473315) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 827006209981051255601953849358)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 136905372803241) (leaf 55040553)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 52828443) (leaf 140203773255855)) (leaf 140202833862815)) (.fork (.fork (leaf 56187573) (leaf 841863304062557166928214392852)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4555249)) (leaf 4506061)) (.fork (.fork (leaf 4227457) (leaf 132506252353737)) (leaf 4538755))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 46574649350)) (leaf 53332689952847)) (.fork (leaf 100617059360903) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 123709890863261)) (leaf 139103053652125)) (.fork (.fork (leaf 4374801) (leaf 443777786579)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 56154801)) (leaf 53330676293649)) (.fork (leaf 120406926319643) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 141303956250849)) (leaf 35736342749201)) (.fork (.fork (leaf 34636696870935) (leaf 54499815)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4440523) (leaf 445120127705)) (leaf 18144022437905)) (.fork (leaf 130) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 132506252353681)) (leaf 80814775779332)) (.fork (.fork (leaf 140202833862871) (leaf 121510330736797)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4424189) (leaf 50064736314)) (leaf 4260161)) (.fork (leaf 4473319) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 132506252353741)) (leaf 137997233119347)) (.fork (.fork (leaf 4276505) (leaf 57432909)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 92919001325703)) (leaf 4391251)) (.fork (leaf 583) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 136905775440055)) (leaf 4407759)) (.fork (.fork (leaf 453979579121) (leaf 57629541)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 43431850270727)) (leaf 985462536780692576485103419406)) (.fork (leaf 437334549187) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 55974555)) (leaf 53331750412361)) (.fork (.fork (leaf 95115071037453) (leaf 53975463)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4571575)) (leaf 140204444672231)) (.fork (leaf 85214231748619) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 440556167885)) (leaf 4391263)) (.fork (.fork (leaf 57056031) (leaf 112706183602251)) (leaf 53582199))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 762606125262424593148619816980)) (leaf 43432789811215)) (.fork (.fork (leaf 4374789) (leaf 55531042086981)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 66524816023605)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4374849)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4407727) (leaf 4243741)) (leaf 53332287299617)) (.fork (leaf 4538777) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 116008879808643)) (leaf 24740152582149)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 812149115899509319876720754696)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4506097) (leaf 4243717)) (leaf 454248047345)) (.fork (leaf 136904298930329) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53332555735117)) (leaf 53332690001951)) (.fork (.fork (leaf 57662313) (leaf 4260113)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53332287299657)) (leaf 452368769771)) (.fork (leaf 935920755438411884356153589818) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 141300197744801)) (leaf 132507057627309)) (.fork (.fork (leaf 135805190037703) (leaf 117110136348821)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 119311441764563)) (leaf 120407194820635)) (.fork (leaf 693292364427837485998026178580) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 127008962797667)) (leaf 129208120270947)) (.fork (.fork (leaf 44535388905489) (leaf 112713163448397)) (leaf 4325717))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 454113813233)) (leaf 42336097181701)) (.fork (leaf 4211023) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 96216999387271)) (leaf 139100905971885)) (.fork (.fork (leaf 4243837) (leaf 4456841)) (leaf 4211007))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 53286355050)) (leaf 461765157637)) (.fork (leaf 70927023825015) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 48934106603545)) (leaf 443509318355)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 106115288703129)) (leaf 4211015))) (.fork (.fork (.fork (leaf 58384741) (leaf 136904835915945)) (leaf 69823350956087)) (.fork (leaf 4276533) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 51132995575837)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 35738356211743) (leaf 1049843277800703140339202981928)) (leaf 4227357))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 881482221023039860632889884708)) (leaf 123705863954577)) (.fork (leaf 1143928535577249675705230868558) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 123709622395033)) (leaf 68725718556749)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 130304812884013)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 141303956299993)) (leaf 99513654485013)) (.fork (leaf 70927023611969) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 112706183602245)) (leaf 122606352326811)) (.fork (.fork (leaf 4489697) (leaf 124806046703747)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4292893) (leaf 140204444672215)) (leaf 39035280089091)) (.fork (leaf 4325697) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4522393)) (leaf 70926620958785)) (.fork (.fork (leaf 99515801968661) (leaf 127005338427527)) (leaf 4210983))) (.fork (.fork (.fork (leaf 48453926946) (leaf 127005338443943)) (leaf 53332287332425)) (.fork (leaf 4243835) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 226)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 57465681) (leaf 112707257475149)) (leaf 4407803))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 53332690001999)) (leaf 58384685)) (.fork (leaf 128106594902153) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1158785629216065251710269030484)) (leaf 98)) (.fork (.fork (leaf 647) (leaf 119311441666201)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 67627817787491)) (leaf 841863303177095435342177665044)) (.fork (leaf 88521223397517) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4571565)) (leaf 141304358985975)) (.fork (.fork (leaf 623) (leaf 18144022454287)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42145980485) (leaf 970595771292620742025836265480)) (leaf 4407799)) (.fork (leaf 4210951) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 95118293082253)) (leaf 4555181)) (.fork (.fork (leaf 50601672770) (leaf 103916265447477)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 49796268086) (leaf 139104664461493)) (leaf 4440493)) (.fork (leaf 871577492225609516479488393248) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1183547452611514839356069363806)) (leaf 100615985488007)) (.fork (.fork (leaf 138003407790235) (leaf 34636696870927)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 99517816152117)) (leaf 127008023060679)) (.fork (.fork (leaf 112707257344069) (leaf 47832447000599)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1084492905179650891422031331382)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 469013799703) (leaf 4571583)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 57285435) (leaf 119311307448473)) (leaf 4210959)) (.fork (leaf 4260169) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 50467438656)) (leaf 4210967)) (.fork (.fork (leaf 107211712913411) (leaf 86322064891931)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 112705378295821)) (leaf 131407277777123)) (.fork (leaf 53332555767837) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53385567)) (leaf 98416693764227)) (.fork (.fork (leaf 136905641205941) (leaf 87421711769627)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4292891)) (leaf 4555235)) (.fork (leaf 123709085196433) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 112705109844037)) (leaf 80823433846787)) (.fork (.fork (leaf 69827243728991) (leaf 48934106112023)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 54139323) (leaf 841863304062557166928214507588)) (leaf 4325661)) (.fork (leaf 4489725) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4456895)) (leaf 464718308107)) (.fork (.fork (leaf 4489679) (leaf 110512261243017)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4587983) (leaf 114912724066501)) (leaf 30238650343447)) (.fork (leaf 112711552868493) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4292961)) (leaf 68726792233005)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 643)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4522453)) (leaf 66527500640329)) (.fork (leaf 4588027) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 127004935774343)) (leaf 123710025179297)) (.fork (.fork (leaf 137997233119323) (leaf 136904835899561)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4424185) (leaf 4342041)) (leaf 871577492225609516479488393296)) (.fork (leaf 101716973494325) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 123708011454621)) (leaf 121509793341517)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 137996964618331)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4276485) (leaf 466060649233)) (leaf 439079592649)) (.fork (.fork (leaf 45636067449) (leaf 4473257)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 132504104607917)) (leaf 57645927)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 836910939368709853920291733522)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 123709085556937)) (leaf 1030033819615609697566438064160)) (.fork (leaf 53332287348809) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 432904823479)) (leaf 35736342732817)) (.fork (.fork (leaf 7194383321030331514884) (leaf 53331750412305)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 443375084243)) (leaf 822024830477183337389646970892)) (.fork (leaf 29138736029701) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4374811)) (leaf 4309253)) (.fork (.fork (leaf 4440475) (leaf 931005867666333557036501762104)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4538779) (leaf 53331750395921)) (leaf 112707257376845)) (.fork (leaf 140204713140347) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1247918824308831417896466317432)) (leaf 4424161)) (.fork (.fork (leaf 4424177) (leaf 53025075)) (leaf 58384669))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 85222151577731)) (leaf 4276521)) (.fork (leaf 641) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 72019286777859)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 457201197817) (leaf 141303419248833)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53328528744465)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522457) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 475188568873)) (leaf 99517413531813)) (.fork (.fork (leaf 4571573) (leaf 99509896421429)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 55450203) (leaf 66524279136309)) (leaf 114912858317001)) (.fork (leaf 68727597867061) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 101717107974297)) (leaf 4538785)) (.fork (.fork (leaf 70926889607261) (leaf 1030033818471898054197563752480)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571585) (leaf 85221748859011)) (leaf 473980461859)) (.fork (leaf 136905372803273) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4538829)) (leaf 35737953558581)) (.fork (.fork (leaf 66526426882073) (leaf 56875785)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 708149458509379421723259224078)) (leaf 639)) (.fork (.fork (leaf 141304358969569) (leaf 4456849)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 53614971)) (leaf 53778831)) (.fork (.fork (leaf 141304224751841) (leaf 54843921)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 87421577420827)) (leaf 111610833232003)) (.fork (leaf 132505178595533) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 134702322327605)) (leaf 615)) (.fork (.fork (leaf 120407060602907) (leaf 4366867)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1163730740281207899548793618518)) (leaf 110512261111943)) (.fork (leaf 4374813) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4489647)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 99509896388629) (leaf 1105924)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4571523) (leaf 673482905652448238364382052364)) (leaf 123709890928845)) (.fork (leaf 4424105) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 47782756376)) (leaf 56531679)) (.fork (.fork (leaf 17043571204103) (leaf 5021876)) (leaf 4571535))) (.fork (.fork (.fork (leaf 4522401) (leaf 688339999733990172990103502854)) (leaf 4407743)) (.fork (leaf 66527500738601) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 54712833)) (leaf 4210987)) (.fork (.fork (leaf 58203051) (leaf 4292941)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 476933612333) (leaf 625)) (leaf 55056939)) (.fork (leaf 473577759523) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1143923699357457876775989264462)) (leaf 96217938911367)) (.fork (.fork (leaf 51407077454) (leaf 4440525)) (leaf 4506063))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 118209782145159)) (leaf 140200686117039)) (.fork (leaf 631) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 16084238292916330507)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 44) (leaf 657)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4571561) (leaf 457335431929)) (leaf 727958917284696619459446849542)) (.fork (leaf 48934106505241) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 99513654517813)) (leaf 106114751783085)) (.fork (.fork (leaf 4424097) (leaf 72018481422339)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 460020114175) (leaf 451026428647)) (leaf 53332555767885)) (.fork (leaf 136905775308983) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4342045)) (leaf 52229017165851)) (.fork (.fork (leaf 124802288099427) (leaf 70927023824991)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 72019286745091)) (leaf 52231030431771)) (.fork (leaf 16079734143533146123) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 48933972287513)) (leaf 66526426767385)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4268551)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4227393) (leaf 57990033)) (leaf 851768033450251791294591041608)) (.fork (leaf 123709085556881) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 123709085573325)) (leaf 56171187)) (.fork (.fork (leaf 64328477483107) (leaf 53332287348761)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 105015105904783)) (leaf 85218258313243)) (.fork (leaf 4358501) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 140204578791547)) (leaf 72019286728707)) (.fork (.fork (leaf 67626206978075) (leaf 1064700371882249584611597336622)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 139103322218709)) (leaf 4522491)) (.fork (leaf 4588017) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 135805324288227)) (leaf 70926889607285)) (.fork (.fork (leaf 53795217) (leaf 51129505521691)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 21442020302851)) (leaf 95115071070253)) (.fork (leaf 30238247673863) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 693292364427837482149534138376)) (leaf 54494462076)) (.fork (.fork (leaf 92918464454791) (leaf 140203907735783)) (leaf 55827081))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4489713)) (leaf 4399639)) (.fork (leaf 4227417) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 30239321546759)) (leaf 4440573)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 138003542139035)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4506083) (leaf 4571571)) (leaf 69827243728959)) (.fork (leaf 141302345244833) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 43354087511)) (leaf 4424149)) (.fork (.fork (leaf 40132468775) (leaf 4563499)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 57809787)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 53330676293663) (leaf 56924943)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 455858856691)) (leaf 457066963705)) (.fork (.fork (leaf 105014032031895) (leaf 29139004465157)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 67626072694811)) (leaf 55958169)) (.fork (leaf 18143888236565) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 124808731320451)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 123709622493337) (leaf 4473303)) (leaf 55433817))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35736342749209)) (leaf 51944013910)) (.fork (leaf 132503030833297) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 92919001391241)) (leaf 44535388905541)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 132507057823917)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4407775) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 46734143692805) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1134023806189564056888371396682)) (leaf 123709622493385)) (.fork (.fork (leaf 4440533) (leaf 68727732084829)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 673) (leaf 26)) (leaf 955748349207967563039883952259)) (.fork (leaf 4235779) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 29139004497941)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 444985893593) (leaf 633)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 54352341) (leaf 4358445)) (leaf 56892171)) (.fork (leaf 655) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 460154348287)) (leaf 4538839)) (.fork (.fork (leaf 130303739125805) (leaf 693292363247137775041065943048)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4260137) (leaf 1257824460501553204927940493436)) (leaf 4342043)) (.fork (leaf 130303739076653) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4456951)) (leaf 69823350956063)) (.fork (.fork (leaf 4292907) (leaf 85218258296859)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4374827) (leaf 70927023808609)) (leaf 136901614280857)) (.fork (leaf 4506001) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 139104933028021)) (leaf 437603017411)) (.fork (.fork (leaf 136901614280873) (leaf 4358443)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 88521223397525)) (leaf 114912455172233)) (.fork (.fork (leaf 4325729) (leaf 4555257)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 123708011454623)) (leaf 123705863938193)) (.fork (.fork (leaf 4210971) (leaf 137997098901595)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4325659) (leaf 4227369)) (leaf 134705544077493)) (.fork (leaf 58399683) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4407687)) (leaf 434515632827)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4260135)) (leaf 57269049))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 45099130993)) (leaf 67627683438675)) (.fork (leaf 464449839883) (leaf 88520954929289)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 136904298930391)) (leaf 57088803)) (.fork (.fork (leaf 140203907735727) (leaf 732911281978543932467369508872)) (leaf 681))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4538831)) (leaf 112713566560333)) (.fork (leaf 4555177) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4211027)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 53565813) (leaf 4505991)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4538837) (leaf 4588003)) (leaf 4588001)) (.fork (leaf 1005271995260933923337441165334) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 137997233135739)) (leaf 48934106603603)) (.fork (.fork (leaf 132506789404841) (leaf 4571567)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53221707)) (leaf 4456953)) (.fork (leaf 101716972740661) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4571553)) (leaf 53331750395977)) (.fork (.fork (leaf 42334217707533) (leaf 53332555702301)) (leaf 4342019))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1084509830141125496230477217846)) (leaf 445254361817)) (.fork (leaf 121509793800269) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4260111)) (leaf 136905775440087)) (.fork (.fork (leaf 4522451) (leaf 4309327)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 649)) (leaf 4456865)) (.fork (leaf 48933703852101) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 29140078338053)) (leaf 635)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4522395)) (leaf 4456945))) (.fork (.fork (.fork (leaf 601) (leaf 78624276406403)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 66526426865689) (leaf 4407779)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 119310501748873)) (leaf 4505993)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 125909316690019)) (leaf 4522419))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4211019)) (leaf 653)) (.fork (leaf 105015642808479) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 452637237995)) (leaf 4522421)) (.fork (.fork (leaf 130307497500845) (leaf 106115557138605)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 66526963769429)) (leaf 629)) (.fork (leaf 4432411) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 648721082183211673325238550535)) (leaf 139103322218701)) (.fork (.fork (leaf 575) (leaf 140200551833759)) (leaf 4456919))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 461630923525)) (leaf 599)) (.fork (leaf 4497955) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 59930430972003)) (leaf 86322065793051)) (.fork (.fork (leaf 55614063) (leaf 4440501)) (leaf 4522465))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4358523)) (leaf 45631544647683)) (.fork (leaf 127007083520135) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 88520417992841)) (leaf 54876693)) (.fork (.fork (leaf 100617059377319) (leaf 66528305913909)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 42334217674757)) (leaf 129207851311203)) (.fork (leaf 1030033819615609698666218127392) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54155709)) (leaf 5014110)) (.fork (.fork (leaf 4276503) (leaf 53762445)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4489723) (leaf 127008828350631)) (leaf 673482905652376172523805573128)) (.fork (leaf 52212482138) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 85214097530899)) (leaf 727958917284696619459513999394)) (.fork (.fork (leaf 58384725) (leaf 871577492225609516479219892256)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 122) (leaf 4538775)) (leaf 54122937)) (.fork (leaf 138003407855771) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 38521659407)) (leaf 57449295)) (.fork (.fork (leaf 44535523156041) (leaf 58384737)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 55531042054213)) (leaf 106114751766673)) (.fork (leaf 44535523123217) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4407683)) (leaf 99509627953173)) (.fork (.fork (leaf 106115691372719) (leaf 1158785629363652716749034913876)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 58384671)) (leaf 4596271)) (.fork (leaf 85214097530891) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4342021)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 54663675) (leaf 58039191)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4489633)) (leaf 4456879)) (.fork (leaf 4358441) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 673482904471784551806394269704)) (leaf 57730333810761)) (.fork (.fork (leaf 141300197695649) (leaf 7129)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 58219437)) (leaf 70926889394241)) (.fork (leaf 4555201) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4243797)) (leaf 58384647)) (.fork (.fork (leaf 132503030849709) (leaf 88521357615247)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 40266702889)) (leaf 130304007577645)) (.fork (leaf 439213826761) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4391293)) (leaf 4440531)) (.fork (.fork (leaf 4571529) (leaf 89619258433539)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4571543) (leaf 469148033815)) (leaf 139105067163771)) (.fork (leaf 56908557) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4465183)) (leaf 127008023044231)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4506057)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 438945358537)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 441898509007)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 99516339658901) (leaf 585)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 123708011454617)) (leaf 4473301)) (.fork (leaf 665) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4538761)) (leaf 455456154355)) (.fork (.fork (leaf 112706183635021) (leaf 4407755)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 452503003883) (leaf 39058595863)) (leaf 4407783)) (.fork (.fork (leaf 57105189) (leaf 4489665)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42951385169)) (leaf 645)) (.fork (.fork (leaf 21441483431939) (leaf 47380054034)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 107212249784323)) (leaf 101717107974313)) (.fork (leaf 138004481728715) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 128108474425541)) (leaf 55401045)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 68726792429613)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 53598585) (leaf 57072417)) (leaf 87421443301511)) (.fork (leaf 99509359501333) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 67627683438643)) (leaf 55253571)) (.fork (.fork (leaf 106113677861009) (leaf 56515293)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 53926305) (leaf 16084304263614980227)) (leaf 4571537)) (.fork (leaf 55073325) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4407707)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53017886822) (leaf 125908377215173)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 139105067032699)) (leaf 136904835801289)) (.fork (leaf 135804653084887) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4292929)) (leaf 46732801122309)) (.fork (.fork (leaf 70926621024345) (leaf 437468783299)) (leaf 172))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 43435608825863)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53959077) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 679)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4292909) (leaf 66524279119897)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 58384681) (leaf 127007486189767)) (leaf 138004616012003)) (.fork (leaf 1158785629363652716749034520660) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 478275953455)) (leaf 87420906365063)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4342031)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 15971647750865510403)) (leaf 671)) (.fork (leaf 593) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4440499)) (leaf 68727329169461)) (.fork (.fork (leaf 44964896879) (leaf 1247920940039705221737177874552)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 47830836387863)) (leaf 4530727)) (.fork (leaf 443643552467) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 68725987057749)) (leaf 4407731)) (.fork (.fork (leaf 461496689413) (leaf 58384705)) (leaf 4489627))) (.fork (.fork (.fork (leaf 56367819) (leaf 4325753)) (leaf 861672762837928402911926845468)) (.fork (leaf 140204578824383) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 53328528793617)) (leaf 114912724033613)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 140204310323383)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1143928535577249675704961974350)) (leaf 469282267927)) (.fork (leaf 4522431) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 138004750229731)) (leaf 66526426865737)) (.fork (.fork (leaf 464852542219) (leaf 4555255)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1242968575382764907675556167798)) (leaf 4227333)) (.fork (leaf 95111849844781) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 58384719)) (leaf 54532587)) (.fork (.fork (leaf 88521357598865) (leaf 35736342732825)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 55237185)) (leaf 114912724066449)) (.fork (leaf 31339638497305) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4555259)) (leaf 58384717)) (.fork (.fork (leaf 4522423) (leaf 99517815234611)) (leaf 4424117))) (.fork (.fork (.fork (leaf 4374809) (leaf 130306155323469)) (leaf 250)) (.fork (leaf 83022322917507) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4210947)) (leaf 58186665)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4465183)) (leaf 4325657))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140202833862863)) (leaf 931005867666333555936184696888)) (.fork (leaf 1228113899115946189564484649072) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 43891023967)) (leaf 58006419)) (.fork (.fork (leaf 117111747322053) (leaf 473711993635)) (leaf 4424141))) (.fork (.fork (.fork (leaf 4391269) (leaf 827006209981051255601953849414)) (leaf 74225826193411)) (.fork (leaf 101716973658265) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 66528440148023)) (leaf 123710025162959)) (.fork (.fork (leaf 4456959) (leaf 46734412161093)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 51132727140421)) (leaf 35737953542169)) (.fork (.fork (leaf 4407767) (leaf 140204577906811)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1138976170883411369896697168012)) (leaf 29140078370853)) (.fork (.fork (leaf 123709622509781) (leaf 737863646672391243276268879882)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 14844950634499)) (leaf 53942691)) (.fork (leaf 931005867408065628105368862776) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 69825498701903)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 56548065) (leaf 46173003905)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 136904835670185)) (leaf 436126442177)) (.fork (leaf 4456905) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70926620958809)) (leaf 52822711)) (.fork (.fork (leaf 4530727) (leaf 4407695)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 2163392811492445440261135065858036871672676356)) (leaf 91819355463811)) (.fork (leaf 58384761) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 54893079)) (leaf 4309265)) (.fork (.fork (leaf 31339772813353) (leaf 34638307581975)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4506029) (leaf 124807791796355)) (leaf 46843117578)) (.fork (leaf 53823291506) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4309289)) (leaf 132505178546321)) (.fork (.fork (leaf 141304358985951) (leaf 1228113899115955198962762645616)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 767577834835439091427274276902)) (leaf 95111044505643)) (.fork (leaf 99517816021045) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 70926621139033)) (leaf 54303183)) (.fork (.fork (leaf 47834058006599) (leaf 123705863938201)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4325757) (leaf 55630449)) (leaf 4358463)) (.fork (leaf 110511187435657) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 132506789388489)) (leaf 70926621139049)) (.fork (.fork (leaf 140204578660475) (leaf 33538661785629)) (leaf 43432789794823))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 44535522664463)) (leaf 53331750412365)) (.fork (leaf 4432411) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4505987)) (leaf 4342105)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 97318390292525)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 4473337)) (leaf 4456961)) (.fork (leaf 124805644050563) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4424137)) (leaf 4587977)) (.fork (.fork (leaf 70927023349823) (leaf 135805726941411)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4325695) (leaf 103915728511021)) (leaf 131407143362735)) (.fork (leaf 132506789388457) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 141304358969585)) (leaf 141304358772929)) (.fork (.fork (leaf 4276601) (leaf 4555261)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4563499) (leaf 76424849481731)) (leaf 141304224555201)) (.fork (leaf 137997098901619) (leaf 4538847)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 931005867666333557035696324664)) (leaf 4260193)) (.fork (.fork (leaf 48051224604) (leaf 1262776220732490710621275799678)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53332287348821)) (leaf 132506789159081)) (.fork (leaf 55530505150469) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4473299)) (leaf 138004481663099)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 53332287234073)) (leaf 4325655))) (.fork (.fork (.fork (leaf 455724622579) (leaf 109411541508227)) (leaf 1158785629363639204299945443412)) (.fork (leaf 88521223381137) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 100615985504407)) (leaf 688339999733990172990170652690)) (.fork (.fork (leaf 55528894341157) (leaf 1129071441495734758279226654792)) (leaf 53002939))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 141304224686305)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4424129) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 118210990497927)) (leaf 136905372803303)) (.fork (.fork (leaf 53205321) (leaf 120406926254107)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 435992208065) (leaf 123705863954585)) (leaf 140204578889919)) (.fork (leaf 141303956250817) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1238016210762704572061983604852)) (leaf 4587989)) (.fork (.fork (leaf 53332689936415) (leaf 109410601984131)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4538769) (leaf 577)) (leaf 135805190037671)) (.fork (leaf 473846227747) (leaf 668530540958600925356526526474))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d43b1827f1a3329ac68bc609154d34564d984529a27340c1d380d310121d8c304869b154e30a4688c27f19e9343e329860f092a2ea41ff832e99eb28d467a8b1716322644297808f099d33d666f8941022221540478991163a14ba686cd091a0634342c78a6b0c1223ec0698cef154e09fc0478cf50a5e2d3461182de99eb1bd42c78a6b0c12034c47d8cf49a1b340c68488fb0b1e034c5a88b571a170b7c60f869a9a131bd4681c2331a0f231413f8a351a0a341c58c8b1d1a05341e68383010f9623141b8827f150e023c5f6852e9a0f0444267894119be2c5c4c88be517ce14bc54386bf06e21f2a682cb1b163e340e5668cdf1322340642a894099ff0c841ff849499fb12341d381250fce2b4431780f11422041c4984cfb891a30ac6128af1006e1a0c67cc69b169a0b7a67bc4530a5d33d634d8cef18522a9c297827f011d33c65168cf099e71aec678c7e508d533be6778b4d16aa0b7c6108a8699df1a6c60f8c2705be2d3c5434ced88fa2efc3fc4ceb97822f14674c47d197a1fe2673c32f178225a465f847c99cb296c671c9db19c32b6c1c94cdf8e7e189a66ec74f0b6d336e1cb85b699b315fc2db4cd793c216da66ac6750b6d334e15785b699a31fcc2db4ccf88f216da666c03f0b6d332e38a85b6999309942db4cc78b6e10fc0f54cc58b6e0bbc0f54cc38b6e20f40f54cc18b6e249c0f54cbf8b6e16ec0f54cbd8b6e0f540f54cbb8c3a1a9a65cc24b0d4d32de21486a6996b017c3534cb395861a9a658c8390e6a16da657c839070e16da656c83911ae16da655c8390ace16da654c96b1071329e2ff8838994b08a441c4ca3808e20e2650ca9f1071327e38d8838993b22f441c4c9b8a8a20e264cc8471071325e3bf8838992b20e42d584b8992720e40ee84b8992320e434e84b8991f20e417084b8991b20e425484b8991720e407784b8991320e454584b8990f20e445484b8990b16dc10280fa990716dc1f580fa990316dc00f80fa98ff16dc57e80fa98fb20e442183d098f720e426083d098f320e408183d098ef20e449783d098eb292c3534c7386861a9a638c8950d4d31be28d86a698db053c3534c6b93021a9a634c6110d4d319e11d86a698cb1e643534c63883a1a9a630c0550d4d317e20086a698bb1a9c01e82ec98b71a9c54c82ec98b31a9c1b182ec98af1a9c29d82ec98ab1a9c0b482ec98a71a9c4cf82ec98a31a9c13182ec989f1a9c3db82ec989b1a9c03d82ec98971a9c50f82ec98930f4405e8838988f0f4452c8838988b0f4436d883898870f4418f883898830a0c07d4c3f88b203ea61ec09501f530ee51d80fa98731b0c07d4c378ee603ea61ac3b901f530ce48980fa9863128c07d4c2f81f629fc4914c2d81f60d444914c2b81f614a44914c2981f626344914c2781f6187c4914c2581f609344914c2381f610ac4914c2181f601844914c1f81f62b144914c1d81f621241e84c1b81f613141e84c1981f604141e84c1781f624d41e84c158ec21a9a609c3a50d4d304647c86a6981f0f442c680fa981b0f440e280fa98170f444fa80fa98130f4434080fa980f043c1e84c05927e0f42601c5cf07a1300601083d097ff2bfc1e84bfd8ee20f425fdc3b707a12fe648583d097ef0f440ab800097eb0f444c3800097e70f4430b800097e30f44122800097df0f443cf800097db0f44212800097d70f4402d800097d30f4455d800097cf0f44397800097cb0f441c0800097c714040f54be18bfa07aa5efc22503d52f7602081ea97b72a740f54bd986d207aa5ebca2303d52f5617a81ea97a721040f54bd1897a07aa5e7c1eb161e16da5e6c1eb0f0a16da5e5c3c903d52f260f58a150b6d2f1e0f582e50b6d2f160f584b10b6d2f0e0f58a930b6d2f060f5835f0b6d2efe0f588b30b6d2ef60f588c709712eee0f5855309712ee60f589b909712ede23282ec976b028c1764bb3948e0bb25d8c69909712ebe16e84b8975b20ac25c4bab8972189441c4ba989720a7441c4ba783d605444914ba583d6260c4914ba383d6184c4914ba183d608f44914b9f95de0bb25cec18f05d92e6e4e082ec9733196c1764b978fb20bb25cac46105d92e4e176807f0d4d2e461768a210d4d2e3e35582ec971b0bb417886a697170bb42de86a697130bb40f886a6970f0bb41eb86a6970b0bb400486a697070bb42d786a697030bb407986a696ff123c1764b7d8b3a248a5bdc1cf12452de6502892296ef1a4c4914b7585a2248a5b9c82112452dc624e892296df038c4914b6d94f2248a5b5cabd12452da6398892296cf0e0c4914b6592461f7c07d4b639246028407d4b619246291407d4b5f8d9a248a5aec92310c203ea5adc923023603ea5acc9230bba03ea5abc92307e203ea5aac923004e03ea5a9c92315c603ea5a8c923073603ea5a7c92311d603ea5a6c9230b0203ea5a5c9230a5600025a4c92302b600025a3c923131e00025a2c9230c4600025a1c17705d92d064d582ec967f19141764b3d84e60bb259dc7c105d92ce622482ec966f00040438922966b000435a8922966715640004b31830e0002597c9bd00012cb632a800096570a1c0004b298fa60002593c00112be0f42592c0010bee0f42591c21f00012c8600088b507a12c7e000899d07a12c76000863707a12c6e000843d07a12c66000807907a12c5e0008a1d07a1) (ReplayFast.packedGroup 6 0x112751c2b50105338e1ff8ce301853a8650188909d3f198c4e584dd02e61d5474d82b505ee020a74ec59b0e6d3a6e54d8da10e2d3a6641788ac9d2f29ac2c784e913a23a56038893102c2212c2d684aa9d2712ac0b080709d230fbc0c44e8f9982331c23e8cff92d2338467f860e9ca7394c1514e8d983a31f464181f29d1706241f782349d132844743c7e701e218bc5684ce78472053467384949d0b088462f4e838d3e3a06546825b0e8611bc6934e7f959a264273ece0709d21f9c568862f01e2284408387bf0456180432184c710960f1c2d6882f095622b40b0843700e2068c3358a51062e00dc3b1848d14d6051c3048cef136633dc5438aa704fe38fc17c4e7b82e6020c4e584831cf325444784e778b3607b273ac87b069d39ce1e5897c9ce3145c0a44e4198263902737ce330c1539b66c781e69cd7305c60d8c1d1b4622e4734c7c302be04ca733c29b1ccb24c40fc884b123939867308b171322133c68684e90fce2b4431780f11422041c4984c89979a110a645cd91191632241df8779069629dc44d85f91afe30246068c5e9a27340c6898763150e309c34d4e638b6a2ff41744b6d83322db414c4e6199be25040888d0d09d21f9c568862f01e2284408389309cbf34245434e5d94d6163c2748e5b8fce24c456881070c5e28440784e5997ca14ba72bc60910120b7a72ac2a31ca72b4431780f11422394608389309c9f21a413e866f182636441cf87111c7a079a70fce1f162939366f682f7130a36240b64e3d87a638f40ef4e4b9c6a25f2724ca031019391e5cc8dcd08aa0a62722cdfd137e1a545574d059b66248267bcb2119ee3412677c3a70e46104c3048a6b10121d8c6774e438cde2482720c71103bd38fe5f58bf119e938f650181fe9c77304c65d84cb06ba223a71ccd37170a2d0c5cf8b610c6a01dc08f824710b234ba71bcde902522abc34a826c9c6b0f2c58a4e3390f629b2718c7811c5f0fbc2384e2d94060f6a715c59b0b8d38a6388888e9c4f0d3c712c87b0445388e111887b0b6538863818e1f8796005270ecb151c370f2c5834d1597ea2fc45438b2116aa34142978d1508a633bc4d987631c321c8a68ccb4d169e1a6c54387631a31386653586089c2f04941d38d031012163c3b1860909d21a6c0ec8b5517d22a1c67a8d09954e09fa693c5eb1a4e25540e38d089a4f349c0ec827f1c2b2fa45f78cf499cf25a465f8cc319ce38243fc8bbf178a384a673c76909ee0ab4338832107fe339a709c47d065e3384708c32107fd383e70487f89c1b0ab419083ff092a106c3078a7112d22bdc65f8e0b89ee19c423e4e0995b61d2a670cce10359338e67180be9c0f23ec6844d0381a6340a683c97b1a0d381639f89ce9c0702c45274e018da60c526ffc86709c137f609189529bf7179c10b4df987f600ca6fbcaed0eb537d61d188f69be7162c0e04df193e619fa6f7c2b9100537b624380ce9bd729943784de9866a221a6f3c50d02813796205804a9bc72a8c38f4de186da23026efc54b02f137764d686469bb709e43e24dd9889a022a6ebc10b127537562e582029ba70f9c00d4dd195f61db26e7c3b1120d37364ff868e9b970b2c40d4dc98b2633c26e3c1c919e137164fc8cf09b871a1c6784dc1858a33c26dfc81319e136f639f87bc9b7733c423486a69b7333c405686a698eb31d46784db78bc633c26dac21319e136ce1fb8cf09b6300bc6784daf95d233c26d6c75719e136ae1d08cf09b5323d46784da78b0e33c26d2c1bd19e1368e17e8cf09b4333c44268cf29b3f33c41008cf29b3b33c41f28cf29b3733c400b8cf29b3333c457c8cf29b2f33c43b58cf29b2b33c41d78cf29b2733c44828cf29b2333c43f686a69b1f33c423a86a69b1b1cfc0424d8b945233c26c4c6b119e1361e17d8cf09b0b1cfc4bc4d838e7e181a6c0c73f082135fe39f852307a135f63c88cf29af7105c6794d79809e33ca6bbcaab19e535d63928cf29ae70dd46794d7199e600d41764b9f973e33ca6b7ccf30eba0bb26b6ca6719e535ae3798cf29ad30cdc6794d67911233ca6b2c50f19e5358e0a18cf29ac325d46794d5f8c0a33ca6aec22f19e5356e2068cf29ab333c43b78cf29aaf33c41d98cf29aab24246794d5399e616646784d5199e628046784d4f99e60b346784d4d99e620746784d4b99e2126c6794d4999e603746784d4799e629d46784d4599e60d1c6784d4399e62adc6784d4199e60afc1764d3f99e6202c1764b7f96fe33ca69eccf305b233c269dc4a719e534e60758cf29a6f2a0c6794d358e0e33ca699c35519e534c64518cf29a5f1cfc1054d2d8dda160c2f087e3052e25440b988f1130a120c0414cfd99fa051a695c88305f133966728ce115b600ec2fa8321065e0ab40d6874b19d534561d38bf517e22fac6898809150e18245908d050e4634542974d279a12340c2c788fb14d6034c3048aa719dd34a664989690e0a168c68f860f092a34a46708adb19ca323c15681ad1a361d2c1b58ceb094a0cbc1dd85f509a60b240a68d269a530c841ff8ba9065d349e2ab82269a3f251c6478d1e9a4b0ae44018c7918fa2532691cc911a43251c68fc9bb044d346e6708adb178e2f0c15681ad0e9633a268ecd0316b62d645a98d1d16b22d4c68982df183e308c68d869a9a3b2a1c6108c2705be1a6c3b180d29a37)) (q (ReplayFast.packedGroup 6 0xbe4690813f17862f1c3fe8f8d1f12348a7c6cf8d0ea93ec66228c43042236d42da4e81820e3a027d7ce011aa6352c56a4e8d9bd624a47464fad982632dc639871103be0ddc7d5cea103fd3ea65b082469f4f31fc642888e9f4b2a9c3264fa39232352c0fb8d2f0afa0c227d0ca5d0f722e3a7cfc6330a693e766ec86489f3722845634d1d9a3a24c474481249f331f8c4a84f9796fe0972671cce3065d39e606487e31cf13e06382842d0cc613743aa87fd198a2c9417c813f03b2190c73087bf0c02032447889510fc62b1c540836b1a3a3e044984f959bce31e463d83189f27140c6a586e49ed7375c7b54e29996e38a27c8cb5116ae342c09287e715a218bc0788a11020e24c27c7c04d0a9e05fc67b8413150d392662f888f1c9213e268fc65309a60eec074824f032e0c44016867d12de220c3fe82f90eaa347c7c6c4dd0b46198c382842c9f170444267894113222c5c66f4f8997523e1e7068f0399fe383a690cbf719223c9c17c83bb027e1ff43aa84dd0cc610b438284a50b460dac7628d2099d733ac7814f858f9e10ba7c1c60104e133a65d58dd71a7e2b4c0b18a5d12921dec6978d531231346e27b8ba1174a2f0c5e38d1b19d21b7417580c31aee07ba7c0c84b062e3dfe2d68e939d2619aa778cde3157e2ffc30d4d0b874e29ac40487631a153d2e7a58ef11a3d3df663d8c7719761af44474e119792346c708832e9ef708ac3214f7997d639840ec4d17985e30b46158c25074e33bc68c89b305be33dc4048d17150d3dde03a8d4d11bd33b66628cc119c30ab46708e0919d93a260838e889eeb3a0c4984f738a2e0f8a7b8c2d30fa93dbe6238c4517d2308c60f87d505121d046e585709a27340c2c7812509d233bc0ec89b317d22fbc5f98cf71c2e2d8c6894f6d96761b0446d4f6b918634127b4c4b51b3e285a7b1cddd1ade3d8a7b3c87d0d5a04d27b2cdfd196e0b4c5208aae9ec7250c6b286289ec3374409a4f5f98c23734390853718261b5c6f18f551c42077a764cec904453d764d488449eb70ab436e4f598372239450c4f5789a6339c64682269eab31dc63c82489ea70d2c5858c969ea3068c5284f4f9bba31d41fe85a69d5b0f2c48f4d2b86d63adc1278197062200b433e896f1a561ff46948eac99ff32f4661847d19fe0cba769cb191da53d3621787cf06b139ce739891e9e972ea41974f499bba31d42b6809d05a6169c5578f479ce200327a2c4e91c0e1a6a734ce691b453d0e4c28d89079a1e2400183d3069629dc1678a0301fe088c46c80e51d3602a41248deb03663a327a0c0290d5e2afa784cf09177e3832787c1b91e1d3b1666389690c1e3b1424a4eb989563ae41e04f299bb23ca279fc3ef01953b166628ec5177e2f043fc832f1c123a3e1ff82ad06413b167628e8e9e7b261474f4f3b9af62c4279bc57b1e6d39d673a8a6c9e7313dc23b8f378ce2239c6764f35992625a4647820917520cbc57b822714e23cce3cb82849e631f8c08e4f2f8646002c5e54f2d928e168a795ccad1962195a794c8bf11093c060398f009e133c0c24a841b0c1e29c44b48f09065d3c9e64884d319ce089a792cded16213c8e2cd81f49e4315244224f1f8d9e218c3aa86630ffa10b409f8d2905f13c066308d8f0d2a177c78080509e3b347c2d14eb38ca6134c3ba89150e0a347c75982f89e3737fc3f54f198cc6218c1364ec19d8225a2754c59f18ce3aa278bc931109616b278ac0c308fa338436e4f1387fa01b2754c9670ff63aa402e4f119c5e1bda787c32b00b93c362fd83cb01a93c2e69185a29e132bdc6618f0789ee1fe4782c8e708ed3c0e2bd82ad06420ffc1974eed9c1a194c26983bb0e0a12942d1836b128e3bb43e84ee39bda3b8a741c5c91d053a060f08e8099cb33940114d278546349a75bceb705ad339e67385569e03392c1744ce98af633a2772cee512b93a5e5388af7065d394e1158643098e0f1c41788ad086e15cc7298e97062e1efc304860105f238fc6848d149ddf3bbc55f4eff81ee000c28b87869dfb0be477dc6010f7d3be66dd8cbb1b8e258c72683251def0f2c2fd4ef591b23bce28b80029d471d542908ea297b737dc3ac8bdb04293bc61ff8ec09ddf127c73b8a189ddb3304663847d065e25a4338879709ee2bdc5384eb3885a3aca775ca7704463932774c8f109053b9e2b488629dcb1fe447387ee9dc72ee45dd80049dc3039476fc15f07a53b766c48dc901520d9c5508edb9bd63a32729ce531a4d3b661e587029d8b2f146608cc5198e11f43fc8ec512d133ae2bd84770ce2239c6754ed789ee33a623b867111ce33a276acab1050a089a769cde50f453b461e58a429c1b38341974ecf862e1d8a766c173010615a415a84dd0ea93a3e747832e9d9715a426e4ec990f61eb272ac7551d4539766938e5d1a0e39544164ec7859e29ea762ce090c1e19c424a84f70ed13b0e3cb87d09d8312543074e519ca2284275fcdbb12c539566828e55078134166c78d049d7b0fbc1874ebb862e0584038866a9d73058403889d099e737646794cf195022b1a679c44f0f8e33cc0a98cf09d6f2c0c672c307030a339e6738ce505913ad628a882c9d3f03244788e9f12a13ace331813f09ba3ac63aa87fc9d5f12341d383171d2b3a543354ead8eaa10b4755c66309b93aa60288ea79ce61c0a752cd21122a) (q (ReplayFast.packedGroup 6 0x37340ef4fbf979e2b7a68bcd6f1a2d3ef66408df510093ea65cf8fa89a3737b468d4f979bae3e5a7aacde31ea934166eb8d049d3737b474d4f699c023da26c6cc171b1934be69f8d2e991335c46444f779c023dda7c9cdd11f253eee6f689251aa616e27b5cc6b1ed53bb65d48eec9e6b3cd42184fb39bc611cc0ed8a4897af37b45d08ba5078634ec2dc4fb59bfa0dda691cb7f1ad22b4a7bfc1731396254275dc5170cd9345e6ee806b053e18a2687cd891a1d342e67b860917ee342c18b81d899f737644424efb9bb2142a79bce890f7e24c411586010c863cdc77d8cfb109609fc0a385ad1a2e12ac75d81d89c87363c6eb827d1c85386e70d891e99f724c467d884b1efe21aa793cf2707761c1425285a306d63b146914f8d8796200271bc28d061a3ad2704c54312a21e943f14e598226045c09a4e7f9afe0fbc44d4b1d9bce049a7c5c6bf0602133c7c58b1d163239fa7c5ce591f153d4641788ad086e3d42757c02d062233b60cb8f57849e3ade75b80e907763d5c1908ced09a63abc3294e839d0624c268ac3bb09493a264988e891a213e3e39c8e7d815634ae2f08f758b061bb4684cd09088e3dd268fc1751a1b343468f8f871a553abe7c3836a9a1b3b1468f4d0980921efc2038d089cc339843df860117ea0be27dccfb917ce3432730cfb917ce39827dccbf303b134267bc82f899d71da467584f69df738fc17c4b27964e3bec6844b2797e20be2680cd0117ca34367c584e91a1934266808be51cc134065f781d899bf340466f4f919e963e443044f4b9e9634245938b1919c13d2e5908f35150d33865668cf49e6f2fdc17c4f7997ee3de279acf351e6e03ec4e383d09e6f3cdc49188ed01f53cde00089e707a13cd679a8f37000219e41e84f3792460e7407d4f3581f606541e84d199c020b9a67bce3f04fe2fd45f88723154e26cc67b8a869d6b3ad440a8eb517ee3de43df80490dda160c2f080ab0e72309468c836b06a6283479a84f71e6e1e2c1e78a970f6a324c4b48ce106423d2c2d18a81158e1f8c4a888f1019208ac4d486430906047414b86dd199218e41a582350806307c71f827f17ea2fc44228fb917ee3de411589a9108a190c60f8e3f04fe2fd45f88931109616b4255816103b201c47578e7d0cd6051c34d83171f1e345455385151c12380c71b4e099e6a13dc704867108fa35bc7c68bb71f693e3679a84f71c1219c423e8c7d18ee2edc7c68bd7093205cc7d98e9b018637c42118d670aee22040414fb98ff224c442585ad095605840ec80711d5e39f433581470d360c5c7c78d15154e14547dc8bf71ef226a44228e031c6d3ee67dc8d6514de20b27dcc4e31ade374c3d54cf396fe1c4c0b388fd087213bc6794fb797d63e2c6868bf709d2076271bcdfd1ba629bc249882d0e122e6459e8f6316f2319c4e68cb71c6d3ed66f9810d191235ec0b94eb5986e3ad279bcf3708ed33e61818b9908662df467c4eb59d6a2fdc7bc87bf00921bb42c185e101561ce46128d1906d60d4c649896919c20c847a58915008a168c5408ac70fc6254447880c9045626a43218297141a3cd436e84f7199218e41a584031c7e09fc5fa8bf11f6a2fdc7bc822b1352190c79a84f708ee307c71f827f17ea2fc470488e70ce2098450d847d0dfa176c5708931108a030c4258fb30b5a12ac6e980d70df605840ec80711d5e39f433581470d360c5c7c78d150e122a9c4ea8515105a045c69a821516ee1b927dac7f9177e278c1cc847d1262030c422867110963ecc2bd85ad0a3a286c2558dd301ae1bec0b081d900e23abc3358147062e3e3c68a8709154e275428a8bdb022e20b275acbf71ef21efc02486ed0b0617840558739184a34641b58353192625a467083211e96245402285a315022b1c3f1895111e2032414b8a0d1e6a13dc66486390696100c37b8eb51f6a2fdc11586431e6a13dc60f8e3f17ea2fc45df847d126219c42bd8a1b03b23abc73e81470d363e3c35c8cf90e1230447144fb58ff238247c68671176e11f2714cc7b18ee38a27d9cc7d18ee05cc6c58dc30a7d3e3623b8c7d18ee382447386710f1611f46b88c891ab235ec0b98d8b0a7d33e642b89d500613ad65fb8f790f7e012437685830bc202ac39c8c251a320dac1a98c9312d233841908f4b122a01142d18a81158e1f8c4a888f101920a5c5068f3509ee332431c834b0806307c63e8c7717ea2fc437e88c90a3a11f40b986711d3615ec7048df114361fe449881d91cfa1a6c35c8dd315d5346660f8bf7178611f47bc87bf00921bb42c185e101561ce45e389310ff234647048a0d0ce213dc79a4d19984a308c61088a106a62b1c1b587e316b207644a8869b11e2032473e4d0f9bda31f463b81551b8622e27abc4d31eae343c4b44e178d660f1a7c3cbc9178e2f0c7c34cef9bb226ba703ce030fb9340e68182de9cbb302c60686569f472eac69f8d4d1f45394e5f582f90c021efc6e88be903b2394c72e89b10781344e09283a7091a051c6898e07074e12340a38cef13662fa45f78bf31c2e2fbc5f48cf504fe2fcc5a78a87154e0e9c68c848d0c1a3ad270bccf519ee2a1c16f827f154e1bec75a4e0783b213a42c78e0714d61a6c6838b4d105a1bec16f4d11824a0e9c2468147185e34445f481d9185e30b46158c2509d2385c7038cf89a23345c6884d2197ee) (ReplayFast.packedGroup 6 0x37ae6f58c830b7d46066ee8c750b4d45fe6ed8252a2fb37d46408488a2f7372c6058570a2f3363c6eb89209cdb375c73651779b1e375c50c4e639bae363c73151759bae363c17451739bae363c2da4e4198e637347204de598f637946428822a2e337ac5a58a94a2df01a429789910e4641826c6cd3d0c8236328b6cdd718da3ec26decddf18ee36f2769cba71da5347e49881f91a3e1acc3c14e8192623a040fc4e179262347c70b4e9987823a6421b85729a4f0f0469380f10c5d3b3e0ec8ecf0d353d167a281d89ea33d440ec516b83b20c5c1d3516983b213a42c7516783f224dc48e516585be20b434185149a0f0b7c41688091a0d458e16f8683028d3a3e747832e9d070cbc1d683409cfb0dac2a18e7d1502018a672c36b008a33942524d1586d6134c68a4cf199e20daa7c7cf8f06a60daa773c17304da3d5c7734f7582e609b47ba89cb023934ae695829702e53b2e0b98f571d9533b667686cf04d93cc61368f311ee93abe17c80831d5e27b409f4f8385f221147c18e829d630be4758813ea2c31a6c0928762a2bf00dc34d515d88fa030c33888749dcb3b9423e4f0581861fe478288749eb73d6c0614eb79d6e18842a1515b8f4a150a774c0831dd23422799c9691e66089a761cec312d145664b48053012d455e4dd822699cf339c1135155808a134c3ba4f21808a251c48a4d0d9a1a3c825c7c7cf0c762e3a697c7cf09aa34ba8a9c7cf15e545463e78ac0a29f1f3c4574d558c660fa46aa514d8c660454697514b8c66097a8a4c6330e65451e31980b8a28b18cc15851438c6609aa664c15f116e332264bc15f0b8a325a62fc15f09f2317a8a0c15f162544fe0af8ad6a27b057c394513b8a2e07f464b51398a2e04bc62f4b258a2e28cc5924d7f8a2e207c6bf51378a2e010a89ac51706f544ce28b87aea263145c245512f8a2e1242896c3cb066204ea895c3cb07c2325a894c3cb01c235fa893c3cb107d2d7e07688d516bd3ea6076834d1f51449607683091a5d448e0768a88a24303b4387511f81da06da88ec0ed04a12f2e526892b1795446e52689a3171d3226526854119114466526870aa22f29341ad4da38b8609d46d151158b8621e462f4c318b86168461851138b8607346bf51118b862a12887c5c310e544362e181baa217170c31651098b860aea883c5c313e144162e18ab2a2070fbc31c8cc8a2030fbc283813aa1ff0fbc4138c30a1fb0fbc4298b24a1f70fbc2bc50f987de070a87bc3ef01fd43d61f78a06a1e70fbc29650f187de1202877c3ef159d43b6371829316bd3f5e37183791fad43ae3718877164543a637183a8a1cf1b8c4c550e58dc61ba2871c6e30cd143863718444a1bf1b8c2c250dd8dc620ca86dc6e30db1436631e83d91795435e31e801d1aa9435631e82691911434e31e89891f51434631e89491a5d433e31e883aa19b20b415e833aa19720b42468514a19320b45358d069f4b2a1c384841302fd3e2e54387091f4a3e2a863c87b13423322862c87b0026325a861c87b1456368a860c87b0bf2317a85fc87b05aa30c285ec87b0e0235fa85dc87b097542e643d81d0a16f21ec38c50b591763222859c16f191142c63c58c88a15f04045e550ad8b822f2a855c3611aa942a61338b8ea14f11045c750a58a722e3a7eac99b1fa9428e0ac8fa8a14314947d4509f913a3ea284ec6191f51426e31a8fa8a13327145af509783262d7a84ac56316bd424e21d8fd6a123216c697508f8bae34ba846c0771a5d3efe1078fbea11705ac664508986ca3322843c53d19914216062813aa10724cc64b50818d6e368a83fc44b1b4541f64b08c5ea0f7075461850798d2e30c283bca0b186141d60468b24a0e71a446bf5071920629c2837cab10fa141b61048a0ca0d723c40645069898e0f1a833c9370b59419609283a6a0c712340a34d2795a2349a66fc54f19bd41864d98cdf88a6337a734cded1cd205b2674cfa319d13c066eb8f009a47375c6914f419bc63d02735cded1cd53d9e6e88f669edb37347b64b6d9b9a2db2789cdf71e253cee6f68f3aa0bf37bc27d505d9bda001282dcdf101bd41666fe8aaea0af37f43ca50559bfa1c9a829cdfd08314146701823ea09f37dc036504d9bce0c62825cde709d941266f3886ca08f379c4ab50459ba2298a821cdd30ecd41066f8855ca07f37c4145503d9be2062a81dcdcd11b540e66e98594a06f374c01c50359bb225ca819cdd90c0540c66e8887ca05f38042bb502d9bda14fa815ce01106940a66f688b8a04f37b40b650259bda0d9a811cdd1015140866f7894ca03f37bc08c501d9bc6109a80dcde3157d40666f18248a02f378c02e50159bc6186a592cb250999404e7008ad4a023312406c500f9bb209ea806cdd902f5402e70086a2a013380407b50079ba62bd2802cdd31201400e6e983aaa00337dc5754fff9ba204d27fecdd106513fee6fb82149ff337dc2f24ff79bee0fe27facded03dd3fce700838e9fe338043a24fef9bc602927f6cde308cd3fae6f18a489fd3378c14a4fe79ab223fa7f2cdf70eb13f8e6fb80309fc3373414c4fdf9bc6197a7eecde30fc13f6e5d589189fb337344e64fd7964a232a7eacb6312193f4e6e6856a9fa337343324fcf9b9a06627e6cde70d093f2e6f389f69f93379c1614fc79bce20427e2cde30f413f0e6fe80509f83)))) (q (q (ReplayFast.packedGroup 6 0xc744ac8eb50cb246d462c92ae99a736c480f8d1919a6196475a52bba572323c8ab8f20a5733de47cd8f8f1f32486295bcc7d18ee371c81652b59a664ace2d4908ca56335946ea82ab1cca08642d2900d1a8a3ff2957cda3239b350c8e652ad9286359469a8ffea55741b46478c931e654aa682292a7a28a229a952c2ab22e5407e63e8c79203d4a8e6b491a4a543173446e904ea53f30a461390bca53b47dc5788b5b16b22d4c8ed915f1852309c60f8ce122ca397a94dcd3520614a665d48cff0ca54a5e7c38652a52b0dcc22b904ea527059c37391bd1a9a4692948cacd00d23cd4889528f8dfa176c858528d9b6a45ca945c56d23014a266118c211afd476e86591db1a0d4a1e4ec9172a50b2d4c5ac8ecf1a054a0e6868f169f7330ac8814d019f6e34047dc90bca50340247398fb4a3c3317c0ff527fa0ca49fc8fc8e192196458451b91e0a4ff45a47a290c9183e28dc681527d98ce1a547e1527b8d2a416293cc27d1362432c7c552779dd23e643828cf1085a3cdc93aceab1ca940fe59c8b0116d94176792905d207e12cc1be90dd22e140fe792905d096640fa939cecf1a0539ee2e6899505ee406474d887f1db53b368b48f45183e340a7abcf5703f61df47664d099a1200442d48e7a9a5b34b4684527194c2469a937c38b19f5482e8b5920aa4cb4994682526d9d2e3b0a935cf991e6204dc77452279af6489a934c6b91fed499e6b28ffea4cb43f41e652639ac6462a930d1c901263e8292fcc4517d229a43c4917922e60ce46c1525da2da496e71a907ca0cf38648338e9324b2307c7675259a2d6395a92bcbb71e5d47a68328e1909a211548f4525589a21154929d15f1cad492e8b5924aa4a33184927cdb51cc549367a29169169a340a925cd0724824322924cc651b6a390a923d06315e2457c5a69162a48b2c6c58f9243959a45ba920cb4d1d9d3e3e7cd8f8f1f3248fe8358f36a47b2a5c5db86fd0aa242c46a69190a4771a3464452399ca2349a91bcd7d237948d65a092339a764232793c7051e4e3e1c7855231989231140958efa9e7315ec79c522f9c162f14707522da43648849158f8719e148ae648922999ce4552913d05d1e7612cc8b85225a0ca488e7288e86a3f32fa47a591f916362c7c8b752219e4232448ab521f992a33fc760802519c548768368c91192a3cca90dcbe91f363e3c7cc8d1d243341ac9045217952e15ec8918e0b1eb600946b990b4a42b324464a906d23be3cca909c87f204148467588cf71a4247dc5788b5322ca307c900506fa3be2f245e38bc320de3b0c7418cbf19863b928efd1df17923a5a907d1f715e22d6c5ac8b53241e48348fc520fa2d62d645a9920aa41b432c8b28c1f22bd47b65d08ba31ff61e3c7fc520ba192341c60f8ecea3d72d6c5ac91eb24162d4c60f8d03184e2d6c8b491eb23d9482e8fc8f44a41308ac77e8643240f3a548f2520599ee47e486251fba3f6384a901cb531a0647dc5ad8b5922be395c67b91f91d623b3c3218e94a40347dc5ac915f2192432c7678cf723e73a4c75891f2a3ff2f1c5e191fd9eb63c548fdccbd1c1d47e65f991ec97db343478b8e9316b22d4c70c91eb1d0e39447ae8d2123c7478c7674f8b9f162fb4384872302fd2fb65f38bed19e947de70b886b1ea23a4c8facd2123e7190c78b51f19d2a45aa8f7cb5b16a6348470a86431f4a3c5c8b18e9310d62bc28f6ce5f1c2947ae70c8b5916a641948f4d1e122c1479e6d69178a3cb2d645a98d0aa3c745ac8f0cc1f1cad38165ae8b5b1e6a1ea412a8e04a3bf2f1c5e1857b1dad47768ee8b5b16b22d4c8b58ecf1852309c60f8ce11cae397a8eecb5b16a6386468191db9846308472f8ce09f6321ac5ac915f20c62d6c7c58fa51c3238547674edd9bda374476e4f439bc637b47a14eef9bc6363c7774cdf80d214bc4c88a870e120af4446878d19bd33e66ee8df719f13aa66fe8de31d51381656680691c093d363278dcd17323d8c7a688da9dff38046da8dbf137e31b41088eff1f61393e6e68dd71c9d4186034852f13222a1c2099060a3b301a429789910e12013466f4f499bfa319c7a44f0f8a9a378c7874e479676391a722ccb518ce39127edcd410f9e003c7ed51d797021f3c3508a8ea3ab350c319879b0e553afe5e6815f14be3afa8e9cb8101da078c54751d19a8229341ee8fdaa39f2e045268a13151d40462e189fd202147361f784972021472e6a186e300b21caa8e4cb810dc612b454751c79a8218f43bd8fdaa38b350c31e84210e55470e5e6887b09fa3afa7f3c87b0eca3f9a8e0c87b102e40428dfcd4103ee3f6a8decd4103d23f6a8ddcd4304821caa8dccb8105c62a3a8dbcbcd02623afa8dacbcd064a3afa8d9cbcd01823afa8d8cbcd0dc23afa8d7c68b20213d964588c671ec938f66358dd71b6a304c6c78dcd0e4214dc4a78e3d05d13d666c78dd70a9a3d6277ccbcd0d7a3be28d6cc191b9e0cca8d5cc191b9e04f28d4cc191b9e1baa8d3cdff035146965bf8dd70871468e5bf8dd70f6146865bf8dd715a5467e6fa8c8101a1467659a8dcb0909466e6f08138a3332e846f98596a32f376c05951959b9e2d1c49651939ade37743d551919ade3774035518f9ade3774219518d96fe375c569518b96fe375c31851899ade377412b51879ade377431451859bfe275a8c1cdd50bd9) (q (ReplayFast.packedGroup 6 0x3b0467581671a5210b47558fb718f231f463b906b1caa3e647bf8cf11d3625947638f550a261c8480a8df91a463ae497c92829eab14dc7aa53118456190c7ae8d651ec6345c8c892f90432380c2ed92c124ee319473291fd0a6e32dc6d59310a6433c745d48cf1258249dc74b8f991d3641ac4b2822b1d8e190c7ae8f171aca4c4c98b8df91a46177c75c531fa5764b447608cf119d63e640b3906b0456190c7ae8f17263649dc29b931d01aa3b6498b8df90bbe3ae45ca8d22a63737c463e8c7710ba4b0474d8965225e38a298ccc9318f631dc98c8f1d1d822ea467183f5262e0d3c719853726354c668f28f791f6e31e463e8c7719e24b047cc8e9b20d625941158ec70c863d7478b8b951d7214dc98c531d98f631dc98dccb7111d4c663909018a62f31e463b901d0a26405298acc7918ee1c844a7901ca627059c7cf8ed7114e4642988cdc307ea4a02987ce2720314c3659e8b6ca617324c7608ceb0f6a41ac63c8c7b18ee2e247e98cb71b96142478c8695071a412c788888ea6132d5c59e8b991ade4c245ab8b55167a2e646b78b7916f608b48c7825502ba0d6488c8d3f23922e3c3689304a6133f6439d87a71592447488c80af19f3464467c8d49260f28e4930530594723f8a981cb991d264bfc3da8fe0a6033b848ba52ffa5724aac8ef92f29daf15ec2ed83991dad4bf66498ec119d61ed45cc8fe0a5f7384c67187d71b7e08448e185b320113e2697b8f1d09c62df47f186fd1f114be697b8f1d14362a5c8c784e316fa3f8c37e8f88a5ef3c742ed83991f114bd65fb8af11c2e3d42979cc25192633ac7608f171e3a190c978ccf11cf339e411552efa5724aac67b8b5923ee2fb48ef915f0f6a418c9728b99167a3f82963d2c71cdd4bb6749916a9cdf2fdc60f8cf71c323b3c78b8e92a58f2e6495c92ab1d2e33dc5fb8f171d2645ac8658d65258e1ed43d391191a2e3c1c9748e6f1ec94b1e59e8b6ca5d73094694842d1d56307c6f88cf717ee324c63e8c7717d63b0470b8ceb1ea21ed454b8af119a608ac8358f9925d6334c115906b19263b046758c251a5210b45b08df118fa31dc96f8e9325064b9c42e8f7f1d36259489792e8a5d7432c866916b22be4b94749928317324bac89792e8a5d725943158e9b1efe4bac72a84d70362456c45892e925c60b046ab8d5b1ac639dc8848d1f1d32360c63682ab22f14bae63c8c7717d6265497582c101aa442476c92c6a5d72e646128d29085a31ec63b888f19762cf475a8fd916f214248c78f191c0625dc82752e998f631dc65b88b1111d4b9e6b2906b1f32385c6498ec1184a34a42168eab1be231e463e8c7b18ee39544ca92bd12ca3a7c18588e922b64b8c5ca8e99196e177c4478e7520294b965fa8e3f17d647667d28b1b163e2c848ec52e38c5633ac54b87691a2e4644701904f04623ad47078cbb1eb64b866df91b0a5bf1ed47558bf717ea31f471f8beb22d6342c8318b5516ae3e9459e92db1caa4af44b28e9f25ba41841168fd2a5bb004491a52db967a2d5c5aa87b51fa608b412a917d9a664aca95ec9952591334e7bc92cd8c864b347ae52d59efe176472a52d9984a3de467b8bf719e24b047cc906b0456190c7ae92cd2576045c86592cba2d63c5c74952cd96c233dc5fb8bf5192638fc7608f1719d63a4c3da8a9722d6342c83190cb16aa3e945cc8b3d1ec62de47ec52c3986a30cc61b8c251926205437d80d725863e1c76092cd25964b4496c8f871be231f463b83ed11d24b5296cce7d25b236c46128f87259a4b2c9688c631be231f463b92d31d364b0442e927719a636fc75a86c925164af40064cd3983e2fac96b8eb50cb232ec75f91b5236227ac231875f1d5a4b246698575063a45f48d48d24a5b34b647c38df118fa31dc22e830b25a94b665d48ce2a5ab49dc9608e9b12ca4af60b292c8a597324c7608c251a5237c463e8c77147e2b7404d8ba919c64b2c74d8dc312ca4af48ad8f991dd2059496452cb99263b0404d8ce315ba045c51f8c251a5210b46f88f7f1a563ba48ad92cb18c636c46df8eb50d924a2c96a800ca5974b5c75a8659197646d47688ead25954b5e6318db112b21b2468c8e1b25154b560b292c8a5a7318c6d884ff257a3c8c6df8eb50d924a2a95fd2bf1d354b367c38c2519ee2fdc865916b1d263c5c321822b20d63e6467892d117522fdc67b90cb22d63a4c78b8643045641ac7cc8c931d823094694842d1d5637c463e8c77259a3dfc74d8965259e39541ca86c722b64afc67152d1991e48a2967c16525914b366498ec117ee33dc865916b1d263c5c321822b20d63e646128d29085a3aac6f885d913be252c72a915b19c60594964809f0f0e4b2c6df8eb512b21b241fa8f68a59736c466989591d6a19641fa9008a5933b1c8988c7918ee2fac963cf55258b405419c8d84a5873094694842d1d56307c67b8bf71e3a4aec5d492c325724aac74b8c251a5210b47558c1f1be23de45fb8c7d18ee3a6c9629209240241ac56e809b1f3247fc95f915aa58b37c463b8c7d1d3625946128cf717ee33c47cc906b0456190c78b8e9322d6432c51f8ee9225e31ec63b8cb702ca223a961d2c1022e48048658cf122d63e647bdce9320d63dec78b52c19a5210b47bc8d2b1efe486690c8cf0a57f370c95ec4031d7a04cc8a08ef709fe36e45fa8db119a6) (ReplayFast.packedGroup 6 0x35646b98ce310be36d41089280a683324c7608e8f177e383c5fb8e171ea233ac7628f8719ee176c9a08bf517e246a47498f170c8608ac8358f9919e24b4428c90771ce23d928d4ccf717ee49646988b4321354d068348e931e2e190c115906b1f3233c48f8d2d1267f1a2428c92cea0d333dc5fb916b240e08dc865533da58637c495c92ab19ee2fdc63e8c771e3a2ea43828e97085a3aac99e8f1d0e0a10b475592c320d231fc99f906918fe4b0c7bc8cf717ee30e411b8c3f029647c478e8705085a3aac95c92ab17523a5c6f88f791a4633c43219209242228fc56e809b1caa456c8ff8d2525b2027a8f8cf9920d608ac3218f5d23e241ac7bc920925724aac5d48e971e3a37c46b28a3f15ba026c93b8e7d1a4a027c763934120d608ac32192b925563a5c7db8a9723524d0c39093290bb60e648fe534398f231dc29b9018a68315ec8d48f5aa67f480c9038cf11d263e64835822b0c863c5a99ed2bb078a1a240e585192406481c74993311c2e4a0c7a892cf1e2e3594321822b20d63e646788c811982331479c8a97266a383c705933b2322380c012904f1eb618ac3d68ec71c4a3a6c7bf885d24ee0fd498b533b98fa31dc5c5933301aa38cc77b87ad1d36413c7bf8e032673126499bcd7b21614cd66f88c7d18ee2efc99980d51c663bdc3d68e9b209e3dfc468830b1e294cce609931ca66314649038e930e0a10b4755920318fe33c47cc906b0456190c78b532f9a622d0c84d532d976e42c27c4cd3304a94be654b92f325f2457c72b8f89231e464c5c4932b9a96426a8d4c3f5262d4ca68c88b951e2e3ae296ccec7264b0fd498b50699e3a1c142168eab1be231f463b9069045641ac7cc9325185630e411b8c3f19e2484408b8add25824b648ad5325a0d208ac8358f991e3a1c142168eab25724aac5d48e972586480c6788cc1198a3ce45fb9069045641ac7cc8f1d25861c142168eab240633c470b8f51198a33046408d2325724aac5d48e971be233dc63e8c7717d64c9472b915f26522fdc834822b20d63e6478e92c30e0a10b4755920319e2385c7a88cf7264a395c8af8ba9198a33049038e9325724aac74b8df118fa31dc5df9327058e4a0c97c80fd1efe304c74d8f0d1c514ca67078e0b2652343416392cf022e2b7404d8f7f22b646a47ad5329998a330437e92f8a64f2fdc7cc8f1d0e0a10b4755920319e2385c7a88cc119024ae49558ba91d2e37c467b8c7d18ee2fac967811715ba026c7bf915b1e2a46a674d84ff0806443475e901f1a4a0c748d4532597ee41a4115906b1f323c749618705085a3aac9018cf11c2e3d4469192b925562ea474b8cf72606343416392cf1a624baa981ca97198a33049799302a6474b3474750699e3a4b0c3218d231f3241ac5fb864320d23d4478e92c31be233dc5fa8c7d17e231dc79b932302960b1c967811725823a6c61884fea647190c5fb8f1d19ee4c8c61c8237187e4c848f853239e6e3c747bc92091bee4b0c6f88c7917ea31f45f88c7720ee43fc763821d0806410c74d81452582176493b853720314b369668e12a40f33dc70c8bf71ea9348e6918c2b240e33c2691ccf71c322fdc78b8e931eab3b3c5a69258a5ab3c547ad92cd977e383a967caf122ca432c5a6915ea5d72d0c539909aa6073e248c791931712352c539909a9f134bcc50d8a97168629cc84d8fe31aa6352c5f191911c1e2e2c9478e0a971b036c84d8b8d21614be69798a1b152e3f8c35c8b7d1c1e463c8c98e0b1716353485852f38bb60e64988ce0f1c1547c68f890caa6433de49048f371be231f463b811715ba4b0473e92d99d364c7e69292ef9d7a100a961d2b9255630945b08c1f186e30d496192ef09260cfc98f8e9325064b647498e17184a34a42168c931f0e3b0478b8643045641ac7cc8cf125a22ea49908b951d324c5406a8e28a5b33c745d492bb1d2e4b64694842d1d5637c45fb8c7918fa31dc8358f9919e2480408b8a3f01364b0472a91ff1d3612bc1fa931112c94b6611586431e2d4bbe9618c251a5210b461a8c3716c237c47bc8cf719264bbc53792d917ee385c7a88c1f184a324c8b58e932506457c5ac8f1725e6190c54b8a1b045641ac7cc8cf11e3a4b4476092f725f22e2c5ca8e99196e36cc7c491931a9a359c9478ba925f54b6683192e525b22d8495c92ab17324c0c59e92fca6072ea495d8e97167a4c0c68593091dae1ed47f052d99eba4a0c5f6822b1d2641ac6858f9919e23c747608ceb0f6a4c2c98652efa586307c97792c3186a30dc6128f7917ee4b649758f1d175233c47cc906b0456190c7ae92c725ca4b2c83152d9a5863094694842d186e307c6f88f7918fa31dc802812d0be6389474d92d91e3a4b449678117147e3a7c11592cca59f2fdc6128d29085a3aac6f88cf7219645ac7498f170c8608ac83592cf25a94c467639014a62b41ac7558df118fa31dc76c8ef71d363dfc2ec894b1caa4c546715321984a3e1c78b8643045641ac7cc8cf125a24bdc97f8a9717ee385c7a88c1f19ee46446b290cb25f2457a98fcdf11ef233dc7db8bf7192647948b58d0b21964c7c8f28d29085a3aac6f88f791926045c51f809b26424c6493b8e551e3a08ac7608f5d19d6359497b8a9714363e248c95321a5724aac7bc8fb718fa31dc9908fb71d0e3de46498ec10ed233ac54b93111926))) (q (ReplayFast.packedGroup 6 0x33c42168d0d185631fc6408cc51d8a385c7a88af126c22fdc70b8f5118ea10b483592b925564b0c99e8ba91d2e3a4c9a787b51be233dc63e8c77169a457c83192e526922e445cb8e991b5a407c5fb8e171ea210b48358df119ee323c63e8c7717d64bac69e8d391a623dfc9678e9b12ca13fc099840326963bcc886913f1d7a1d4c8bc91ab1b1e2fd463e8c771b8636d4816917909fe100c15592aea3570aac8c291aaa03f4aec4fd88b11e264b3c3d6932f1c4a206480f53619cae458c8af935125c94d7e2ef9300a6bb063482c52d78c1a4b5c8b28db10136338a9adcfd11b962fdc70b8f511d8a34a4216906b18f22fd45f88c7b20ee457c75d850902ca4d5478c52d797ee385c7a88af11a5210b47cc8df119ee31f463b8c3d187230fc3069165022e2b7404d8f7f22b6338c6928dc30fb61b2c7918e251d364b5c6668c6323014b5e64992d7218d4d6659a8bf517d62d541169060a0f32fdc70b8f5115e234a42168cf717ea2fc451f85d90d8e45947bf8ce30c1a343c77b9078a6af3f446e58bf71c2e3d447628d29085a31e45fa8bf118f6224c83b915f1d76142478c88dd26ab1a54825535397ee4b0c5d48f1d1c2e3d445788ec51a5210b46498ec11f3237c463e8c7720c6458c5a6915f187a30e461f860d11264334968811715ba026c7bf915b19c634946d88dc318c64b5c3ed86cb1e4638948639181199a3a6a9a8cc63190231e463d8c771fa2372c2848f19196e0e348248695034a1fa44e991051c663a847d39059189e20a404c530198f231dc980901c9fa33f445c48fd2a03f3a6c7bf51aba03e46aa9a7d2b92556324c67591df1d823c5c78e8643045647c68358f9919e24c566608cc51e714c8695c92ab25864cf45d48e971be23de467b8bf7192647948b59259240e418c6158c3d187230fc9728b3b26424b0c9038c2b1a5210b499e8bf722d6418c9728c3f187233dc92c91e5175237c47bc8fb7192631f463b87b526922e2c5cb934d25d629cc6a98d3d1a7234c4865860d250634347ae8eb9045641ac7cc8f7f1a463c74760934b1a1e3a6c67186bd119e42c470953218af633ac7608f1d19e23e64835822b1eba183444990cb257634c456e809b264239f47ad8df31a4a36c486987db15923c8c9a48b9106fe46029a5d06b1f3236cc2168eab1be213fc2018e9d1d7a408c6928aa526954d366158d29085a3de467b8c9318fa31dc9a68f1d25a23b04449897f196e3d74865822b265e4d148358df31032384c7bf8dc7137e4c529a6cc2b1ef233dc6498c7d18ee33c47cc906b04563d74306889321964aec99793451d8237cc40c8e13196e4b046e3818d262b3a6c77b91b4a6932cec7f0533d97522fdc99e8c931d82385c7a88ec51a5210b47c392c319ee3a3c9a48cff1c26383c98a8e931e2e190c115906b1f3233c49a6933d1f0e3b146498ec125864d247478cff1c1e4c547498f170c8608ac8358f9919e22fdc70b8f5119ee2e348f8933d1f0e3b146498ec125864d247098e8f19fe383c98a8e931e2e190c115906b1f3233c497b8d29085a3aac6758a1b152e37c465d8f7d1efe176407e894b1caa3f8c671853717c636fc8c7919307ea355c5c887d725014d36941814b058e072c96792d1022e3dfc7becc1320d63e64694842d1d5637c45fa8c7d17e231dc35e8e9b12ca13fc201912f18623af47be8c39187e14dc692934b9caa0e548ad4b8d9f0e3b146498ec11c263a3c67f8e0f262a3a4c78b8643045641ac7cc8cf11c2e33ac54b8d29085a37c46b28d17172a3a6465d8e3b25a2045c04d8f7f19c61af46da92fa9c772fd45f88c7b18ee146471d912f20ed4c566498ec119d62a5c7628df119ee2fdc63e8c7724b2481c8348d310a32052c98a8d651a2e2e2484d8df31032304c5398711263a4b4406a92c11dee3a6a98acd311ef234347ae822b20d63e6469192eb25a14d26649933d1d823b147c392c3268e33ac67b8bf7264a3a4c92c934520d14d06692915aa64b2fdc70b8f511a5210b47558df119ee2fd45f88f172506190c0a582c7039608ac83b92cf20d63b1c7cc8cf125a228fc04d8e55264a338a9a3cc931d823a3c5df8e0f1c2e33ac7628f871be233dc5fb934717162e445ca8711196e4d049a292591d324d0c8d4928ea6832fdc70b8f5119d633dc8348e931d323c5c321822b20d63e6467891a9251e47c29a3cc931d8233ac54b93471be64d048c88d4d176e42c29a3cc931d8233ac54b8ec51f0e33dc5fb9347078a4d245fb8e171ea22bc46758a971a5210b467b8bf517e241ac7cc8cf125a2176c8c88d4d1a96358c6b290691d324c5483c8237171a45929a4c22b0c863c5c749925920d234c46b2919117aa2d0c84d534799263b047478bbf1c1e2fdc70b8f5119d62a5c7628d29085a37c467b8bf518fa2fc463b934726922fdc70b8f5115e234a42168ceb152e33dc5fa8bf10bb646446a58d631aca41a47498e991e2e190c115931520f208dc9759164a6934b443448519240e43fc9678e93080610d46b28f171d3646443218e030456413c83582311f323dfc474915aa68f324c7608ceb152e3b147c38cf717ee33c47cc906b0456190c78b8e9322d64964903823721963594698919117aa2d0c84d53458d1a4cba9a1cbf517e23a4c78b8643045641ac7cc8cf125a214647b28ea120f546a67478bbf1c1e) (q (ReplayFast.packedGroup 6 0xaa472a5363a6c62ea461b8c251ef233dc5fb92e719263b047c38c2520d63e64678906b1f323094694842d1d5630dc6f48df119ee2fdc63e8c77055227540948e5525a23c64537881525924a0c4b2862b1d263a6c8b58f7f21960c2c4748ce31c6e456a973c22b0c863d7478b88150df63a4c8b592e321954d8e7bc93631e3a309467b906b1f3233c45f6881513aa4aea9b1c22b1eba20544ea92ba97373b6480a52bf984a34a42168c7d18ee3e647bf92bf22b54b8e6498ec11f0e37a46f88c7918fa31dc15489d525a24b5c93b92c912ca1e1c74d8d2b061623a46718e7d1b620dfc1fa90151ed240241a789591b7e431a89fcba920f22bc489f9163184a41e48318c1f22be2d645fb916b1d263c5c321822b20d63e646788f1d1a5210b47558e17186a30dc5788ddd258637a49718b9b172a3a6465b931d0582443c9b1906b184a34a42168c371be231dc63e8c35258637a498e80d51dee3a6c7bf8bf720c645ac53790cd10ba4b9a9b1d2d1200a27242f78db31caa461478c52e39926309483c9063183e457c5ac8bf722d63a4c78b8643045641ac7cc8cf11e3a3b0474792ff152e4b0c97192d1037e03348c791910baa138c6a690b11e0544fe67b8bf7227e49649b192b925563a5c67b8bf7227e4964749934f1cae4b949b292af1be24b0c8d592e4a6cb41e498f915ea6c708ac3218f171d2546165528f00a5c7324c612907920c6307c8af8b5917ee45ac7498f170c8608ac8358f9919e23c747608d29186a30dc57892c31bd237c453790cd1aca4b9c1f6845d22b64c7489792e2a35730ec61f906b1e3a1c142168eab1bd231e463d8c7717d60aa44ea81291caa46ac95d52afa5724aac74b8cf717ee44fc92c8e93269e395c97292111d8a3e1c67b8bf724b23a4c78b8643045641ac7cc8cf11a5210b49618df126c330ec61f906b1d5637a463c8c7b18ee2fac15489d50252395496891ab9e324b164bf9049034a0a948848ed9258a4062908d2e520f24c7c8af513fa5ca4ae49558e971ef244fc8358f99184a34a42168eab186e4b945cc92b925564b0c6f48df118fa31dc90892e525863c748d58c931d8233ac8358c251a5210b47558c35186e307c9728b9920f24b0c6f48df119ee31f463b8a6f267a4d8415492e6a6c3432c8af82a91caa4b244b28e9b26c23dfa8d5c9d525a1484696b8cf123ca477c7498a971e2e190c908906b1f324b5c9618a6f13aa4aea908d2111aca464470181bf25760aa472a92c912ca18ac74d904f258223a48ad840f02523c6289fc22b2412190c89f92c319263c747608f1719d63a4c99e8a6f13aa4b4289fd13f19263b0478b8ceb1d264c7c685513f9e2e3a4c5fb916b1a1630946788c3725ca4b0c6f48df119ee31f463b82a913aa04a498f927725763cc42bd8a6f21964b244b2862b1d3634ac18588e91eb638dc73e534b9d724af66b1918c9c6f38dc207904ea63f2a5c3da8b99167a40ec5bc9359230e40fc9a0cd4b21194d6e63c8c7b25ae4b4434a8e45209a25dc75a53618f6a2cf481d9359207e48d299eca970f6a2e6467b8bf722d6342c8658f6316f22cf481d52c3a5864cf49b0935b191e385c9ad8b4d20f22fdc831916b22be3a4c6158f171a52190c216822b1d5641ac7cc934119262ea483c935b169a418c8af8c2b16a641ac7cc8cf11e3a3b04694842d187e30e45788df1263e41ac7cc8ba920f24d6c5a6906322be30ac694842d25724aac74b8bf722d63a4c9a78c3f18722bc46f88c7d18ee25fc866885d07da3dfc8ad8d250d96389480f531fa5a228fc2ec83950d8e43347bf915b19c64c7c68753419caa4d0499e8ba920f24d6c5a6906322be30ac95c92ab1d2e2fdc8b58e93269e09846948c3f18722bc49b08df112fe43346988d65208a28948ad8d25257a027a9a0d2c3267a2ea483c935b169a418c8af8c2b16a633c478e8d29187e30e45fb916b15e24d846ee8df125a24bdc9809039219a256c56e8ed12681323e95c92ab17523a5c67b8bf719264b945cc8b3b26921ed43d38ac919d64d3c88c8ec11d2645ac903935f219625fc95d8ed72322352c53990d2a6bf44645a98d311aca434c8c88d1717aa2f2a980cc931d824ae49558e971d264d3c54b930123222e445ca8e991b662a949af53019aae359c6b18ce31d32253c6308aa52601407e74d8df3265d4d6e9619361267a2ea483c92b925563a5c67b8bf724b23a4c9a787b515e2458c9ae92e4a5af3e1c7628cf0a6bb2e6459e8fe0a0f32fdc70b8f50a64341ac6788f98a6c34d8499093531d2544f689e89d2a6a708ac3218f16a6c34ae495592c317523a5c9908e93269e286c6f88cf720d63e649b093211d264a0c99e92b925562ea474b8e93269e41ac9a992e51e3a3b14694842d1c2e1ed463c8bf5192631ec5f58fd11b962cd483c8b4f26922e445cb8e991b5a32dc71c906112e23c641c686951e92412c3f489d3218e3a849ae5079a67a4ae495592c317523a5c749934f20d64d4c9728bf71e3a385c7a88af11d8a34a42168eab19263b043da8cf71cae4d5c96890791caa4b5c9ad53618e0a348c9b0842d1a1a2e8c5a98ba11f0e47dc7558af1240630f461c8c3f0c1a224c8b292bb15ba026c7f1915b23fe380c6928db10fb63c8c6319180a6c341ac7cc92b925564b0c99e8ba91d2e4c84749934f0f6a33dc5fb87051a46) (ReplayFast.packedGroup 6 0x31dc71f8f5f26324d8c1158f370c8633c49768fa5203e49dc99d92d916a63d7c98c92c326c63cdc6788b610456190c976901f24ee2d3c71f8bf51f4a37a46f881291e624b149038f171d254cee95d81bf019a29549958f310af64d3c7498695240e30e461f904d054a3b6476890151a4a0fd473e874d1eb54b1663c8c7b18ee2fac61f8c3b2589407e96c8b4f25862fd471f82a91f494bb65fb90631e2e4bb295ecea120b14d8e382842d25724aac74b8b4d169e2d4c6f8907917ea38fc8358f9919e230ac63f8c81198233148af8f3920c63e941548ec9257606fc066932a9d932cec6f48c7d040e4cac84d8e031a72413c7648e9ea6333d7c96c8b61169e2d4c9618de91be22fdc63c8bf5192631ec71f8ec125ae33ac7cc87b502ce41ac11586431e2e3a4c8b5920720c64bd461f8c3b1f4a2e6459d82a924ee4d2c44f8e2f20923cc44f7903aa6973edc63c8c77203240545528df926953d7e96c92c317ee324c78e8ec51d8234a4675842d1d563d7c96889c9037e033499592e520c645ac7498f170c864c645fb92d919263c747608ceb25863d7c96881bf019a4cac972906322d6385c6ee8b611bd237c49809039259204b298cce5504554cae54b8b9916764cac8c84f5f9e3a4b645b08bf71ebe3c747628d29085a3aac6498ec119d64b645a692c31bd237c483c8af118fa31dc8358f99263241ac7628d29085a3aac6498ec119d6059c70b92d916c22d345a792c31bd237c483c8c7917ea2fc463b8e3f12fe481c8af907720c63b1c75d8fa517322cec9b18e55203240545528df925794c6697a915f187230fc98c8c3b187e30e48358f991e3a3b14694842d258637a46f8907915e231e463d901f1e3a3b14694842d258637c49b0501fa5ca43341f6915b1a4a027c75d904904363c6298cce552592259404f8d2522b64c6497290cd11d2407c7bf4f5f8456190c78b8e9322d6481c4bf92f4a6333c747628d29085a4b0c6f89360a5eb324c7608ceb152e3a3c5a78cf717ea38fc83190cb1f4a34c46b28b991676426c8c88d1717aa3c0a95ed2bd1d314d8e6498ec119d61ed47628d29085a37a463c8c7b063640ec78c8dcb26a94b6683c8af119ee4b648b1936317524bd498c8f1d0e0a10b47558f5f227e2fb27afd2c325b241e4578916326c633dc5fb92591d262ea497a93191ebe4b6483c8af122c64d8c5d492f50396343499d4f5fa5763d7c4e493191e3a49dc382842d25724aac67b8ba91d2e37c483c8af118fa31dc6918cf11a1a30ac63f8cc51e6e0b1c8359165264e045c04d8bbf1efe383c74d8f5b026636c41bf8dc322820fd48044f5f9f3241ac11586431e2d44fe0a59202a63333dc5fb92591d262ea46498f871d8a4c9476052f5a0f22bc496c916326c633dc5fb92591d264b0c95c92ab1ef23a5c9a78a9725ea3c74382842d1d564c6489f9209240608dc28c8e1722ca4aec6b28117013627240df9191258247fc72a8b951d3218547af513fa6324bd478e8cf717ee4b6492c8e9319e23e64835822b0c863c5a99dd2d919ee2fdc92c8f171d254c6697a8f1d0e0a10b496c907915e2458c9b192c31bd231e463d8c7f19023cdc83593191e6e41ac83c8cf725b233146608c8118fe4bd478e8705085a2fdc92c8e9325724aac74b934f152e2bc48b19363258637a46f8868922ca359499a8e0f1826382c99d91911c0644fc7145319a576304c2f78f191c5202dc37b8e2f209144fe8278e330f594bd683c8af125b2458c9b18cf717ee496474992c31bd237c463c8bf517e231dc7c38ec51e2e4d1c6948643171a10b411591651d5641ac3448145046e3e6483b8cf11d8e4b4480c89c91ca94b665d48c251ef233dc96c8f1d25ea4b6478e92b925563a5c61a8c37183e30949618de9227e124c19f92bb13924c64694842d1d5637c45fb8c7d18ee480408b933325814c6667892771f3241ac115864326323c5c74952f5a5ea4d8c06b8f5d17da4bc298cc1bf1be233dc5fb8c7d18ee45ac98c90cb152e045c04d857b25823d6c74d89651d8e0fd498b5333a6664abe7868e9aa5b33094694842d1d5630dc9618df11ef233dc5fb8c9318fa31dc7c38ec125b2324c7608f87186a30dc61292c31bd237c467b8bf718fa31dc89f8493067e4abc11586431e2e3a4c8b590cb18ca4c6c10385d51aca324c7608ceb152e37a46f88fb7037e026c9948ce31b6a32dc97d91a921614c6e96892d7263649dc98e80d51db23bdc98b8e9b07ea4d9c69552d9a5ea4d8c249833f01ae3d74941822b1d2641ac8b58f99219633c496889c9022e026c72a8f7f19c63a6c96c8964a6cf0c2c67152af9f0e34a4216906b1f3233c49688de918f231ec2f78f191c6f4c7434a80b726a71bdc717904aa63337746f88cf717ee45ac8658d65022e026c98c9190a5eb2fdc831916b1d2637c46498c25183e30dc61992f51c2e4a0c7a888150df6457c8668b591e2e190c115906b1f3233c478e8ba925a23b0408b8add01364afc671536399ee2fdc961913f25ca4d8c92c8e9326a638dc78e93631be241ac7cc8d231a1a4d944ea92baa6cb41ac7cc8705085a3aac6f4889313f60ff49018cf118fe3204827862b25920aa493b4e3799ee2fdc9b192591d263e1c7628f172506190c115906b1f3233c497389d525a14b9e694842d1d5637a46f88bf517e2224c4fd90772592))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0c7494f7d884615842908f7f22b6338c69a89171ada3ff2908cf1d1d8a34a42168c931d8233ac50d92d917ee31e463d8ddd2422307c61f8c3b1efa4b4497b935d14e63f947fb932b1bd21644972906325da45ac321822b20d63c6482481a5221e4c0481c535d9efa4b449088c1f20f22bc48b192e513aa3c746498ec119d61ed49ae5301a0d64bdc78e8ec51a5210b47558ba91c2e324c7608ceb25d611cc69c8e551efe26149804f7da422307c78e8c931d8233ac54b8ba91d1e4b6483c8af117ee25fc7be92f522d63a4c78b864304564cc48668c8f25ca2e649998ce31e3a3b14694842d1d563a8a7bed211183e3c747628d29085a3aac6498ec119d62a5c3da8ba91d1e41e45788cf717ee49648b18e9325ca3c5c5cc8643266608ac6718ea326b94cc678e8c931d8233ac1308d3124cd3a8e9b082a91d45484678e8ec51a5210b46498ec119d62a5c5d48e8f20f233dc70c8bf717ea2fc49088b4d16c2457c76790ff20c64bd4749840325ca3c5c5cc8b3b0c864ccc1158ce320d6343c7bf8d391032426a908cddd1e3a3b145fa8bf124224cc490892d125ee324c78e8ec119d6286c7628d29085a2ea474792d920f22fdc61b8c351efa37a44ea92e520c645ac8af8e931e2e190c2f788c9045649a47fb906b263a383c6fa8f190dee0b4c7ca5331a1fe087480152afa0aa392c9524f7da5a24bdc6498f1d1d8233ac50d8ba91d1e41e47f290011efa4b94831915f0d724ba670786fd19fd3df697b8c931e3a3b046758a9717523a3c5cc918f17c6383c91e8cfea4233c746498ec119d641e45788cf724223c747628d29085a3aac6498ec119d64b6483c8af1186e30d45378f7d1d263c5c321822b20d64ba46f492af1e3a324c7608ceb152e2ea47478b9926664d6c67152afa5ca418c866915f255e13949988e5504363c6498e86951f2a1bda957d06b1e3a37a46498ec119d609847628d29085a31f463b92ad1efe4abc98e52e99e3a3a4c78b8643045641ac9748f9919263b0467582610f6a3b14694842d20f22bc499e9063219a457c9568f7f051e456c48b8f92a5d33a4c78b8643045641ac6498f1d1d8233ac13087b51d8a34a4216907915e231f463b933d20c643348af92ad1efe3a6c4b2912f25d1484672b916324213e567178f94a6b737a48358f991bee3b14694842d1d5631e463b82a90252395478c83f50a424054072889f1d4238bc9ad53319f32324c78e8ec119d62a5c1308ec51a5210b45d48e8f20f22bc429085610846338c8ad8f7f1ace4ccc5cc92e520c643348af89171a6a3ff2999cd671a2e4644707802519fd4cf69728b99167a3f827becbf722d64cf47be52d99ef24b645a9933326624b0c73c8ba9264a4cc499992d916c24b9a992d2b925563a5c96c8b61240e3a4c9a7932525864cc499992d916c22d4c83c8cf720d63e646918cf125ae343463f92bb058e4c9c9a292cea64b08ac3218f169cf330ac0a58e78a5874cc499992d916c22d4c6498f1d17523b1476092c3264a3a4a961d2c325b22d8499993311e3a4b9c96880cd19263b04675932f20d14b9e0e5851925063a4c903533197524b645a992c326624b9c9718e93171a3a4c5a68b4f20f22fd471f915f20c63e947af822b0c863c5a971d2e726624ccc96c8b6116a64b0c6f48df11ef233dc5fb916b240e418c6158c39187e33c47cc906b04563d7430690cb25c64aec4e48add24ee39f4964809f1a492e36615936599e23c5c9a3cf99268e190a7afd06b1f324b5c4ea92baa5c734c45a78e3f17ea3e9459d8c931d8233ac84d8df325c54b9e99892b925563a5c99992d916c22d345a78b53258637a46f890791ef233dc5fa8c7d18ee38fc973920722be3a4c831934f1f4a2cec7af906b26ca3e646868d229ebf08ac79b8f5d19e227ec9678d31213637cc15492772592259474d88191a554b9e61588931cf333c473c8f5ca68f41ac1155331a6664b645a68b4f258637a46f8907915e22fd46498c7d18ee38fc78e8ec51d8234a4675842d1d564cc478e8ec526664b645b08b4d258641e49a38e931e2e4a0c32188930456457c9738f7ca68f3c747628d29085a4ccc96c8b61169e4b0c6f88f7917ee2fd471f916b240e418c4498fa51eba4d841155331a5a2272406693311d263c5c9418643045641ac72a8f99268e30e461f860d2592259404f8d2522b61d344ef8add19c63dfc8668dc31f4a40a459d8d3d21354d1e83c8bf51c7e457c83189d51f494cc696192d9169e2fdc5fa8e3f22d6418c4ea8fa49efb418c972533397524ccc115864325b22d4c7be8f3719e24b0c998934725763d7c5b08de90bde3cc45c68f171d252e366f88c7918f6481c8348c39187e30ec56e90491cfa0a947688d24a6674b645a98f7d25864cc49a392bb0e0a10b47af92b925563a5c6f48df120d63e646788c7f1982331479c92eb18fa31dc69c93331efd4d1e7be8f5f25b22d849a392d7171a3e647bd9068a6633df4382842d1ebe4ae49558e9725b22d845a992c31bd21464998933f240e3a4c9a78f170c8608ac8358f9919e232046608cc5266a383c9a28e0a9efb3d7c96c8b6119263c747628ec1268e33ac5c68e1320d23a4c78b864304564cfc96892eb20d634a42168b611a723df47bf533fa0f24cfc67b4f5fa5724aac74b92d916c22d3c5a992c31bd237c463c8bf518f6) (q (ReplayFast.packedGroup 6 0x4d64749934f0f6a3f82963d2bf25be4b9459e92bf25be4b945cc92b925564b1c7498ba91d2e4d3c3da8fe0a58f4afc96f92e519ee2fdc8f29259184a30dc61a8cf11f3241ac1158643258e4bf497252c797524aec53792c6a6b34ae49558e971a164d6476b9308a6b32d5c5cc8d6f167a1ed450d8fd916f64d649848ffb1a7e0e642ed8a391c8b42bc8e990a4a6c333dc5fb91e524b230946784d239ef233dc6868f5d17da08ac8358f9919e230946915347a5ae4d1c78b52dfa0f22bc45fb906322c645ac6128c1f1d26457c9b2cb5926c9484678c84f11ca94cc66b48ffea57f4afc6f4933116c2484478e8ec51a5210b46498ec119d62ea483c8cf717ea2fc496f92e513aa04a49689361112627ec1fe907720f64b3c738932f268a37cc40c8e131c8a32d475f8dc71ee94d8695f921126624b7c97289d525a20aa45b08f1d1d8a34a42168eab19263b046758f7919ee2fdc7ae928304563a4c8358e5522d6481c9b0897f0846432c7bf8819265d4b7e5a68c931e3a3b04675907915e2418c976915f1a1a224c30692d1219a38b669892eaa57f4cc490892bf19263c747608ceb14361ed47628d29085a2ea470b8e8f25b233dc5fb8e2d187a4b7c9758a731a7234c47f28bdb1c06383c67f8ae119c64d343068c711b62432c8c0934922d600345cb8e711d32084465b8beaa69b3de467b8fb717ee3d74941822b1d264d24835916b17222e5c7bf90cb1d72343c1088cb705a625947389052a5bf38b478e8ec51a5210b47558c931d8233ac5d48f8725b23de467b8bf725a2224c4bf8d0d1eba4a0c976822b1d2641ac8b590cb25be4cbc9a68e551032337a95fd331169a484478e8c931d8233ac83c8af125ca418c976915f1a1a224c30692d1219a34c49754beb85a6414a66fc4231efd38b65b08b4d1e3a3b14694842d1d56324c7608ceb14361ed45d48e171d1e4b6483c8cf71c322fdc5fa8bf122be3b3c83b907b20c63a4c7388e2d26923c5c9418b91172e190c74c822b1b5a337c65b92d920f233dc4fd83fd11624b3c7da92df17d5337e9688a731fca2f6c701928b1c1d2fae2ef8e54a61746cc7919180a5c7318c1bf8211264f460470e92a4a663484496c907915e233dc5fb933125a24c9c60f925922c63a4c97292830c1a45944ea92e2a64f4cc4968907915e233dc993933125a24c2c4ea8c33186e484496c907915e22fdc972906322d6457c74992830df6433478e8bf725ca418c8b58e931e2e190c1158ec51a5210b475584731caa3c745d48bf725ca418c8b58e931e2e190c115906b1f322d5c5aa8c931d8233ac1308ec51a5241e45788bf517d63e4c0eb891719be456c6998b411ffe42346b6801119c61cb495f530b986a30cc61b933125a2484478e92d920f22bc45fb930b20c645ac8af8e931e2e4a0c32186fb0456433483593571e3a3a4c78b8643045641ac7628d29085a3aac6498ec119d64cf472a92db16ae2d546498f1d1d8233ac50d8261175241e45788bf517d63e4c5bb81d7122e3fec66f851d1a664afc7be530ba5ca30d461b92111e3a3b14694842d1d56324c7608ceb0f6a385c96c907919ee2cf49858e931e2e4a0c32186fb04564c7478e8e931e2e190c115906b26ae4b9298ed15f21964b7c72a8fe117222e5c74c8dad196e177c0b2931d1e92203475a8ea118f94c2e6498ec119d609843da92d919ee2fdc8b58d0b19a630d461b8f790df63d741158c931d8233ac3da8ec51a5210b4985930ca64f395c8b192e513aa41e48af92071e3a3a4c78b8643045641ac7628bf117ea41dc75d9326a5c73c747628d29085a3aac5d48e931e2e190c1158c931d8233ac96f8e55167a286c13087b51c2e3a3c7e88fe11f262cd45cb8b4716523a6412a8dad02ca32dc6998f49211a383c42c8bdaa64f324c7608ceb0f6a3b14694842d18f231ec7e88dcb0a123c6434a838d20954c967708fc4a587354c7fe4f7d9efa3ffa96dcf9919263c747608ceb14362ea47478ec51a524b6a99ecb5716aa098483c8af117ea2fac9998cdf1f2b34cc751cb4125654cce0eb8f929efb35b467152df967a09843da8bf517d63f447c98b35168e2ca48be9060a5b74b6c35c84c91c1e456c67f872d0dfa338c5708fe4a5b7324c78e8ec119d6286c7628d29085a2ea47478ffb20021bf428e8cff1efe383c30a89e319c5334e86592c99fa22dcc7c9535b8a4e0dfc7da4c7d831a3ed29abcc931d8233ac3da8ec51a5210b463c8c7b1fa2372c2848f1926a70e3434a935326394cc69088c931e3a3b0467582610f6a2ea470b8ec525b241e45788cf717ea2fc45f5935d266248449ae935725b23de467b8bf7186e29bc40a8f5d250608ac749916b20c6432c972906b1bd23c747628d29085a3aac6498ec119d62ea463e8c7705524d6c72a8ce31ada4c047bf84231d364b244b25357a6ae484478e8ec51a5210b47558c931d8233ac1308ba925b233dc5fb8c3714de2054669928304563a4c835916b1a163e6483190cb25ca4b6c96f8f7d1ca94d5e9088c931e3a3b0467587b520f22bc467b92071cae458c74992e51e2e4a0c321822b26ae41aa998d20720ee395c8b18e931de6457c972928316aa2d5c4fd92cf1f262dcc0eb85a520c2347c6998b391b4a3ffc81d8d691ada2e4474c8ce325eb0844952530184c234d47b0535d99ee2fdc60f889324b2) (ReplayFast.packedGroup 6 0x1bf45f18f02a6634d246498f1d1d8233ac50d826117523a3c76292bf25b241e45788cf717ee2fd45f8933101ae072c92c8e5722ca41ec9688e9322be4ba478b8643045641ac5bb8e031752324c78e8ec11be61bf495b8e131b4232d475f4b779ff62ddc7c95331a692324c78e8ec51f0e4afc67b8bf717ea2fc49988c931e3a3b046758a1b1d8a34a42168ba9257e4b6461b8c33186a124c96892e31e2e4a0c32192f704563f9483586fd0a3a38a47098f7f26120352971d2bf09264b446198c372692324c78e8ec119d6286c1308ba91d1e4b647bc8cf717ee3a4c8b58d0b21964ba497b8f5d045641ac95b8ffb16ee3e4a998d25920f643fc10e90431bee38ec9a18cc8a56f380c78e8ec51a5210b45d48c931d821bf428e8e131efe371c95b8133196a3afa9a4cc931e3a3b046758a1b1d8a34a42168ba91d1e4afc96c907919ee2fd45f88dd10d120cfc1638145046e41a49688e5720ee3a4c8af8f731e2e4a0c32192f7045641ac6098c6525d237a42f78fc1016e3c62974d0011fca1ae49744c8f831a431a972cf4f200d4bb669b909aa57b4af44e9535d851e456a96fccb724f54afe95f92d91f6e3a1c67b8bf718f2324c63d92df16a64d746158c3f187633c47cc906b0456190c9768f1725ca3a4c8b58c8f112618348658d31269237a44ea812905524aec79892771d8241246388ceb034a098473b93311ffe3ae46ab8d5f0bbe4a947325349a5be2d4c95f935d185633c47cc906b0456190c97692e519ee2fdc78b8e9322d6323c30690cb1a62224c61e8b4325b24ae49558fb71d0e324c5d48e97269215ec6758ec1257629cc851914526623ffc75c8d571ada357c7ad92e31cc94d265a88b4f0f6a09849a48fd11f2638e49a84c8f97ee4d7496f8b53257e30ac6788f9920d608ac3218f171d2645ac5b092ed25ca30ec61f8b4325b233dc63c8c7b1a46323c5cc8de913aa04a41548f3124ee41240d282a5221e3b649628f9920d608ac3218f171686324c4bf92bb1d8233ac0b3934b1a1e34b2962d03921964b146988d6508463ffc69587f51032434a687cd391032426a9aed2df16c22d3495f907925724aac67b8e1917ee457c76790631d264b945d48e97268e4d3c9ae92df169a2fdc67b8e191d9e3a4c95c92ab17523a5c9a7826120f2457c83192e516c24afc96c8c8f1a1e0aa47498ba9268e275495d92b925563a5c9a786611d9208ac3218f169a1f4b3c6989266a6bb348c9ae89d5257627ec9678207265d4d765a68bf719ee38647678e9325724aac5d48e97269e09843da907916862d845a88b4f25b24d245cb935d1d264ae49558ba91d2e4d3c50d934716a64b644fd8daf25764bac5398d391fca2f6c687906b0456190c78b535da59e34c499788591f263f44846935196520952687ce0325724aac5d48e970e0a10b47cc8f7f19e233046628e0f1c2e382c74c8ae11eb6084468781551b8604cc8a090089d932d4c382842d20d63e646788c7f19023b2296fd2bf25b24ae49558cf717ee4b7c97293511856307c92c8e9317523a5c9a3934f14364d7467b8bf726a2307c92c8e9325724aac5d48e97269e4afc9a392df25ca1c142168eab25b241e457892c713aa0aa495d897f22ca359478b8643045641ac72a91ab08464c047bf52c7973233dc5fb8c1f24b23a4c95c92ab17523a5c9a787b5167a3f829aed35d257627549648cf11f3241ac11586431e2d334e28e8f24a6a34afc96f92e5167a4b6483c92b9255633dc5fb935113aa334c95f92df25ca4d444ea8b3d20f24ae49558cf7258e2ea474b9347269e4aec98f92b925562ea474b934f04c21ed45cc92d920f233dc6128a6f26ca457c73790cb0c8608ac8358f9919e22d6c5ae903b24ce3e4c5948f88a63f395c98f915ea58f2e6459e92df25b233dc5fb8c931d2645ac92c8d0b258e3a4c98f8d0aa58f33ac76092bb14de432c9638d6516f22dcc8c392a71f254b1e81d8f4d00ca2dd48a28f9299a7348c66989d5167a4b6467b8bf71926205437d92bb1d824b5c6758f9904c241ac11586431e2e3a4c8b58d0b21962d545ab92c699a7496472b8e9322be2ea45aa8b571d2e4d1c9a792bb04c227ec96792c79f26075c12a8d33160242329b2cc2526c94d469a8906b0456190c78b92b925564afc96f92e5258e4d448358ba91d2e3cdc7bc920919e2334c59e92d919ee2fdc749916b24b2342c61b8c33186a1bec5aa8b5721964d642bd93530e762b24032911d228a02bc7c98b7703ae245c7fd900104aa39f437e851d1a6643447058f2f258216a44f192b724ee3d6c32e92d2a6a731e463d8fd11b9614249a98f30a6133bdc95b5351a57e4b7c97292c719a61c1421692d920f24ae49558cf71f324d845d48e931d2e4d3c3da8a1b259233c46128e5726a2457a964cba317423fea669d2d920f24ae49558cf717ee334c96c907925724aac67b92d726c22ea495d8e931d2e27ec40a934f259e395c3da82612592457a669cf9920d608ac3218cd317524aec74b89fb102a4b3c92c8e571d26457c9a793598f6a09849644cd3a5b233dc5fb8c931d8233ac3da82611e2e3a4c8b592591a161bec66952c7a57e4b7c9728b3d25b24ae49558f791a462e64963935920f24ae49558cf717523a5c9b08e93269e286c8f68cf1184a33046628e5725e64c248af53599f3241ac9048ba91d2e))) (q (ReplayFast.packedGroup 6 0x19649664c93909e383a908ceab242241aa691cf191dd14aee65a92bf9b7e470a9a3c6fd176e2b846b990b0a5a34b447474d0f9686343a968c9bf14824b329a7ce8f08be157c96652b9967a0aa47f04f799d8e4062834c9a71fd14cc629b8fc0a5b34b6499890691a623de495c92ab17523a5c9a7826125a24d1c95f92eb2576072c9338d229ef34cc483492d1257e2d845a992d925724aac7bc8c931d26481c28c8e7920f24cc45a992d116c23a4c90390691ef24afc73c8d3125b20984933507999d63b045d492bb1d2e3b5c6facd651a622d345398b43213e3ea486991191bea29342b74df5815e10243fa91931fca3fdc7fe8be30bde37d458291969beb37d45d18276a0d34cc49688b61257e41a474990791a464ae49558ba91d2e4cfc9a392bb23ca4d3c50d8a970e0a10b45a98e1725b24bac5398d4b1fca46446f484730bde2e5493b8e9918261c8471892191e3248fa8f2cb531e2e190c115906b1f3233c466091e4a5a34b446498f1d1d8233ac99892f71a624baa97bd2d11e3a324c7608ceb14362ea4747933116c24afc96c90691d2641e494192f714e63fdc54b92eb1aa6352c8c8919317162f8c9478f02a0f341e467b814b058e4b3a968cf1d19263b04675826126622d8495f92d925a24cfc9738d311aca3d82998d2d919ee2fdc99892591d264ae49558ba91d2e4d3c13090791cae4afc9a48bf51a46052c8af8af1058e45945ab8b55266609546998fff1ada2fc483c8cf72662395c95f934917ea348c0a5915f15e20b1c8b28705085a3aac9018c6f17ee49647498ba9268e4ab495d92b925563a5c9a78a1b106e098496c8f170c8608ac8358f9919e231fc6098711196e38a437b880d1c5e3a849aa90591e3237ec17f85ef1ff628247c98b731f8d2fc604e818d06fe4b525fad34919ee2fdc99892591d262ea49a392ad25764ae49558e97269e286c72b92d920f22fd48af8c2b17e232dc95f871119ee4cc45fb925918e64d247498ba9268e4ab495d92b925563a5c9a78a1b25b23de47018c77241247b478b906b0c863acc34a92bd26a93ace7c3865309a60eec074824f032e2d947598f1f008a17bc1364c77a69233dc5fb933124b23a4c83c8e5717ea457c6158cf11f3241ac11586431e2d2fc678b8643045641ac7cc8cf117462e847fb4bf59bba4cc495692bf17ea2fc463b8b6326ba410c096821d225e304c3888cb71f4e43fa9aed2bf18264d740a28b59269233dc5fb933124b23a4c5d49347255a4aec95c92ab1d2e4d3c50d8705085a4b6478b86431c6208ac8358f991e3233c417f85ef198233149799000a3cb3314979535d8e224afa956d2bf19ee2fdc99892591d264ae49558ba91d2e4d3c54b933f2692072c69190791cae14648af8d6504c24b649568e0323262dd47c952ad99ee2fdc9989259257e4cfc9a481cb1a4641e472b851922be304c382842d1d56480c1e292d91d264ae49558ba91d2e4d3c65b82610e0a10b463b8f170c8608ac8358f9919e231fc6408fa71c661eb482792ad1f263dfc48b935ca6634d2495f8c35186e309499891e50bde37a478892198e0a10b47bc8f311e324862788ce291e224d528f2d3312692309496c91e51d264bfc50d92c919e23e64835822b0c863c5a8f2d2b925562ea474b933126924afc06b8d23067e4b648f28d0b26c23e64835822b0c862ddc7db8ed696ef33dc5fb916b2196359468591e51d6a2ddc8c8919320022e2c2718b7502421b444328f2f228a1bf49618c889d6b057488c86d120023f9435c86fd1e5d3ede95f833f01ae348c6328c35186e4b643888cb71c520b04406912f1cee3a847db8e03073213642ed905923fa0b4c9708eb4a6634d2495f80d71a460cfc2498c35186e4b6464992bb1f0e3b0496b8ceb1f3241ac11586431e2e3a4c6858c650e2232dc71482c1101a44bc73b8ea11f6e2ea47478e0320b20b4c75a8e0f266246c27dbcfb71e2e33dc5fb8e9322d6432c54b8d650e26098474393292322464c9588b8904324ba45b08cf717ee45ac68590cb16aa2d5c7c981d7256a0952974ce6524ee369c2ef9172a66306d46df8ce2a69341e45788cf717ee4d2499892e924b2459478e8e931e2e190c115906b1bd23b14694842d1d56324c7608ceb152e385c95f8c7918f638ec2f784731e3239549a18c3f1876052c8249283034a4bdc6b28e2b23222e5474c87211c814d0e5fa8bf120ee3aec9aa4e3b99263c747628f87257e2fd45f892d10a3241ec71d934319914d5663c8c7b016e4d52974d2bf09264b4406b8c35183e4cc46f493491e3a3b14694842d1d56324c7608ceb14362a5c5d48e1725b241e467b85ef119211cc9748f172506190c97b822b1fee41ac72a8f1916ee33fc8af90cb1aca46445ca8e990e4238c2974cf1d19264cc495f849325a223242f780d71bd24d247628d29085a3b046758a1b152e4b647bc8cf717ee3a4c8b58d0b21964ba461a8c37257e31e463d8e36a5d33c64835822b1eba4bdc6b292e899ff23246498ec119d6286c7fb8a971d1e49a45be8e0f2326175467f8d4d251d2dde67b8bf722d6342c8658b7d1aca464a974cff716fa464a718cc7318f231ec05b86951f8238c48255331a692324c78e8ec119d6286c54b8ba91d1e4afc96c907915e233dc5fb9331183e052c28c925922ca4b4474992831aca4bdc8008fe52326) (q (ReplayFast.packedGroup 6 0x4f647c588690a6e3f0400a8e350bbe39b25dccf871d8a33c47cc906b164e398477e8e511d0e45a470c8e3b19c234cc69f8cf508364f3c6588cad19563a5c5dc8bbd178238347ca927727a2307c2368e37173e42ac6b28d691f06349c6318f0f0cde2e1c22d53df9f3241ac77e8e511d0e307c71b8d331682423442c932f146e052c7c153dd961a38943c090f71d1b40b47469026a7b734cc5a086c1211a216484d53d98a9a3e5413087b51a662d042e8908d203e377c5808e8126b23f4c6d38df10a1245e4798926b1cee15d424f9018a7af09843da8c151f3241ac5938e611c7633846998b4119ea3bf47c88d69211a3d9c6f893d51f163194434864b0a6e3f0400a80d71db23e0c5ca92c4a7ab2e5c81f53d39e722f347064b879d220f329e8cf9920d62c9c73091691c3238ec67a8efd263a3d146818db9182a4f443da8f9920d62c9c7308e3b19c234cc5a08d3f1dfa3e446b490ab211a2e1c6b7903f1f06035c7c553d19f12363c630866f0a9a43043c4855b114a3c3c8bc87d51b4e45fa9e7c7691d814f366d68e62a79723849e48fe1261a2cec92953c3a78641629e4c8570f9a494a9e3c33f046e480a9e2c60b1f6948fe5e38bc3247d4f0e7a39180a247448c05753c185020c0c93953bf89a2115493953bd9bbe423258ec69516394eee65b8ebb89423f0a824cebb20914ee66a790d0a637399473390f1a1e23cfc98d53b78226024492953b5a2be34c472b53b38f3a36f29d8d15f146e395a63bcc7723014ebe6218c471b764eb665d90c097eb2f1c5e18a3f23da37a465b8beb17e94a6e42e929aa27f035c89f51ef97e63ec460f91eea75735b49d45131988a3bcc8d49130a7533ffc5129044a74f35a45d8918ca74b33146608f3927473e6c7908cc71d862ea474b53a1867e08dc9424f0597923c14741539f91b2408a9cecedb20494e6e1f9908ca73337c47cc842d072a17648ad8f7f1542362481153978cde45e29cac6fb0c1a4a129c9c60d0df6480a9c8c705085a3aac9c68cf1185a30bc6708e3b22ba3ac4321538f9d62190a71dce3b1642397a9c6d1dd1d263c5c7588642a2bb38649c58b53169a3c5c6788e9318563b3a76acee51da93c162bd8bc717863c1465e915ca7174e2c6788b591e2e3a4c8f1538b984a3a5492c53899d72369c9be5385a70e4a146148c2727094e1e6118c21270b38ec67a4f0f8cde46a2810ccc7190631fc71290c501023a6a5fdce351da2479c5ff8bfb20413d062a68f411e1e48129c1c8e11fc23fec88e80aea3c7478c70c53819be2389485d906b1f3210b48ad8edb11d23dfc2e68e9ea6ff34a46788e5b1a214df613e8869182631947218e35002a256c7e0835d20854dee4ad8b0725c94de65dc8bbd21ad4dde6dd9375997644e29b9d3730fe9486660985370e4248647e05373946e27945d4935ea6e3357c1de9044a26331145f48ef32262360c8f351a99b5a46a29b7d1c521ad4b8e56c92e2a0e3388480c4e0d99d615ec20d8ec11c1a41c465f8cc3178a3b92784c57b1e114db689e8b1ca6d732dc86051a9a352479a9b4d115067a3d92937cc49188a49ba9b3d17923530ce48b952fb996e430298dcefb19f6031c8d653179a5639ee2118e7aa5e32ebc8c6534b9b2a4d2a99dd027125240b280fcd5f0b4a41129b1c9430b4a4aa66b292a9230d4c666e79044a66b2d3498e8e5123f23a1c8b08e189ef7382c0128f5a9a4b2d549ab4f5f9dfa38fe7ba91f9244a432a7bacf7521912e361e68e910cad4c765a68efd254d3df637d8cde964b04dc1508b24a5b7418c77e9224a383350c8e04f1f996e3c7a99ec137054243f2911d2231c6d4d5e7288e8722c1337e72d8e3697d74304305534d9c323dd69119168a5fb3184969c9b10cde3412960c9b11a094d4e79b8e61164e1e2453790bea54f396c7a24f899ca2349a5adcd3b1cdf0f0c8465365996232ac860531f954a479a980cacd20c146ae65b838d1f694b1e0da8f069d93487464a8ceb1d822ea49108ed71d2d4d2e1c88cfa9e5331246228f289dab3a0c76a52c582ce42348c68ddf1bf2406a9a8c4cb23654c2667582eb1dc63c946bb8ce2a5c70cac87e521f992a3b047478ce3243e06d47074da1996e3ed295bd16523f2482a71bcd0320ca45a472b91f899ff461c3c79188a68731946ab8d631c863ae271dd2451cbd31ee77e8cfc98f339845938efd1f223e2c63c8e19169e39447d28e8719ea2fa48b44c799dfa3e447c58c1f1cae41949068e869f1749147c54d299cb647aa906cefd1ca147de8fb8af116b22d4c90652b59ba64b6291ac01124694ba644092b1976a46f2970c345213532266ca8cfaa587230c8ba4fb7976a48da5bbc6fd1ae62b8486a53618dce33a2685cd6923154bfe04d8ffe9e2334dc2d4935d9a5e428278fc1650bbe3ed295ec6c713c64002759c4cb236d31de7a38fb49a9335246a390a4a66f33ac99b8e12a6ab473c88d4e2989be3f9297acc671d0e355c6b38d5b1ac63d6c73292f51d714ab65db90b497eb380c26c8fb5042247f29a4d119213d4b9e7019190a47748ec84f4cf79aca461a781c8191a72434a97bca41137e3ce278ecd51223548fe52089bf2621486670f91789c630bfc80051e5976e4a3a99fc30b24cd485e5db9216a3f73a3c1cc85db23f541e65ca8d631a2d39e6747818d013a4b32903ce8f0d92) (ReplayFast.packedGroup 6 0x374c5378fe113aa3c82a0bc705085a3aac75886431e2e47ac5d38ba116b22d945a08d33282e30546998b1920d63e64382842d1d563ac4321915d270e36e49bf9411282a34cc5cb8dd32825505675c941518c2363c7878789079a39dc9b2833d18fa440aa0bce55055216a4868914d15922ab42aa8b8b1ba6504aa0acf5d0c9e2e64a094c7d9976177c0b28c7ca8272d0458b903b1fc204a4580919d21be423aa08cd3316822b241ef90d0a81f0e642ed8f2ea81b2a84909540b8992277c7fd54099b96142478c838d1639501e4ea89fb27493cf68358f7f1d563cf472a54058ba235bc5cc8b6d207617545bc93f51ec53dd65938e6121ce38ec6708b191f164fcc7ba5403973235bc5a08d3f1632358c9ff9401207617545bc93f5230d50065a08b9716da4ffe5cb8b411a7e2c643d38ac907be43446a791cf176a446a9fec02921054fee4ea8fd89eb33bcc7ac8e63005244ea9fccc610cde4b0473b849f079a1e242ba933d00563d029f6d3ed173235bc1548b411a7e2c647f087a7239e2ed488d53618b522d045da9360a7e72c9c73090e71c76338477e93f31f064fb45cc8d6f1a522d0469f8b1927f235bc5a08d3f16321cec3d38ac9223247247d08bb7060a43446a58d1717522f2a9fccfe120762c042ea93f527ee461c6a59355a6aa42429fbcb79254d4fd60ae835923922e3a9f9c6fb24454fc65a080111a7643429f7c06522923fa29f6c4d11e8a394474353eb8f124eb49f353e989a2461a873cefd26993dd658c8efd1eea44447c58efd21ce39447435199968234fc58c8305207e1e9c8e7911a9da716a469753e39f263fa47ff826f1abe4652873cefd27c22c9c73091111c7633d46948f371a662d047a28e371f1217446dc8c151b1e19bc63090e71b1e30546dc8cf11a662d04564806521a245146ef85a90022407c93b8d2b1d0215345188d8b1b4e45e43c490bb1c4a4d948638dc727c9439e9548b8b17323e0c6d690e718c2363c60a8db919e22c6c6ef8b010b5200447e892771a5614247878a311b163cc43c48e771c6a15d485d8e2526ca127c8458f411b8e4f8a873d08f229a34bc89290e7155a006433b901f1d023b4c14d8dad18c2363c60a8db91e1e1e2471a9365160e431c0c691809da749dc1548fd10a122dcc76990451f2615546a68a3f10ba46645e693e71cc637e48df53e78f1238d49b2908aa553318433785d11a663bf45a08d3f27b24c3481d903f24ee17546e58b7916e6424469792a90cee3e0c80f90451e1e3a046a383cd0536446c7488b8105114f9681393e3a05a197476d53e1a54e4f7e5cb8d691a662d042e893df0ba22e5c6b48d33162e1cec3d3806521b6445c8a293d323154f7e81d93d516e634bc33b9044a7a7407c8c151119dfa4d329e8c30521a140663da8b432136243c7f053d9967a0aa45b64bb99f0e3b146788f9920d6398477e8e511d0e45a470c8e3b1c1a2ee47c38ec519e23e648358e87183e38dc59393d919c12ee67c38ec519e23e648358efd1ca23a1c8b48e191f222ee498e8d0320323e1c7628cf11f3241ac9e88efd22223e247288e8722d24c746818f451c1a2a5c3da8b271cc2386471d8ce1168233d45dc8c610cde1bec7298f83079a13445cc8e9124d63cc41508911147a376c39e91871ab63a0280cc33f1f1549ae09485091fb144467c38ec519e23e6483593d11dfa39447439169263a340c5dc8e191f2244447288e871e8a38340b387b51f0e3b146788f9920d62c9c73091691c3238ec6708b4119ea2e5c9ea923516da42346958de9055204a46a592771a5a3cc4935918d02fa0bdc48890191bf2039465b8c6727a5444619f8f8aa7a73a847e153d19c1a3e1c7628cf11f3241ac7308b271dfa394474391691c3238ec67093d1183e4f6471b53d19f0e3b146788f9920d63bf47288b271cc23a1c8b48e191c7633845a08f911c1a2a5c3da8f4527a22e446328c6318c23e2c7c18f8909a2358c9eb53d19f0e3b146788f9920d63bf47288e8722d24c746818c15177236e47a28b271cc2386471d8ce1168234fc67a8f911c1a1ed49e88f871d8a33c47cc906b164e398471d8cf519c24f4c5a08d3f162e38340b387b51ba23e1c7628cf1172e4f5491a8b6d211a34ac6f485d5055204a46a78d4b214a49dc6968f3124d6462c5c091b902fa0bdc1508dd5228e40648c1849f1bb2441488882891a2645fa9e9c33f1f154f467c48d8f0cde1bec7298f830f1238d46b79365218e32ec83e833f17023e2c5cc90a50baa2db29eccd371682423442c8dd321354f5e81d8b79230d49166f886ff1e4a35dc96a522f978248ba784c02526212fae65b8beb1e3d38367068bc11e112ee67c38ec519e23e648358e61164e2ee46618efd1ca23a1c8b48e19219238ec6708b411a663b046758f9524ee491460f8e371ba6426c42c908ca48b09847cc906b164e39848b48e191c7633846998cf51dfa3e44922931d1e8a340c60a93d71f123184337854d27b23e2c43485371f82486458680151aae36b46d38ed91f063a047a089430b4a37c47fe4bb99f0e3b146788f9920d639845938efd1f22394474391691c32432471d8ce117724f4460f8e3727a64f6c9ef8f8aa7a33e1c7628cf11f3241ac5938e611dfa394474391691c3238ec67a8ce11f224c747a28d03182a4f4c7ca927727ae3e24630866f0a9a)))) (q (q (ReplayFast.packedGroup 6 0x2ea4663906d22b23a0c58c942f1a22190c78b886918ca33046098dd326fe2c6c382842d0c9614dc7e08781161a00547b990f71c66389471a8ed9025a3ccc0e58e7b1eba3dfc00893791d7219bc73681b9211d3cce7cc8d11190a31fc6128705085a4e948218f0f1d7235a47998f7f05ee32dc4475435a4ee16a47698677203e3994a1a93a503963d749bc9388a68731949a193ff172a3ae46d98e42a7ff4ffc9828ee4a86b3b4c33b8d330c863c5c51f8f671ad2501c75c508f805248129bccd6f1a662d0469f8b1926f22e5484790911dca47245db911aa8673b544348c651826192c7e08781161a50c66b28d331636509c8228dcf25c62eac902542f8e0a10b47559387240633c46168c2f285b38ec67a4ef59dea4e62a15cfc127fb00547158e351cda06e49fe4ed39a662d047695429a03e399aa13cd33168219dc1ef8d2e9dab2f245e38bc320da323465f8ed49c6334cc5a08de90a6e39542d48a3f224a02bc96454219eea50847185425996232b404c5423996232b422d54219dfa0cfc9114e319c623d7aa0fc86918ca304c6c7827d0cde0a242ad8e9121821e044db8fc09e0335945ca918a973b1fd49334f339a6639649f887f49c633dd45938e6121ce38ec67a8efd10d231949118db9182634a47c78bb91ba6035c2498f831aca38c48a494011f122e549ff8ba91ade34cc7288f331d0e4de47a24e319eea3bf491180d71f06124c6e990e71a522c9c7308e3b19ea2ea47ba8e31280e3e22a00ccad1962363c33793650ab6116a9ffcd6f168234fc58c93fea80f19bc13e886918ca304c3888e4f1c822fec3c08e6d05663d4aa01c66f04fa3194609871117f6500c75253059ade2d0469f8b191a2e1ae41cc911927ea1b442ea9304a8070acc7364e319aca35bc6998f8f168234fc58c8b951ca23a1c7a293791e0e505479993ff976e176c9ff4f33968234fc58c8f2f215e42b484791d3060a2e3a9ffd3f5232150569368f20a6f32e546b28d6f1a6641e4271936326f14c7e1cc85db1dc92fee71a801525cf21a47e05149991a3a929b7c1ab1b4e4d9a9bccd331a7e2c6c1ac8531229e4de4978936e9eeb3dd48a48f7516a21c142168eab1d62190c973906b1f3245747c58bfb0e0a10b47558eb120d64c7c6e98f9926fe2d4c6788b4326da3c445cc8a731eba27ec9d2531fa0d63e645a68705085a3aac758864322ba3d146e98705085a3aac72a8b5320d63e646788cc7185e30b471d8cf5190631fc75886431e2e4dfc69b8b43169e4db49ae8b91172e2e6475c8f5d0cde36cc98f8cb70bbe05947ac87891cee259424f833d1e7a50544fd8f411f6a206426f93a51be24ffa5fdc6431e2e2d347a28b5319e230bc616915d1c7633d47498b511f16320c6408c7f26fe3a1c69b8b1716862d84382924b0d824db49ae8b91172e2e6475c8f5d0cde2fec65b8b5319e230bc6168e3b19ea19bc5a88f8b0d82331c5a18b61169e3c3c9bd85df02ca1e2473b8e67093e0cf46af8f411f6a37c455a8fff274a1fd453990d297f749dc2d48f1121a229cc1c28ac90fea23cc3dd93a51fa2467445893e31be20fb4789915b17f60962973d31d1ee9452698e906b27223e629ffce031fc950569f890d11efe377c4c28e9aa83b16a495c9417a29a01929bdcdad235238d49bd536d9a6e2d0c9ae8fe11592434442c90d2a6bb34dc5a1820716024d727bacf7520d63e649c88f7520d63e649bf8f9b0e0a10b47558b1916823ac4321915d1f164db45d18b59174247ac901906f1e2e4e1c7498ecf282e4324a0e8eab2406190c78b91eb16b23a4c76790c917422e8c5a08f991f3605f4a0c8eb9282a19bc6308f5d14de34145cc8f211cee27542a8833d28365042a0ece55283a3e647cd906f16822e5c63e9410a83b3ae46d989b10df619bc6308f5d1a0a2e6477988d91ba629bc790939927054db67ba906b1f321c142168eab1d62190c6788c251a063c5c7498ecf26da41ac7cc8cf1185e1c142168eab1d62190c8ae8c2d1c7633d478b8d11190a320458c8f8b168250748358f990c863c5c6888ba919823ce46638c83190231fc5a0937f0e0a10b43d38ac900ca44749ff911927e245240578eb91efe36cc4d8866f18c24b043c48e771de63894299833d11b23cf42d4914d1a964b9c7cc8f9b20da3a5c21689d510ae4e647f58df91e6632dc2508fc320a60e347018e311e314b9e9d2824313f63a6c7ae8dd3252a2e64973541da83a3e64382842d1d563ac43218f171a223a4c617915d185a38ec67a8cc7184a2d0458d937f02fa500c0be8d111f322d04382842d1b5e318ca03940116da3ae45ce8f0f1cee32dc2ef8165067a3c047da8f19156a14249d288571fa5500e7ae93bf1732500c9358eb927f23c62a0ed27705524f64a008b911d7219bc96083cd1c5e50246e98fd2a6db41ac7cc8cf1184a340c3218f171d263b3c617915d185a38ec67a8d111d0e32146408b191f162d0469f937f0e0a10b49258d330ba24f7c75c866f18c24db46998b4115920f7c868536da80a3d749b68c611a662d046d68f0f1c6a4dec733901f0cee0f7c697536da4ee0aa42d48fd11a5e372c28486771e32407c1c686951cce4db451e541ba23a02bc7f18e031e3d50665a08f991f362e5ca088c7d972e2d0469f8b190e761e9c56491c907be43446a78bb5223550567499394a823) (q (ReplayFast.packedGroup 6 0x3bf460f8e371ca23a1a9f5ce5b22d14126699908ca83b2d04a0e5421a2d238dc36090c8a85f307c9b68e37241a3a1a741ce8321cf4e447cc906b164e398467090e71c7531465a08c50a74b2ed48524e838e0a10b47558eb10c863a0c8ae8b19274a3e2ca17937f1dfa50848248d111e2e21a463287c9058e3d749f58705085a3aac7588e832842190c8ae8b19274a3e2ca17904910d2319460987c90a6e3f0458681ff1c5638cc7509434a7d739549f58eb91b66390c71a80151c814fae5ca9360a0931c142168eab278e33c29d2d4211d064dfc77e8705085a3aac75893a5177241ac58c864322ba50bc5a087b50e0a10b47558dd3209226c46d993eb184a3204642866f18c245e41e68e2f282241246308db31632190c8ae942f136219bc8bc8e77067a127c1e68ebd0f1238946638cc11906320463f8c251ba641ac9bf8b411636286c17588370f6a1c142168de327f23cf478c80111a76343c094908f24d614245cc8f5d13f650349d18cb702ca177c7a08fc3157249146fd915b141202247e354119caa0aa49598fd31a6e502484753eb9b662c64a1789b11b1e374c9bf8b411a7e1ed4382842d1d5633c49018db9182a1bec7ae866f18c235bc5cc917927d62e0485285d51fc1503617f851d28163fec8ad8df1281941266e9906b1632190c8ae942f26fe3e6c5a087b50e0a10b475590491ba641ac3218b41152e1ed47558bc3178e2f248f592031e2e383c37d8a6f1d723d745cb937d246a50447f08e031efe455c4ea82a9191a505472a8ef91c1541266788c2518fe32046418c851a223c5c75c8b97246a4db481d8fe1211e372c2848de905523c6472a8f3d026e41244b25421a74a1c142168eab1d623a0c9bf8efd2842304c58c864322ba50bc9098c6b04fa4b1413e8c6b18262c6c90192011b723e5472a88690cde14dca008fc1161a005471a8e6d037200a490252c599e230946638f171d26492c434866f1f2a3954a15c5372855484e6e98b190c864574a17937f04c21c142168eab2426374c6098643168247ac900913f1e2e3e547ae8eb91caa3194434864b0a6e3f0471092c4a42733c46128c7f1902320c6888f171d263ae49258d691a663e5491a904527523ffc72a8dcf22b637c490992ef1d3d5086321915d16323e2ca17937f168209843da8705085a3aac6e99421184a34447438f171d26492c6998f9527b63954846908f207e4f5480f8b9117323ae473293891eb950866e9906b1632190c8ae942f26fe1ed4382842d1d5633c45ac91eb2406480478b8db91866305461b8d331f2a4b7472a8f7f28260bdc5c88b9717323ae47ae8d8f28414e26337829b26f53c2696a8d672322345c784508f9a063a54767537999423f0a799d36d24e54b2627f8c999d3a408a768c6152867370c8124e839f3241ac98e8efd24463a0c7af833f1f3241ac7418f5f22222c647c5931d1dfa488c60a8db9164e39848888e3b19ea3cdc5a08d3f274a2a5c3da8dd30df63e0c6b78b9928663e246c78c610cde4b049f58b81214a0c147684c5185523f82768ca970f6a40ec84693f71a96461a98fc17d18c24cf41e692c0a867358c81d93f7230d3a0e7cc906b263a3bf4694911124462d0458c93a51f2a49dc7418f8b01ae3e648358f830a6e4c748888efd18ca2c9c7308e3b19ea192c9118c1110d23f0400a8ed91c6a2c346dc8dd3258a3e2433794011cda06e401490c4a58b35946998261172a499c6f892c49d073e6483592dd1a5634cc5a0908d1bbe4c7477e92231b1636e45938e61222238ec67a8f370f6a374c61b8c3527c22c047c48fe11b1e31845cc8f8328433c3c3c493e7217638946e38e8ca74b4e94382842d1d562c64758864328423a0c5d494329d074c748358f9922ba50ba9d2d3911f3241ac5938e6121ce3dd671d8ce0a86750cc7ba8689058e374c3e49421169a3d147438b531f1e41b469b8705085a3aac758864316824c7478b8e5120d63d747cc8c6510d233c46608cc7274a45645398e8321a64c7c298937d1d7236cc3378e4324323bcc93b88d908e64e64714537d9bae358c9944e29a1a638a2a19d42116a61c142168eab1d62190c5b08b4d1e8a3dd4a19915d19e24c749bf8f1718fe32046418c85198e3a4c925937d0e0a10b4755886918ca304c5a98cf11a6e2d040488a7321423b4c72a864b0a6e3f0458681ff1c5638cc7509434a6fb4e941ae886918ca304c5b08b1b1ba6072c7ae937d1aca304c69b842d1d562e54a1393a9208a3ffc8ad8dcf1be24d0c72a864b24263b447e0537d9d7209f4337937d1f8236646d38781161a005474890f31c6638d48bf8e6d283e28f464d8c51240a32644475433a8423e64835931ca68734dc5cf8b411a7e2c642d48f11229a28e48dc90a8a86b331c65b8fa70d5e420c25087fb1f852c766428c8116393b467688014a8432c64a10906b1f321c142168eab1d62190c8ae942f26fe3e6c8368f751ba650d43e482c7067e4f1c3448f5d1c6e340c67893a51982331c5d48f171d26456476788691d064d0c71a80151c8150d658c942120d63e64382842d1d563ac4321915d285e374c9bf8f9b20da3dd4a1a8dd320d63e647cd920320de44fc90084931eba3c8471894331caa28fc2398ed306264b22a1accf1184a33046638d111752340c7438f171d264564767924b1d0634cca1a8f991f36) (ReplayFast.packedGroup 6 0x4fce37d9222a7c3439c7cc94171dd216a48358b271cc243a48888e3b19ea3bf45a08b1b16324c746998ed321a22b249f08f8927e619bc33b82a91a5215b46318dad212e34a466285d1203e3f4c7408dcb0a122dcc7988f9312220fb451e8e7d119a02ec4b68f8d20654fce7c18b990c9e4ae2a0bcf9920d64c74a0b93f31ebd505e7cc906b1dfa505c7288e86a82f3d148738d331f3241ac5938e6121d2444471d8cf51dfa34a45a093df1f12505c630866f0ba215b47878dad1d060f3471a8dcb18020a8479f8b071e624604667812920663f4c7408065228a407aa0bcf831ade2e648cc941725513a0e630866f0ada3c3c6d683cd1c6a3a445838a3d19a24602874d0e91d0641ac9c88f989d073a0c6138c2921d2338471d8efd269943a68748e830e0a10b47558eb10c8631e48358f9922ba2c648a18f8b185633c478b8e931852309c71d8cf523d62d4c7cd937f1c2e3d445788b4116c6307c76a90e91d061c142168eab1d62190c63c906b1f32457458c91431f1630a46138e3b19ea30ac6788f1723d64dfc99e8eb91d562e5489f8f5c9dab395476a8b951eba3aac89f4ed59d7208dc95b917d1daa501a99ec46d18ca192c60985371f82005471a87811d2207fc3378e6d284606e40148c96a1d33a0c382842d1d563ac43218c7920d63e648ae8b1922863e2c6148c271c7633d46158cf11e2e3a4c5a98f9b1c2e3d445788b63183e43a47418705085a3aac758864318f241ac7cc915d1632450c7c58c2b19e23c5c7498b531c2e3d445788b63183e4cf47418705085a3aac758864318f241ac7cc915d1632450c7c5937f1852309c71d8cf508da31943258c130a6e3f043c08e91161a374c61e814b284a50c47ae533d846e4ada874ce5521d247ac5a0917d1daa501c9b08eb8a1d308dc95b539396822b241ef90d0a2873a0c382842d1d563ac43218c2b18f241ac7cc8cf11e2e3a4c8ae91eb174e2e845a98ba326fe385c7a88af116822d8c60f8bb922862e2c5c88b9717323ae47ae9393256e34cc874819b1b5a30a46138e3b19ea19bc2368f991f3610b42a68f0f079a38d46e98c3911263a4487e92e3267a2c1c7528a3d1bc221fc78c918113aa37ec8ad8e031f962b748009153062543a698c8e54a2873a0c6158c7920d63e6467891eb0e0a10b47558eb10c863c5c5dc8e171ea22bc46148c2722ba38ec67a8e9326fe450c7ae90e91d7231843378d6f08da2d4c5b18c1f21ee4adc2a389b11b664b041e68ef321fa23646f093171d0630ac63c906b1f3233c47cd8bb91c2e3d445788705085a3aac758864322ba47ac78b8c29184e38ec67a8e9326fe450c7ae90e91d723184337846d16c6307c5a990f7256e4b041e68e77067a151c4d88ba117462d0498f92e312fe3c640948ea50aa2506c8ca53179caa0aa42d493171a7a408c6e98df127de314298cc2a90b5244943c98554a62f0aa45a093d11ba63f829e8cb411a7e2c649e850f79ade2d0469f8b191a6643dc9e8c73b0f4e2b248e493d1223543a65e38e0f16a641ac5a08b63183e10b47558c7d21ee4adc8748d3b1efe465498b854708da3e647cd897f02fa2f0c8a48f211c16371c35e8e4d22ae4b8c20153179caa374c628519593aa15447f050e998fa2d8c6e99412a1ef34cc3279412a2871c142168eab1d62190c615906b1f3233c478b8e9316a62d8c60f91430e0a10b47558eb10c8630ac8358f9919e23c5c8f58ba7174634cc9a18eb921ee30a46138e3b19ea19bc631819b08da2d8c2a68f0f079a3b7c6e98c391d2241d4a09933d147a378439d8f191bf643a40948fcaa1ef39546e9941ca287183495b540391623ed29a1cd3316c631f46e99412a8232d04a1091df07be423263cce83184e30a45dc8efd1a524dfc7c78f99222238ec67a8c79282239449a19403268631e474191111dfa31946098e511852309c71d8cf509ce192c29b8fc10f0200540ff8e911c6a052c7c18b951a4e19bca118e6d037200a464b54039dd2052c7c18b951a4e503428c9402a68731e47418efd28223944743937f1f322d8c9a18c791d06444477e8c65182650447288e8722d230a46138e3b19ea139c694937f1772192c29b8fc10f0200540ff8e911c6a052c7c1914309ce31943258c130a6e3f0400a8ed9161a38943c08b63046e43dc69b8f8f1682432493f8ebd232a4c5c73d914d1a56206485151959ac64654a13931925c546568ab8f20a287349c3378e6d284606e40148c96a6873ba40a58f83046e49fc9a14ebd9ac634dc5a08b1714e64e8c75e9143228a3e7c82293a91e0228bc8ca4ebda692461aa06cb41050229cc7885149a29250329d1c09114e6428aa10d1491d863c82a08ce831dfa307c71b8e511d0d4c5e2d48011262e49da63ccb4118f2504469b908d10b2374c84d54119d063bf460f8e371ca23a1a63cce8318f631e4a08942127462e6475e54219d063bf4a088e511d0e45a463d8c791a6e44449bf8f991a523e3c5a08b1716c6307c5dc942121924db49ae8b91172e2e646938f831b5a066c9f1819b1b5a30a46138e3b19ea19bc2368c2b23521e241e68e351d222c1ca119181031a431a9f1cee90b523b4c78890d10c7e19dc6f98a7310320e1456488f31a563f4c8ce93e308ba224c5d49149282a3ce45f88cb71b8e4c2a9d1cdd326d950365d494149d7b18347c154119d06))) (q (ReplayFast.packedGroup 6 0x406484651859b6646128becd33168243a47c7921d17de2fa467a8bf31ba645f46e98d331ba22d048748f8f243a34843218bef17d233d48fc8bf3188a50748358f9926fe33c45d48c25185633046628d111d2e3a1c78b8f391d261ed4130908d10d6216458092472136476472b939321ee3f848af8eb91eba2e4480f937aa83b374c8748bef17d233d45f98c45188e3bf4a0e8c3d187631ec8ec942f272643dc5c88f83247246a41e68e91051150768748bef17d233d45f9941d18ea43a477e8f371ba637445f78be919ea2fcc6218c45266a4b6c66f91d9182a4e4c91c8dad18d24d9c92f93af079a4f9c8778e91282550767c190f7280945f693b85a922fa45347068ba91d2e50748748d210c863c5c749886b19fa3bf48358f9919e230946159246a83b4764a0e8b91172e2e6465b91f11ba243a45f98c4317de311c79b8efd1f06394491c8c751b5a3a1c898925f218230d483b8e3711264e8c910537b9cce4deaa02d2db23b143de6b78d33168234fc58c8b9927a2501487b54138ada3dba9c9cd33172e4f7c9c99412a1d31c142168eab21d233148738cf1271a3ac49bf908f16a6190c9c58b5d1f023e2c0a58f5d1e2e3a4c11b920f1ba63194609938509ce3bf47cd8cc31da6395432585371f821e04a188b0c9da734cc5a0917d1da641bc33b93ec9f0343a48478cc521ce33c4382842d1d564e3475886431e2e47ac0338b5d16a64e2c749938508da2d0469f8f9b16b24dfc7c08bb91ba650848748cc521ce33c45ae8705085a3aac9c68b531d62190c9c58f171d264e1484791eb08da4dfc77e8b41174e2e849ca920f1a664d0c75c8e83282e39545c59318a8433d745cc90f7241e25fc63382d3284231f475c866f20ce4b02a10cb991ade2d745ac91951fc240eca1081290baa46748ef5067970e28f29a1d0e9198a439c6788705085a3aac9c6908f172e4d0aa0bcdd30e0a10b475590e9198a439c678938d1d62190c78b8e9316ba2d4c9c5938526fe3bf49ca8dad241e34cca0e94171ca9423e8738705085a3aac8748cc519e23ac43218b5916a6423c83392010e0a10b475590e9198a439c678938d20ce3ac43218f1723d62d745a9938b1d264e149bf8efd19863e6c836915917724fcc9bf8705085a3aac89f8f5d0c862d645a9908f092630dc6198dd31a66374478b8c6516ba4e2c749938510d230448358f9b1bae509ca08921324ce38c45ce809b147e3dfc7828e5505ee370c32593dd1f814fcea038eb8a4030cfc9005383947e499a5cecd3327e2045c5ce5067a1ce1c142168eab21d23314678938d1d62190c5ac8b53211e2d749c58f171d264e149bf8efd20d63e6c7c08bb91f16419c90093830c863c5c8f58e931ba64e547ae8d6f17324fcc5a08d3f16ba2d6463e94191fc240ec83781290baa46729f9ceb91b66505a9c1ce5523d63a4c5a08ba11746374c9ca8a6f1eba2e6462887b518fa477c75c9421136236cc630866f27063bd677a92c0a33b467485291cf15cd419e87390e90e0a10b47558cc519e24e345a98eb10c864e2c5ae8f8b16b24dfc83390e9198a439c6788705085a3aac9c68eb10c863c5c8f58d3316a64e2c5ae8f8b1d264e149bf8efd16822e9c5d093f31a662d645cb8c7d1ba6504a9f9ceb927e636b4a0b53f39caa0aa42d4914d155a15546e98b8b2839419e7ae8b9921ed439e8748f811f3241ac5938e6121ce2d8c8338f9920d6444477e8b1927e63e2c873906121d23e6483591111dfa2c649f98f8b18ca304c84c8f8321ce2c9c7308e3b19ea11b46948f8f16822c6c5b18cbd19862ee4a158dd11a522d8c60f8b951ca23a1c71b927f26c23af493b8c650c9611b460985371f821e047c7851918723c849719156a8573e2413e866f28563ba48be8ed30af6425c51b940d1e221a3470585192291418611b93eaa0cf338471d8efd159a3e448338b4f19fa41829f6cdd30a32499c51f8f20a7e73e6483590991f062e648738c1f27a638dc9068e86a1333e64835911121ce2c6484c90e91f3241ac8888efd21ce2ee49f993ed20d62c9c7308e3b19ea11b46948f8f168232f49ed86c10af64db45cb8f891d063ba47888a730d1a382c4499148a7db18349f553f39f3241ac8738c1f1c6e4834743509982963e2a6e4ce4b1f85505e65b81650bbe31b47318e77067a3c7c6688fc2a7a711549b64f899ca2349a9f5d3eb21914a9e10c92a6a7c30b4c82c52278932489a873d0e721d23e648358efd22222c649f08f8b19863e247cc906b21ce444458c93e11f163bf498e922327a6439c7cc94171dd216a4874906b22222c649f08f8b1dfa4c749118d2916822c6c7c08d331da643448a6867714a6058c6e48f01230642646e9901e9b933e6483580d71f054f4e19f8f5e9f133e247cc906b164e39848888e3b280e33d2a0bcf9920d6439c8888b1927c23e2c77e931d2446505c8748f9920d6439c8888b1927c23e2c77e8c65164e398471d8cf50c9621a498e9223182214dc7e08b411f0234cc06b8f83172a39447438f45128630cc61b93d3128635bc3c08f3f002a3e6483591111dfa2c9c7308e3b19ea2d0469f8b191986377c00883051a564fd49ee8cf71b3e365c6e48ddb043244ac7408ad914ae3bea9e9d0d114a6058c3fa93d31e01505e19f8f5ea7c3439c7cc906b263a3bf49f08f5f282e3ba49f993ed1f05) (q (ReplayFast.packedGroup 6 0x48829b5cd210c863c5c74991ef167a2d9490d9215152e1c4c13087b5178e2f0c5ae8b5923f2483c6a48d210c863c5c749920f1d56480c60a91eb1b7247bc59e8b65243648540b387b51886311c631936b167a0f7c824536b9c0a4dac5cb8d0b1656374c81d536b9d7236b49b5925e9a932fb46b78d6521ee2e643279195230e46447028fe1207635240d38b2b165247248eb90451f260a440cf8d451c0e465c437900e991f27549164b87a43a31146238e0d1752488465b8c670d2a3a5c97b845b1d1649ea95cc85f1e714d7e6b190792316465c8c34f859ace345c8c880251e5d3f2607c88371fba20947e4518b9aba462a92ad17d21d24b6c6158cf11f3241ac77e8f91183e3df43d48bef17d233d45f98c7b23b22cf45b191f926a6495487491f925b6307c6158cf11f3241ac77e935322fa3e447be87a917de2fa467a8bf318f647647c78f8526be098495c8b91172e48e48988dad056e2e1c3608d3126e23a0461c926e970f307c71b920d1d0d4ae68748c2b19e23e648358efd183e4ae43608e37241a3a1a95cc167167a3114623903b2572372c59592771a1648e463491a903362e1a9afd1f9183e4d4c6158c951c1a39447438e370336318c9af8b97247244c46d6925f001a323c8c0535f8d82318c59e8c45188e3f847b68de913aa04a46e592211e620a2455a8e8b25bd49567c18b990c9e49547c8873b0f4e2b245d4935f21d9495681d8b2924aa38dc9068e86a4ab3594698937320892e1e5c38288991f02746474f7d969e337a912ce871c6d3e168fc8c1f26a62cf43da8f851c1a39447438e370d8234c48508a731126488296dcd511d2621ac8be90e917de2fa467a91f91a422fcc382842d25b64c5492387b502ce476459e93d3244a3df477e906b1f3233c468892551f3233c496b8b3d188a311c382842d1e9a318c88d8dcb12e23c641c68695163a44f422d52559eba2e6492a903b1fc22cac4b882a9034e498c78c927724ae3ae27bed2db26fe3e6483593349e9b3e3c4ea89fb2441495e65b9184a44b43a48be8d511d2621ac96d93d317de2fa467a8bf3248e476498a82610f6a47e46908705085a4b3c9128efd20d63e646788c7f190634447439257172e3ae47a691f9259e2fbc5f48cf517e6491c8ec8d210c86318c8988dad025a00344b292e51cce3df41de8b3d045a17447e9901f1f260aa469a8df11d3d3df68af8e570d8234c49b84f4d97323d72912d0e9244a3d345f98bef244a2e445cb9239226241dc7288e871a213d365cc8f8320d64dfc7cc5257967a1ed492b915f1e9a395a9e9d1f927a6457c72b8b4f16a21ea29e9cb5516ae1ea2912cb3d0f6a337c7a6c6c11a62426c1038fe0a5b745f487491f91c322fbc5f48cf517e630946788f9920d63bf496d8f911a4a47643d48b3d1e9a1ed491293d316c23df29e9cf8327a6394474352259e9a2a5c3da90e917de2fa467a8bf3184a33c47cc906b25b6476459e8efd23f238647af92251f0635949eb9356a7a72e6470c916123d24f4a7a6d0e917de2fa467a8bf3184a33c47cc906b25b6476459e917d1dfa3e448fc8e191a4a1ea47c78e511d0e45841168f4d223a2d847be511d9f062e648f4903b0e761e9c564911d223202bc5378b991ade38349108ec919f13d368748bef17d233d45f98c2519e23e6483592db23b245f477e8f9123f2386469287a91ca23a1c8b0822d17522cf47af92250ba2075c7c18d6f1aca2e647a6925709c61cec3d380651e5e47248a28bb71e3a41126a8d0e91a42190c78b5315a1d23e3c90e8ba91d2e4c546788f9920d63bf499ad33519bd489663a917d21d23e3c8fc8e191886311c6128b6119e23e648358efd1f22349491287a923b630546318d5128122e5c91c8dad24be32dc86054098f6a2cf48fc8e1924ae45847288e869aa32cf48fc8e191c1a394474391610ba208b40eb8d511f222cf439d8ac900ca4724a048c691b5a497c63a8c43188e305465b90c0a813451491c8b7f172e35a48228d4f176a3e826a8cfd313aa2054910518b91fa462a6a4c2610f6a2cf481d8fe1165217548528d491aa2411292bc5d127a708b481d54059b8641fa8bed0e91f1e4874690864317de2fa467a91f917e645f4a02906b1f324dfc6788ba9184a30ac6608cc51d2e3ce478b8e9310d6491c96791d927a641ac7cc8d210c8633c478b8e9310d63e3c90e92d717523a5c6608cc51e7230ac6128b4123f21c14216925713aa27ec9105257a4ae318c90e8ba91d2e33046628f390f6a32146408c45188e446c6e5850928123c640d28695220a116a92bd15f1cae34dc846885921364f2492b53d39eba406472b934122bd50168be90e917de2fa467a91f917e63bf4a028c1f18f647649a9860d1f062e649e98e371ca23a1a80ccb99168234dc22a9018a4af27ec910511b9ba63f4a9a9d0cb1cb64192a02d0e922fa2fbc5f48cf517e650147af90e91dfa47e470c93351efa3e0c9a9934122c239447435353973247e470c8b411f1e31147068ba91ca23a1c8b091e9283a48e46d98c6126a635bc5a08d3f16321cec3d393d1239244646a5911b1a2e495a9a9d19527b2488493b935326cd34b669592771a5a0bdc55285df02ca3bba9a0ca970f6a2e646b78b4123324d049ebcb9909a24f5aa0ecb991ade2d0469f8b191ac631f45b6903b0baa2de49fa9186a033) (ReplayFast.packedGroup 6 0x3a1c749886b18d634843218c49188a2fa46d691a90f120f346e981cb1c4a488498d8d5f24f63e4c7ff83bd1a664f4a9d8cf5d276214dc3908cc5198231ac62285df196e39b43c48e771c6a38cc19e895b1f4e3c7c82182f711a23dfc96a8d35267d4ed693b8cc5198247e469093b51ba63e549e991f91d92072c91053b59eba4ec47ca93d3243a2ea474b826118d647e47649221196e1c449da845d1bf637c422e885d25aa3cc47bf53b5a4ce4ccc9da4fc9a1d2349482e8e511d0d4c869678f5f184a4c826fdcdb525a93cc6468821121e3370c9404c93a68e40046498e0aa4f737c408b8e9ea763250c9d8525b98863114623925a9d93098451f933322be38b472b4d259a9245f48f790e9184a36e46088cf11f3241ac77e80d71f0635948fc8e191a4a3e4454b8c6b1886311c7288e8722c2250c76492771f2a1ea493d8c49188631146238be91bb608647408da721e232dc742527ba326380c65b8711222a0cf493d8fb520b23cc46fc8dfb04361bbc4d38fc8a55f369c9574ec9a3f238647288e8722c2250c6b28c43188e3b248c98e0317d53b266248c4517d2376c10c8e811b4e43c41e693669a9345f48f78c6b21d23e3c90e91f91c32310c623857b262a2ea46128db918223a5c6788f9920d63bf47288e8722c2035c7c18d651286352493b8cb71d0a4304748878922da3d6c22e8ec9188a311c6ed84e30faa0b4c7834ec989263e3c7068ba91d9248848c984731d6935266088db918d6310c6228c470e42496e2ef8cb724b639b28f7d1ef152e43a46a48c1f185633c47cc906b1dfa48e45bf91f926a635a47c88b6322fa052c7c18d6f172a2ea45da8e511d0e38dc93f8b43268a345c72253739d223a128f7d0e91a92307c6158cf11f3241ac77e923923f24d4c6b48b631f1e45f47068e511d0e38dc5a18d3123de43a48fc8d49183e30ac6788f9920d63bf49a98e511d0e38dc6988b43173e3e3c90e8ba91d2e48e45bf8d691efa3e445b1917d1bc6052c7c18b9524fe4dcc82293a91ffe4e9c5a1899302c6445c7cf93131e06107c4538f8520814e9e6858b2f0f524e9c5da9354a3df49dc0a58f83172a49fc9b98fff147e14649104d499e26352493b8d511d2621ac8748f8f22fa47e46908705085a47bc6a4927722fa43a46128cf11f3241ac77e8f5f1ad2035c7c18b9524c2059c373918ca4c347e470c8d691f22394474391611286124c93051efa62a4b3c0b380f91f2a35a49e9933520d63e6496b937f19e231fc64291ef196e1c448358c131886311c5f48c7518de317c72481ff100e377c6c08fc1039602dc9108f19242228fc83451ef9eba2e549b5505da3f2417470c4f139aa23ae491c8d1126423bf29b5c6e723194cd677e9334991f380c7da4d499aa23a4c43590e91f1e48748be91f91a421c142168d4920d63e6496b937f19e22ea46128c7f190232146608cc51a223a5c98a92cf1d72059c54b8b7f1ad214dc64791f9259e14dc6098d6904c2310c6238c7518de32dc89c8e490c560bdc7bf936b1a6a3d9c72c8df11e2648829b5d15f1cae374c6874c8f98ca3d746b78b95231a37e45da832d196e4b546478b951d0e34843218c49188a2fa44a18f6326fa376c10c8e0326d63992647d15f1cae2d445a18a37214a41e49a291d3215d35268be90e91e6e3bf47af8cf1266a35248be8efd01ae4cd26a4cf831f1e47e491c8e191a92323c5ca8d6902ce46348f78baf065a2ed490e8ba91d2e2a5c1308db912863d8c83c821916ea3a048228f931a7a34d46f88d2b05ee28c47c391fd251e124c9104c8fa2c239447434d499ad247e470c8f911ca23a1c8b08943092649829b5cfb51b5643c411a51ef972a35a40b3918d152e09846dc91f91c3232549e78e511d0e45844a18f63232241e410c8b751d0241147c98d3d1a6a37c41538d2b05ee28c47c3921f178247f27c3cc491886370c6d58e68a4c33e3c90e8e0d17523a5c5ca8d6f16fe3b249109191262605741ac8531223246348e486d1176a2ebc5c79261128a43547f186b91e5d41768b08b4d1c6d3b8e771905ca2fb43a4690864323f21c148be8b651f0e486c90a87b51e2e3a4c8f78b3d26d635243068bed173246544bf92209a934dac69086431e2e3a4c8f78b3d16ca486c90a8a970e2609843da8bc717862d745ac91f9241e352469086431e2e3a4c8f78b652436485450d8be91a3a48248358f9923d62e845d1819b18c6323c5cb8eb91b5a44c46e9800d1e9e46049168e0313aa3f8a647cd210c863c5c749920f23de2cf45b2921b242a12dc0b387b51792487474b8be91a3a48248358f9923d6323c59e8ba7174235a48c68df9176a2ec41968cb70aaa47fc5f88de91b6231da647ceb91b5a44c46e9800d1fc23d3c647517da1d22fbc5f48cf517e645f496d8c2b183e2d8c6788f9920d63bf463d8f9123b23df43d49255170e495430692da970f3e0c5c38b99167a3e447c7921d1892310c3da873b0f4e2b242bd90e3222e44645d490ed1d2e11547818f851a563d6c6c48db702aa370c9af923922da08443c48e772186001c6dd92b920112e1e7288b3d173246547c791f9188a3a1c71b91e91c8e40ec6f482a90252372c5958f31170e059c6879263247236cc696536b9a42190c78b8e9323de2cf45b2921b242a1ed47c391f9085a3aac901936b0df62fb45cc919514de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc7365203990a31fc609888ea0a3414476290e91e5a455c07a92030c960cac17b930ea0a314dc70b91f521d23b1432991551e5a47dc1308bf7198e33146608c8318fe30bc6168c2b184a414432590e91d8a3cb4632886922ae0cac3fd9017093e03947158ea11f82317475d5051a17a33d46bf90730f12182c2d9851f1c76259474d8ddf144e325c632926d0ff64f1c7498f1720a2190c96a8eb11b863b447558d9d1a7a3624943902b259e3a6427993b71ad24ea475b50519c2e47dc6628cc11c0235d425090551f8641445c991bd065a3a646d69286a78f38647628bf7185630947aa51f79d8633146608f3917523a5a901cec517ee320c63f8c2f185a35fc4b282f71d354c3e6418c7f261e3a6a8b7ccb520b12c86690864323f2356c6b28e6521963a1c832528b98c64a2a904d1271dee3b6c74d4f8b9e963e2a7c7ce1922fa3a1c8b452ab9a2a3b04329531da63a3bf49114f9b964e398467a8e3b1dfa4d32761c41b1d8632347cd92ab21d2455c7964ec39f364aac8748ec31e593e6661591f5184a491a7a8caf123eb21ac74991f51c2e3d427cdcf9b1f3241ac7c78d29a41234a258fcb1f16362b34590916e9e172fdc64a8ec097ef2fdc78590e8a64b2c9c7308f74a3530cac2a691a903724c92936cba924d94dfe5a88b5723e747cc8f1517d9ca23ac47ae538fa71e45f280ed01d134a405a8bececf1e2e3a4a874c705085a43a48be937f1d5647e490193c723ed480e8fc920302962fb45b2921b242a286c5f48d1d241241ac7cc8eab23da304c69086431e2e47ac5b28c43192a3114623853718ca1b5c8f08c651aca2d9490d921502ce2f2490e8e97178e2f0c6228c47172a4b1c8c68c5b1b7637e47058e0f05a6116c7458fc2a3c33ae439091e11a9147b672a91ed0a3248b28f6c473147e47b28f0d1e10f023a447e49102a4073aac9e38d210c863c5c749920f23d634843218f171d56480c6dc8c1123f244fc5f692c71d722fa468e920924b639546358c111b722d9490d921514362f2490e8e9717d23474904906b1f322e845d18c43188e374c249922d17ea11cc7f1525b98d630446dc872124b54b1e6b28b65243648540b38bc9243a3a5c5f48d1d2412310c64a8c47172a4b1c8c68e551bf214dc632832d196e47fc8608e850c163ed442f87d7220544fe755913ea3df2d0c69b92b29f93019c14451e1997636ec60991e11a914dfe9bf8fc9046e45f29bfd0e91a424dfc8f78f5d1dfa41ac7cc8cf1184a4c5450d81671f1e487496b8ba91d2e33146608c8318fe3f246a88e9310d645f48fc8c450e0a10b493b917d21d234849bf91ef1eba3bf48358f9919e2309498a8f8f243a4b5c5d48e97198a33046418c7f1f923544749886b23f23114382842d1bc63c4c54b8d11198a330499a4f139e2631ac6d98f6b24321e246e986891c4a488479e851d25f217bc05b8f18a4ef49dc9b58f131ed61e247128689244211cc979925326064be472b851d0dfa457c7bf8e0b1b12383c35c9001257a37c4a1992d4a6d7358c5ca936aa66b48745d48e971a42190c6e9868926fa4bcc91051ef9f920b1c8be537fa6fe3e6483591ef2669494e181828124a54ce65db9338a58f358c5ca86e723193dee2bd8f7b1eb632f496351ef9f920cfc8be53219eb635dc7058f7b09324ab26bdcd7b2559324e2f78a1b1c06324c5f84fc99f9249dc8749321183e30ac6788f9920d63bf47be91f926a63e445b1917d23de3e3c90e814b1f064cfc8698da71b6a2ea474b923b1f2a1ea48b3927f241a3a1a8b3c26122ce117478a934519bd434e99f9321185633c47cc906b21d245f48f78efd23f2307c9a98fc902963e0c93b8b6318d63e3c86991f9183e4d4c5b18c2b192a31149e78e0d276a349472882611bf23a1c8b98e3724fe1e241e68d31268a431c79f9267179e2b2c918845d23f9434e8698d2b24fe48347434d2ba1d2307c6158cf11f3241ac77e8f7d1f2249dc7ca87a9143603e4130917d18d63e3c62287111a5632dc2398a3f27623e4c6fc8b3122e63fa473b8859067a323c7f24d2b8a324882869d21d17523a5c8fc935318d615ec7058e511d0e38dc93f8b431a621a3486987f524ce37c422e885d147e32dc3888f5b1a563cc4910523ba6a615ec7058f7b1eb639445db8d731d0e38dc93f8b431a621a3491d533fa64230ac6788f9920d643a48be91ef1dfa47e460f93531f92052c7c18c1324ee3df47c88b6318d63e3c9d78789267e369c6928df504c23e543d48dd30a32488451f91679f26499c1de8d3122ce4892692cf7d23f24d4c7c88e0d1ca209847ca8e870f5238dc6988d24a67f31ac60993af0f12307c7be91f926a63e445b18c4522e637e49da8df504c203e47ca87a90a3248840c093b188e628fc7c98b311fdd37d690e8ba91d2e32f48fc8c1f26a62d8c2bd8f071ca23a1c71b927f22da3d6c22e81b51bea146491053b5a3f24d4c6b28f7d1f223834728826101f23e5474387a91c6e49fc698932f208a081c42c8b311fb93f2699091ef22fa1c848748c6b188a352400a8e350bbe39b2692ce511d023a1c93f93709a9314dc6098c3b1f814c866a88e9310d643a48fc932122fa47bc6a88e9310d643a47c78705085a35246928fc91dfa41ac7cc92d719e24ed46098261243a2ea474b8c8318fe41ac749886b23f234849d88de320ba) (q (ReplayFast.packedGroup 6 0x47dc0b3832d23192d6e59c8eb123ee22641218eaf16b63b2a970c7cd25c143f675891f721fa47dc7628bf7185630947ca92352496090c76550fd9d5e108c58ed2dd1d9536f67618ba91d2e34448158eb8993b3b0c5d48e971a2233146608c2f185a32746f88dbd1d264f1c58f8e5f19c22c7496a90fd1d8a43a46178dbd1d264f1c58f8c2d1cbe33d47968bf7198e09f482d8c5d095e480c3c48e771c6a0cf400a8ebb1d8a321c8ab4ebb9d764312901cec521d2416c6178dbd1d264f1c58f8c2d1cbe2fb467a50fd9d7240ae6b591f7079e33146608d75065a40bc7f98bd91c1e382c5e983df2379317676290e918e6416c6178dbd1d264f1c58f8c2d1cbe33d413e8c5d23c21e247198cb72055416e79682b322ad31767618c2f1b7a3a4c9e38b1f185a397c6708c251d8a2fdc615924b1a66331466090e917523a5c58e92d51ada33d413e8c9d1be23cb48fb826110d22fb43379157079a3bcc73b8e35076a0cf400a8c5d1ba620c47fe905b1b9e11ec87e502b963a30bc6de8e93278e2c7c6168e5f19ea1c448158ddf24052d9661793c7163e30b472f8ce11be247dc1308ec517ee194c6158c250a421bfc8aa924b1a6635a47ff8f6716c92c768748c2f1b7a3a4c9e38b1f185a397c6708c9d23ee2c7491b8b8907be4ac490e8d5325652c7676290e91e5a455c6178dbd1d264f1c58f8c2d1cbe33d46888711163a1b9c9248eb8963b2ec48748dbd1d26327490ecc2f278e2c7c6168e5f19c22d048fb8ec517ee3cdc6158c25243a30bc9e38b1f185a397c6708df123ee0bac7628bf70ca630ac6128b41242a492c1a4815522aa4144765521da42a395437f924aa42b34cc846524990d211fc13e92491cee38d419e801518b948de7618ec51e5a455c23f8c73185e3a4c9e38b1f185a397c6708cf517523a5c8fb8f371a2248dc61793c7163e30b472f8ce116822ed41ef8ce8a46f3ae413e8db511ca45e47798e771c6a04b419e8015246e48547618ec51e5a455c23f8e0117523a5c3ce8155243948567ab92151afa4ac290acc2f278e2c7c6168e5f19ea33846f891f701f23cdc7ab8ecb1caa3aec6f48fea9d7721a462ecc731f82317475d523784fa31cc4728db522f239dc19e8ef3025a11fc70085210dfe48766398c2b184a1c4465b8fb517e2410a6decec31e2e190c64e8ec521d22ea474b8bf70ca633146608c2f185a36f489480d50e2232dc901921d22aa48dc3ce921525a948de8748ec50ca648748aa8711185a2fdc6178dbd2252035465b9203217a182c78b86431d6232748fb8ecb1bbe31cc5da92371bf206847da521d9d8630b47628bf7185e36f489480d50e2232dc9018cf51c7642f4305907318e63c5c3218eb1193a37c45d48e97198a330490e8ec323ea32dc7628f170c863ac46f890e917523a5c7968bf7198e30ac6128e0117923ed47e18e0317e24a0c9298b1d1d9602042508c96a43b4b548f692151d96374c58e52159bbe32740b892151d5d2c768fa91f7143633146608c2b184a147499c8d0f1c16395c707926922bd39d628e8eca9b7b1c445668ec51e2e190c7588eab193a37c48748f2d23ee0bac07c86531b7a455465b8e7517920f7c8288ecb0c2a270c7578eb708e62c74676826f1fd141461ef8d3b0a3a35f47924e759d862b345d48e9723ee0bac6628cc125aa334c7658ec3198a330476290e917523a5c96a8cb7159a3cb48fb8d7507be4ac48ab902b1bf20bdc325832b240639d47e24bc99d8a2f226decf170c8636f45668eb1193a47dc3ce92351d9536f67618cc519822ea474b92d5159a3c5c3218eb11d5632746f891f7079e0bac0e592831ace36f42b084231d6e3b2c69d8d7700223c9424c8e0b1c1e06d48284dbd959a3abc2d4902aa0a31be47f84bc988fe455a85bc6431e2e3a4c8fb8a971d8a2fdc7448d11185630947018bf11eba4f049be4c9d8e223b0c64e8ec521d22ea474b8f2d23ee3cdc6628cc122ae2ed485b8df90ff611fc5e492d4a16f43a47628f2d22ae128485b90e91d8a3cb48ab8c7320a232dc7e150b7996e2eac6398c9d1f86182c85b8e331b7a480a5e4cd75237a486c5848bc89c43192c43490171c423f02828cec517ee30bc616833d12fa444c76c905097933b2c72a51e19b6645d2669cd3b0022334a8f6d1f7198a33044f1934726213c367ca8e5499a735dc4a58cd2a0a3192c9bcc32b202d327664e9379182641446428c8318fe1c4465b902b1bbe3a6c786888ea0573b0c6628cc117523a5c96a8d7523ee40ac6fc92b0a0573b0c65b871118e633146608ec521d22ea474b92d51e5a455c8158c731aea3b148748f2d22ae47dc688833d1cee48549588eaf065a190c78b8eb911ca09f4736502b89423f0a64ecec31d8a43a4796915717523a5c6418c7f185630947008dc308fe31cc3888cb7193a32dc3888c7308fe30ac612896509fe04cc738910f22823ed481582db11a236dc8214c9da04a36746c4928117e2234464e8e711d75327609690429a33346464e90089a3b3e5492553799d863b148748f2d22ae41445d48e9717ee33146608c8318fe30bc61690bd19ea35fc30585b31c7625949e38e9b1d26377c78b86431d5e485496a8dc3204a3674815c47f18e61c4465b9379205548568fb8d7511024ac290dc1db25612c7693e80b7046a38bc58e4b65812249ca5f6cc6504fa) (ReplayFast.packedGroup 6 0x1fec824901702fa492a5add2831ba631765cc8f089eaf3b0c64e8ba91d2e33146608f571d7631741ef8b5a98bb47d475d8c9d1d8a43a479691f702ce2fdc6178c2d185630945668ce123da42f471d8b9714d20d3c2d993c71d263c5c3218c5d23ea30b46178ce11c764f1c7498f170c863b1464e91ed172e43a48fb81670f6a194c6158c25279630b46178ce11c762b346db90e9193a47b491992531d8a2fdc85e85b30c1641cc7968cc7179240247b48dc1192e328465b816518ce3f0a9e5ceaf0dce4f2c8c691551ac627ec9414c5da59e36146b49253231a455c6fc86e71ed23abc6528165202d3d5e96a8f5723da2e5c62e4f57a3ee31745c592369b7b0a6c8c052379aea0cb41ef91bca16f3a6c76552c99b6e320c63f8d8925923b425adcec316b6380476290e917523a5c329837f11a2455485b8eb1168232748fb8c2b184a423492492c709fe443c8014c8796824acc6a9921a96b7327476290e91e5a3cdc5ad8f8b1672321c91b8db71b7a37e49168e551eae455a6ded2371b6e2d6c6438c9d1f162ce45cb8c2f163630b472f8cf521d23cb48fb81671e6e320c63f8dbd2346352c6ae8d631baa42346ef81fb228236dc8748f2d1a223a1c0be8fc91d8a2fdc6638c8318fe2d927e4cecb1d6245f43218e650e3a3f2400391071d3a408c6ca829b19f53f267628b1d22ad450672a8ecb1b863a6c099914117924022916cdf923ee492480485b31c4a4b1c5d8908ca58f320c63f8d3d1a7640947655249a3ee370c7658d3b03f6423291bcb5b246e32747c58b3923ee35a48248bb11b7948de6438c9d1f162ce48fb8ec517ee331c6418c7f185630949258e931e2e190c7588eaf246e2ce48fb92491a962ec48465249a3ea37e46128ec517ee30ac9258e93167247dc54b87b5190631fc5d8908d1a7a34dc69d8d071d96457c6e18ed127ae04cc94191411b62402291bcdbd1aae352c8468ddf03f63b2c5b2cdc31d3604cc8a090091a321d4464b4c87993a3e2c59c91f70dce36f46a5877d21192d6e8fa90e923ee30ac61293c71d263c5c3218eb116b647d49e38e93185630946438f170c863ac48748f2d23ee34cc5b28b8917222e54846928300222f2465b81651b6243c47654c87990e4b3a5adceaf16b63b2c91b8dc31d8a3cb46418c7f1b6e36248128133228234648ab52379f2a4b3a643d0e91e5a3b145e48f5722ad40ae6e08cb325013d5e0b28cb71d8a2fdc6178c2d26f2415c6508ca31ed21e1c7638d7f02fa405a9bccec517ee30bc616833d12fa444c76c817d26f12d966b491f702ce46345d88b412429494e8fa93c71d262e5c76291f7152e194c6158c251c060dfc468928322aa494c8c85233985a30bc6708e3b278e3a4c6ae8d631a3e4a0c7628c2d185e2fdc56690bd0b6641cc8748f2d198e2f249194b1d90e219ec7b4523386fe40247b48dc110e2325a75dcec317523a5c6628cc11d764b549198b1d23ea352c64e90e923ee1ed47628653185630946b48b651d263c5c3218eb11eae4b3c1a481550dfe45547658eaf16b647b45cb93ca9eaf3ac464e91f7185e30b458f8e5f1f16338459c908d03f63b2c30a877d1d5d2d9664e90e923ee3b145fb8f37185e30b46158c25278e2d949258b1f1cbe3e2c0aa8ce116723d5c8464b1d9d86385c6628cc117523a5c75d92d51a223ae474c8f170c8630bc9e38b1f185a397c6708ec51d6247dc5fb8c2b184a4f249258b1d185e4f1c58f8c2d1cbe338496e91f6963b3b2c30a8f951d5d4f2661793c7163e30b472f8ce11d6247dc0aa92351d952d6e91a91f6a4673b0c6628cc117523a5c75d92d524662d6c8fa8c9d279247b46de93c71d263c5c3218eb123ee30ac61292351d9618540aa8eaf1f2a4b3a5adcec31c2e48cc6628cc11d8a43a45d48e971d764b546f88c9d23ee03e43298d11185e30b475c8e991e2e4f1c3218b1f1cbe3e2c7588ce121fa45544ea8b5b1d5e185458e53c9a3ee059c5cb918c9b7b47dc0b38f8b172e46325adc5a91fd548ce70b92331d8633146608ec521d22ea474b8ebb25aa194c5ad91550a421b9c75786431e2e3a4c6de52339d3236f25adcec31c2e47d46628cc117523a5c75d92d5193a47dc1308c2b184a2d6c6de8ec31c2e33146608ba91d2e3aec96a91f7185e30b47498e991e2e190c7588eab17621b9c75786150dfe1cb47658eb7246647d48fb8261185630949e492cf1a6a4ea2919cb1f1cbe338459c923296b73e2c9e38e931d323c5c3218eb11d5647b43738eaf0c2a1bfc3968ecb259e3adc69d93b7275147b67cc8c2f185a2b3490ed1d919c136f67618c2f278e2c7c6168e5f19c233146608ec521d22ea474b8ebb25aa47dc5fb8d11185630946de8bb10dce48726deceb91e2e190c75892351d9618540aa8d1d9a3a3aba75dce17193a3e646178c2d1d76385c6f88c9d21d247dc1758ec517ee194c6158c251b7a3c5c3218eb123da352c6b58d6d1d32492c9e38f8b16722d6c8aa8cd31d9626149598eaea3db385c6f88dbd1e2e190c8f68ec31be22ea48158e96a3db3a646ba8ec3193a4f1c7c58b391d8a3ac47558df121d22ea474b91f7079e0bac5fb8653198a33046158c2521fa4554669934723da3b2c705902f1fe2383c5d886f920923adc0c8924a9d772b346708e3b23b24f1c74c8b9718b9480e6628cc113c62b849884c5d9ad6))) (q (ReplayFast.packedGroup 6 0x33d476290e917523a5c8fb87b517ee3cdc8358cc51982320c63f8c2b184a3f447f092351c72340c767905b071a14247318ced1dce1e2472a8e251f2a4acc74d924b1aa6352c96e91ed25a946a664e8c5d0c863c5c74993c71f1630bc58f8c2d1cbe338459c8ec523ee2fdc6158c252352492c1ef9048a35348cc6348c2f18ba190c78b8e93278e2c7c6168e5f19ea3b148748f2d0cde4b0473b833d23524eec8ab51a9a4663b1482d90e8a86b48cc6348c2f18ba190c78b8e93278e2c7c6168e5f19ea3b148748f2d286a059433791a922ad50d64d28ec517ee31743218f171d264f1c6178b1f185a397c9198c6919ea2aa478787891cee38cc19e9434a3db320c63f8d891b8605548124c5d9d86327462e91ed16822ea474b91f7198a330492492d524063b0c8fa8cc519823b148748ba91d2e492496a8eb123ee327462e91ed246a3b2c7c58eab04c2194c6158c251f32108c4c2865d22aa4b3c75b93b71a664eaa7ccd1f5246630bc7cc8c2d193a31748f68b1b1f4a33d475891f7246a3b2c5a08f8b190631fc6158c2518a6327462e83df23d9314e8468d33259e36cc62992331d8a2fdc6638c611eb1314e4b282f71d35480e75785a92566354c97452dd9d863b145d48e9723ee0f3c3298df10486455490192dca49347d475891f7193a31748f692351d962d046178f99185a2c6c7d28cf51f1648cc6158c252492314c8fa8db51682363c8fb8c8318fe30b46158c251f2a4acc9678d3d1a8a26c40aa8da32049314e7578c53129e18542a68db5190631fc6c492c91da2300c8bb896498a74b3c69983df211945de77991769b47259427f8ef31d3a408c601871d258240446298da2a5bb22048174c5d9ba63b14874865318ba45544ea8b3d25ba47dc3da8fe0a1fb32dc82952dd9d8643a4762865318ba455496e8e931d6248cc6c78ba91d2e2e445cc928320b632dc63a8dad21fa2c1c4be8f0902ca0e340c18eaf19da41f47a08b99250647dc6628cc117e21b1c6e98c929e8346040d790529e1348cc6d690fd12fa3b14874905b1e5a3f0c250915698bb4b7474992331d8a43a462e8f0917222e64941905b196e22c46d68fb521fa25f2784cec318ba374c96e8e9324662ea474b91f7152e33146608f09246631b462e8dd31b5a43f44be8f411e3e3aba784d2831e1236d487e82592792320463f8a910a42413a9e4cf411d5d500e65b94029e830aa48fb87b5167a3f8287ecec521d248cc82d8c6d17ee30bc6168e351cc644a262ecec31ba64b747498ba91d2e47dc54b8cc519822ad44688c5d25054b766e98ec3184a3b145fb8c2b25ba37c48748653185e4f1c58f8c2d1cbe338487e915513aa3d049258b391d623aac5d48e9723ee286c3da8cc519824f2491a8fe11fa24b547658e392406064468190011d6e13247674f41985e4f1c58f8c2d1cbe33848fb8ec517ee30ac61293db26b249ca96ecec521d248cc82d8c6d185e4f1c58f8c2d1cbe338467a91f717ee30ac61292dd185e4f1c58f8c2d1cbe338475891f7190631fc3c48e251e82115c74d92351d953d068748ec50ca63d0473b833d0f123b148748cb72466416c6368c2f278e2c7c6168e5f19c23ac48fb8bf711623f0c91a8ecb094240827a0d15513aa39dc19e849f0f1232dc919905b18da30bc9e38b1f185a397c6708cf51d6247dc3da8bf7198e30ac6128f411f863abc8f78fd1246a340c7658ecf204214240738ceca5bb398c96e8db30a9a347296ecec521d248cc82d8c6d185e4f1c58f8c2d1cbe338459c8cf51d6247dc5fb8c2b184a4784736924b180e3e5482492dd1d5e377c7658165261d48ce70b8ec3198a33048748ba91d2e48cc96a8d111eae3ae478b86431d6230bc74c93c7163e30b472f8ce1193a3e2c59c8ebb1e5a2f2491693cb17222e649418cb71b622fc49249280a797385c7ab8e99278e3b146888eb91e2e190c64e8f8b21d2194c9e58e171d8648b48748f2d198a33045d48e9724664b546888f571d723c5c3218eb1179230bc74c93c7163e30b472f8ce1193a3e2c59c8cf51d7649245ad937923ee1fa41528e251db24b1c9de8ef0a6f34de47628c85190204dc82680e722ad4de60948ceca7973abc9e58b5b26f223848aa522d9c2e3d5c74c93c7193a3e2c6f48b5b1c2e3b0c6628cc117523a5c91992d5185e3d5c74c93c7163e30b472f8ce1193a3e2c59c8d111d723c5c3218eb11d7647dc5cc928302ca36c45f88eaf256648b46a9921a96b730bc9e38b1f185a397c6708b3923ee1ed46e98fe09f4f22c48aa50b79ada26d497f53cb9c2e30bc7ab8e99278e2c7c6168e5f0b5233829bccc2f278e2c7c6168e5f19c22ce48fb8a970f6a3b145fb8c2b184a4124846924b1a9634dc6818ecf27ae27ec94152339eae344475c8f170c8647dc6ba923302ca385c76290e91e5a455c6178f571d324f1c58f8c2d1cbe33846888eb91e2e190c7588c9d1f163aec6418c7f26f2035476c8ef72796377c0fd90b6a6f3385c7618ec521d23cb48ab8c2f1eae3a649e38b1f185a397c7008ce1193a3e2c59c8d111d723c5c3218eb11d762ea474b91f705d62a5c5fb8653198a33046158c2507be1fec824924b26f23e9c17b8ecb19a645544fd8b5a9f4f32dc7d38c5509423f0a919ceaf1102486a9e5cc2f278e2c7c6168e5f19ea0cac6708b3923ee3b145fb8c2b184a) (q (ReplayFast.packedGroup 6 0x19dc7cf88a713262e546b1902b159a3ac43218f171d263b0496c8b1f264a4e1c7ba931322aa374c83c9191230e3c1c7978f7b176635e423f8f37249631fc87492b520564b649218acd270e059c6758ba923be33049e9842d1d563ac43218f171d263c2c7ba932523ee4c4c8aa8e971f3e229c6e990791e0e358c5ca91911ef6264c7978bb31af23b0423f8f372496461c8a7867721c62d346989371232d31fe8768b751f2632dc4588df124653cde0b38ceb23be33049e9842d1d563c2c8908f371caa1b9c0ed91bea6274ad481592d91eea2b349c3816719d62ea48ef8cc127a610b47558eb10c863c5c7498d63172a3a5c78593c126254b6695a90e902ce33ac5d491df19824f4c2168eab1d62190c78b8e931ac62e548fb8e971e164b6495a8e1902ce33ac5d48cc11d823c2c8ef93d3085a3aac75886431e2e3a4c8b5902b159a358c5ca8e97229e265c7cf88a70af631fc5a68ecf253e16cc7df8bcf1a2e3ce451b90cb20b63dec7ad91891aea0cb45f090129f7f4ad40b38ceb1e1640ac5668e191752477c66093d3085a3aac75886431e2e3a4c63f8b4d1d9e4a7c8b58e971e0e14447df8a3712fe432a7dfc167198233ac7608d63172a2ea474b8f9f114e46448c38e031ef6376c53e85f11f7d4b668aa92d92625416e1468dbf1b6e0d2468c4c7fa56a059c6758f0b20562b345d48e971f3e229c92c8c23184244a44be8dd320f23d947834c83a56a33ac8ef8cc127a610b47558f0b26fe3d2a7bacc29184e3dd2660cba91d2e32fc6618f38998b478c58f502b97522c645ca8b7f02ce3e7c8ef89931ade46e45a090a9176e3cbc6b18b951f3e229c6e98d169e6f2a4466b505d9a6e435a8abccbd1e0e3a5a5ddcd6b01363d9a6f2c33f2499303e3fd854d11ca31b478f91c59c9639b26a1c09125d52f0e5e1934719d64f4a9c2cba1174e15525e3cd1526232f0c5e393109e6b128456c912ca4db37c44a58ef105ee3b2a973c64b25cd38ce65a818d18e23ed28e6cdbf0f0e32d46dd87fb2012402c37f8ca110e2363482b907f046a306c8e650b9a17238cc657888ea7cb259417993e49e5b3cb4646926d1752338c8ff93d29a73206469c8f249bfb0e340739056a73b3da480484f31b3a4e7295bcb5316b24ada913cc63191a12848638cb5031a414a9fcc9b1163e4fe2978cd4d25e12f065e08bc3244d39666e88d351cb13eb66e68dfd1f5946565cc8b3d23294b7e633838d25bd48f65cc85db24794ba66ba81db25d14b8659d92e0a7472d0c69893a2a58736cc63592c2a6033cd49804b5d96ba47e49c250119a8640428d7cd43235d47565a491d4977b2ef48e251bb977a46ea8e5cb49239537ae60e92b51bd5470660d91c0995f32bc6078de4a2e32e945dd91709d833cb47609156a3ef3b04329521f947e3e4a97acf1725e938866328e209e8737447a14eef9bae3bba991c7d726454abe63092aea78731c49e1540198c250029adcc7126b53aa60398ea8a777319c9dd521998d64862935cb3d24d54d8e10c9362a6b317449ac4eff9bae3bfa727cc6d1c9d4b8669c92e0a86b193ca1a4f0f98c23c3a898cc6922613ca66d48f289e3f31b478f532b88aa4caa943cc61250d48c66d592309c8731ac7214d7b893235ea643c6e7190d39e673c8768a0932ce48244bf7a43e2fda95dc7d72575476e8fb91daa4c72e5493151e798d2479a926d05d249947de8fb8b1ea4873d2c92153879e964e1a66bd2b50dfe217c6618cd718ae32cc16990550c1625f48628ead1e6d335e95a8db70dfe217c661923319ae3d4c633902a9e6f17c47b44cd790be08d40f2905719ae3da2919c85f14fa17c482b8e731ed13cce373921a9ee331146238f709d33418c74c9162a3531f3484d4c899912408a7aacf551c313a2660c8c1b19f5397e62e865319ce384c6468ec0985b30bc71b8f171d7130be5a68f171d723d129e3c42d1efd46166fe91849e5b3cb4874d2b521d132762ef91e098570c0c14081811856432a8fbd0cb169e2d54615d1651d33307c8af4ec3983e4592952cc611b4e4a928f0caa523c14e966a093a49a4732dc7da91ab02ca348a95bd15f1cad4aae747885f0fae4b3291bcbb5246d4c8e6df8cb5250134566128ba91a2a339c646932325554f4e61292aaa3eb47d49e953e7984a4f9a923d1f5248d3d467a892b699cb30945ac830319c94b3e8fa92cea52f30943828ce5252e45528efd1df1d8543367a890cc986330946185077984a41da87fcc2521fd457e8fa915e9c2f385c74c4cc9984a3322843cc25210d422e612908aa11330948445103984a440a863cc25218d41ee612907aa2c73d448b150bf984a42fa62ecc251a2945967a891649d2f3a5c76152b396824aca762cd63172a463296cc2810606478a917c18d1e712fc67618bf11d2d39e673c818d013a48ba855cb45169242aa612cc251ba64b627dbcb091f6d30966128ec517ee31743218f171d2630ac8fb8c9d278e3e2c6178b1f185a397c6708e8923523d749df8b9916721ed47f08f331a962c048464f33993a31743218f171d264f1c7c58e8923523d745cc8c2b184a3b145fb93bf185e2c7c6168e5f19c22ce48fb8a970f6a4f5c799543597322ce43da904916023f828d4cdd31d8646a46178c5d0c863c5c74993c7163e30b472f8ce1193a3e2c6f48457286a48cc6d68c691672) (ReplayFast.packedGroup 6 0x476470a4bdd99ce384462e540f984e308474ace951ea93e1695a8efd269a4c92867cf391d2d45be95a88b1196e32fc4df84cb236239c489d8fb5193645ba617ceb9185e45a46148c271c3250b27cfd1e3270e340c767902b9852309ca1651b990b22c047f14bc5978a2efc65f8e12a4e72b348f18f75270e49ca854d1b9215147ce95a90e91ba6059c6758ba91d2e47cc5e78f391976477c66093d3085a3aac75886431e2e40ac8fb8f0b1f3e229c4c990cf1f0a380ca078f7b17ba45546df84cb1e3622c48e18cf70c1643727c2d2b521d2433c6e9816719d62ea474b91f3179e3ce465d91df19824f4c2168eab1d62190c81591f719063c2c7cf88a70af6058c4c98d6f1f0a43a48678dd323e6059c6608ceb23ee3e7c45391171f4e45549e28d571a963e6c95a816719d62ea474b8bcf1e721f5c6df8cbb19823c2c5c890a30ca24aec8da860b0b662eac829900b194244aa851cb911712059c5d48e97179e3ce43eb8dbf1f3e21947da93230c1637c48e18df324d2428c7974f9ba31e138c7978b431f354f1695a90e902ce330467591f71f4e45545d48e9723e62f3c79c87d71b7e433c6e98cbb23be4f4c2168eab1d62190c78b902b1e163e7c43288a72322464c5c884e317c63cbc9d18a731e6e3fdc7f18df11bd24a027c2cf5b1ace3e149e29193170a2e245c88b9909c617a45f18f2f239641745a7886521ca438486f90db274629cc8518ff71fc634dc3a685650bde43ac7eb8b471b9e12fa7ebcfd7166a372c3ff4fd79fae37542754fd7a3363f5a82ed155099626fc4588fb50c1634048e18acd1ab241729e2d0e9219e374c0b38ceb17523a5c8f98bcf1e7232ec66091f7229e265c7cf88a723be445c4c98d671f0a464c5c48b9109c62f8479790131f5e356484f8df314e645544df88b123864f12680cf17067a182c73b8d011d0e3ae49528e649f3729cc84f4fa7a56a059c6758ba91d2e47cc5e78f390fae433c6e98cbb23be33049e9842d1d563ac43218f1720563c2c7cf88a709963c6c45892bb1aca182c8c890dd97223ed2867cdd302ce2ea474b91f3229e265c7cf88a70af637e471d8f7b1eb6359c8c98be11aea404a78dcf371b7e32ec14684cb257e1e2447185b3201640241a488d3219245a475c9287254a3c6a990ce191f1538ee6608ceb08fe3b02890cc6720a53cbe95a816719d6477c66093d3085a3aac75886431e2e3a4c6418993198a43b28f9d0e923e6059c6758ba923be264c7978e9722ae33049e9842d23ee320c7cf857b224235bc8dc8bb71c7641ac99092b521d238ec83591f302ce33ac5d491df13263cbc7858cc127a610b47558eb10c863c5c749916b23ee058c86790dd1f4e37c47cd8d7b281e2f448aa85210f3a39547bf8a0f178234e469d91da9af74ad4874816719d62ea48ef89931e5e38ec8358fa71f3637c48f98cc127a610b47558eb10c863c5c74991f71e163e7c43291211af63dfc3ce86151386455472a8e0908e61bf47fc8fe509920a0490553219ef63d6c9908d671ae63dfc85a92ad22aa37cc42c809317664c4c2b291bea62743a40b38ceb23be33049e9842d20d63dfc8fb915517664c4c755914f132e015c72a903d132a0bdc6f786df2412404c4be8df902ce2ea474b8f9f1a8242a45c88cb725ee3ed25d9d31302ce33ac8ef8cc127a610b47558ba91d2e453c4cb8f9f205e3b046fc88811a823954854816505ee32dc97b8b911f6a25f45a4ced92412141480a531382ce33ac8ef8cc127a610b4755914f132e37c4211902f110239527cdd0e902ce330467591f723be4f4c2168ba91d2e44841a4815522aa3dfc76b8d7aa3772b347ba938724993e9e874816719d62ea48ef89931e5e3a5c7838cc123ee32dc6bc8ec1216a3e9c96c4b459ce6414a79bcdb71b6a394e8648eb922d138ee95a816719d62ea48ef89931e5e2edc7cf8c83237247cc8158f0b1ade2c9c7308efd269a4fac7c493251c76318469f8b4119ea42a43378b991ca63e2c3c48237067e42fa8f9c1671752477c4c98f2f23e635e40b38ba923be264c7978f9f1e6e34c43468b4321453cde87492b502ce33ac7cf88a71aca2ea474b91df13263cbc7838cc123ee320c9e9842d1e16058c6b790b522aa3cdc8c39193170a3dec5a290ed237634d46998acd1f3641ac7bf879d262546ee0b18b45229e19dc86b901f237533166758f0b198947ce95a8167190633ac8ef8cc127a610b47558f0b229e250c51b909723e62c7a5a2cb451692435a662cb5519893cde6b781631aca3cdc5d981671906477c88b89931a82435c5a290ed16ea2c8c8748167198233ac8fb8ba923be264c79790b522aa3a5c783914f0cee4a247bd8c7f1be24cca63fc16719d622c465b8cc125b23b02944d2b521d2059c6758ba916c63c2c58b8acd1f3641ac4c98e97198247dc8ef8f2f216a4554783902b27a610b48a78677224235ec7bf8f93256a37c46758ba91e162c5c5668f9b20d6477c66093d3085a3aac75886431d2e15ec97b88b10b9a4c4c7ad845d041a39547048231209e18ac73892891e3e30b2591c67316453cde0b38c8323be453c4c98b49237608648764bb39a7e34cc86b50b5976e059c5d48e9722423b5c37e90b4a62722c465b8cc119d63b0496cc47f246540ae95a90e902ce330467591f71906477c9e9842d1d562ea474b8f0b229e)))) (q (q (ReplayFast.packedGroup 6 0x3a6e60a8acd246a3aac7588be922d236e450d80f904c23fec7c9885921923a6c5d98f831eba41ac72a8f891efe3c647f48feb1b1e19bca008db3136237846fc92c124ca1e241e68ef31cee4f9c85d8e9111b224440158edd147a431466c908497771bec7c14ef5a1922ecc7c18f5d20d639547c4866f1b6626c477a4bb3983e344a74dcbe922d2432460f89651de6344c7ae92d31f1134160999026a61f10b47558be9159a45a469990c9261e11442168eab0cde36cc4d886fb1a0a3e0c3c48ef320d6395446c8f7f2732371c74d9000a61f349c37d917c9d37380c9db502199d63c2c7148b611d9a30548b48e19270e40848dd8b411752455c8e5842d1d563ac474b8dcd0e2221a41ef8e9b1a66044c9878d3307be2d045d49157239610b47558e970af62c3400a8bb3257638d47ad90131caa3bf472893a31a4e2eec86887f4a61f3f04973827d01ae34bc33b8359261e044c8e5842d1d5635a483c8f671f0628fc72a530f9f123d7476b8d651a3b138c8c953a399022fb2714cceb1e1645a470c91bb07be38dc5398d37168234bc6e990a0976749245d9502199d63c2c8b48e1923762d045d491571be6333422886bd249a38dc69b902119d63c2c8b48e19237634dc815846d1682472c2168eab17523a5c2bd814b1c5233ac78591691c3246ec69b8b41239610b432587c91a1243248a693a29c5339047d681ff249238ec7508f5b25be404c4f18e551dd23e0c7bf8f190502252c2f78e28a0433e2c87090a107be34ba601d1cb085a3aac7588ceb1e1636cc6d68c0299033304675919aa79334cc5a085a921a12dde5db8b769927060c7da4f4193f6360a70ecdad2516387494352c9996a4b2281ec4a1207938ce6e38cb502ca1af471990579ce246c286acd7321a9315e72a8d271dfa39425b8cfe516e23fe290bcba91d2e477c8ab921721b133168e5842d1d563ac43218f171d262d3c6625055a0aa315c82b50a399d63c2c8e5842d1d563ac43218f171d2645ac8514fa3a39610b45d48e970af635646e18dbf1efe382c24c90d4a5bb472c2168eab25ba39547af4b358f0e0d245d48e9720b62cd47b44f099b6a4a1a956cdb12515490e5ca9242a16715ec5d48e972026455c7058d73176e220457086fd1fb642ca809c88120264ab43d9501399d633048fb90131aea22043638bb503b6471c1c28fb2a02743a48098d7511023c245ec8d6d275622046ba8bd920263e8c85a4f0999d6472c2168eab1d623c2c22e93ab1eba45f49f58e8712fe29bc92650139aea22047008ba91d2e3dec6b3901317c22ed40ed91c70a62374c8c95177873e31b47da4c039eba4faa964ce77067a368a7d1cacd0b522d044408bb51f45368e1598c6d0942414a956cbb525593d663d98bd8a16b472c2168eab19d63c2c8be8f8f21692f668178bd91fe5331e5a085a921a14b766f18ceb239610b47558eb11e1643249f5916925ba3d72629cdc7127a470a9d5cceb239610b47558eb10c863c5c7498f0b13f62054449924aa55b35d40ed91c69f5f3ebc5b38bdf1fc545568be8d26a56b37443068d12a7fb4ad49fe537fa56a4dfa98ed2b526393e3e95a8f8ea2fb4ad48be538fa56a4e3aa03d2b5280d444695a9110a71b4ad49c64f5fa56a3d7a94fd2b5253d4a4695a9290a2274ad48895129a56a44a273fd2b51cfd43a68aa90e8a45748ac8744eb1a56a3ac2841d2b521053d4e95a8f52a18b4ad4862513ba56a44ea895d2b52255325e95a8c96a0e74ad48394d7fa56a35fa757d2b51d5d42f695a90bc9dfb4ad477e4f83a56a3e0a85ace87205642d2851d0a325594ede65d91c29f3339447438ecca187470486152038f923e2a924ccc119d61fec76051ed92963fc28a5c8a72296359c6ba902ea5bb4ad48e5842d1d563ac43218f171d72465c9214e9b9c32432419f8f8aa4cb31844d892649dcf09f41598e411c3f387c5f64fbf8a9a39b26a4c64b1a914ae65d492b91d2d465e95a91cb085a3aac75886431e2e3a1c75c8e510dce395477e50e3a56a33ac8e5842d1d563ac43218f171e16386488891691caa1b9c75c5243a3e6358c8c64c7f851a4afa79cd2b51c7633ac5d491cb085a3aac75886431e2e3a5c78590c91e6e1bfc66b93231e714a260b28ceb198239c49dd8ec0964740ac92652098e224eea645cd9119153d1e63182d325163d1c8294c8b8ef2322c6f7cc171836430a81ed2871c96414a989c16527752ece0ff8ea10a6e33ac66093bb1d8135266328d48a55b4ad46758f0b239610b47558eb10c863c5c749916b2496432c81550dba56a436a85acceb1e1645a49268e19270d2f0622a8f9e9af706e4760519b85663b0259ac5f11e712d1e95a8ceb1e16472c2168eab1d62190c78b8e9322d6418c7c58f1b281e3f5e61491d919e9410e05b9043028a3902875d2b519d63c2c5938e61222250b286dcc231842444a86fd2b51852309c88952b98fae4ae2917cba91d2e027491750e199d63c2c3e688571d9943968f98ec4a39733048e5505d9a6e0a04975536d8d824db28e5cceb23be4f4a9edd1691d9a386486493db1f1549064c9816323923e82617ceb922d2386461793871c6d476e8b590cb2192476c7ba9240970b341c851d0cb270d3e6e5a78b551f3d4f1695a917c9f4f1464249924ca45348a487450dda56a3ac278dcf8b1eaa491c70acbe917e6) (q (ReplayFast.packedGroup 6 0x2f7c7f8525f97523c2c6758ce324be48ac9a38e131a3a332c7478cbd1c1e46dc6dc8c43196e319c6238c152182156c037913906ae3a1c8fc8e1916c2365460f91f520ca2fdc50d8c491ba630cc934907f0136432c19f8da922fe3dba68ecba91e163a3c6758ce324be48ac9a38e13197a383c8db8451188e32dc6218c671b72305489c896505e63a1c8fc8e1916c236548fa8bf714362a5c793842d2362374c6e38deb24d237c4363894b1d3e3e0c6b38d1ca4d31ae493488c92001497e5d491b71b72310c65b8c67188e3054860860b1d0e47e489c906520c63c2c6718ceb02ce325496888b110a23d947da90871bf246c47d38a6f1b3e3854865925f1ada349c87fcb97231946de5d48f0b236e2ea47858ce31d0e38dc8329063249a2d8c6758bf721fe384c9a78e1519b6349c7478cbd1c1e47d465b8a1b1e4e10b475591f914e61f3497f89d52656432c7f28fe31f061b1c4278b6520d546de91592d117523a1c8329063249a2d8c7858ceb19c62fdc71b90ff1c264d3c70a91f5196e1ed48fc88b10996374c4bf91b7219641ac9978f83040e391a8face8723ea2ea47858e8720ca418c6718ceb23f2386465a8ba91e163a3c6758ce3268e384c65e8e0f196e3a1c832906318ce2fdc1e78a1b1b5a324c6d68c751886311c60a90c1256a035c92f4c93a49a38dc0cd814b14e6324c70a8df90f9a27547d792ea992732dc6388c75188e310c7858e79230200347388c93227132d66938cb516c2307c6ca8d1301ae026c70a89d526b132d68329063249a052c65a51f5a4562054449924ca5ff1f347858ceb04c235b469892fe9e9f1174817534f975241947858ce319d609848fc8e1922c2365428c922b1ba608dc8658d6d1a624bfa87fc68d265b35cc9965155a0c6385265accdb1c292fde5d48f0b19c634845fb8cb518e231cc8aa8f5d19fa336c70a4cb597522fdc793842d1d563c2c65a917d19c63a3c87f8cbd1c1e278c915881517e62fbc44989fb217e4d3c3bc8f4e996b2ea47858ce31d1e43fc65e8e0f13c648ac7438cb5102a224c9264cdb9ad63c2c6758167172e0cb48c64cb597522fdc7c1906b1d0e41947858ce31d1e43fc65e8e0f13c648ac65a8e0323f222c42658cdb1d8649348dbcf0b19d60984793842d23f2374c4bf8c3f219635b46988fff1be20c2c8278f7f18a61eb266dcba921fe3c2c6718e8f197a383c4f1922b099622c465a8dbb1c0633ac1e78f27085a47e46218c47182a44e488a8a6f23620cf48658d591b8e3ed46b68f7f1bf20c2c5ec50ff97522fdc7858ce31e4e10b47558e8f1886311c7098bbf15c2383c9158cb718ce43fc5d48c67196e3c2c6718e1315c248ac7478bbf1c1e380c5f98c4317de311c66d50ffa2fa3a1c16990ff1ec94b9678592e919d5336e63a8cdb2272224c40a907699b722c465b8bf317de304c60a889320ee42fc73885f30ef241644fd8cdb269e4b928aacf27085a3aac6388c6d22a943fe19e860b220a43fc6dc91a6a1ff3114623924d00ce30ec32b51a7982a430277dcefb19f6031c8d3534f9752367c785934f18ea2fcc6218c9517de311c85f90ff20f641dc3058cb71eca44e46648415236d3d3e5d48e031a42190c7858f171d2633ac8fc8bf317de072c6318f4f1ba6224c6ed9351249a42fc9678f1b19c63a1c92f8e671d7247d41de8dd71ac233ca8fad39323e94d465f98c9517de4a2c449907b1862332465d8dbf26a1415e82b90529b2b458460f8e369d874a0c74992591cae34848328f5d1cb5480e5668b1b23963c9c8468d332406385c93c827d1362457c7618f8aa407478c901920a9e5b3a5c8ff8f2d19ce31729e3cd8f18d241f2771d2971dc64f1a72fcba91cbd435e74b8b411a7e2c6454b857b1c162edc9fa536f98c24dba74bcba91d2d433e5d490cea5e32d0458b918314a60f7c8684bbd9ad234cc69f8b1b162e35bc8f98b951e02460c5298bbd25e2435a9fdcb3d27f550b659e89d51fc139866068c0b05112c9e5938e61222250b25b2cf19230a39527e4c9d51fa1450673b849f20354b4e969833f1de63b725b7cb6f2321473e8e79094a4a736dc0aa900896df2dbc8c4504d8fae217c8634c859f4a33d29decc3d23014b1e22893b69c4740247119026a6f32e5c4ea930c964745a470c938716452d6e35e93b69b7b318c6de532785364c9a9e5cc6922ea1c84803522d967a215c9fd4bc98be20c347b44d979b2e40d275dc2f71ca93d5e6558ec09a2334cc06d8091167e426a73fcc29184e39fa6bfcc29184e35fa842cc0d1812430266cc8ef1f693b765f28be720ed3bd66d68f4697672f747604d1b9a3634ec69a929c9a0b362c6c48d069d7f472c5d492e91e5a339c74b91ff18b934264588cb718c236d41088fb5067a39dc9438d08a43b2b346148c2724394c868b48fa726414c3e33d8d0997ba2ea474b8ec1197e330c5e353e99ab608649f44e9b9d3643a45f48acd22d229bc86483df20913a6e8f58c5d085a2fa45669169183e3d149a092351d3628c46848f7f209241ac5dd90c89d372b3459c91eb18ba2fa460f8f4510ae1ed49a089d516da2e447e88b7b1d362b3491a842d143632ec228930f211a377c8dc8d0910b2380c6e38d8b1ff63afc6f88d049d3714245b98dcb085a3a6c56691eb18ba10b47558eb117d245a45d98d331de92ece56683df2119) (ReplayFast.packedGroup 6 0x8646a992eb1d3135c65d4800d187e4dcc6e98d210c863c2c78b8ceb152e3c9c2168eab1ae241947438eb922fa47ec9be4d71975225949188c3f1a2200349b98f0b197a384c6b88dd31e4e10b47558ceb1a42310c6228c4717d2418c7c88ba91e16348432191fb1d16356c6b18b209f2345f47c18f5d1d0e349c8358f911d022dfc6ae8ebb17a242ac63382d3196e43bc8318dd31e1633ac0b391f91c322d349a292eb22c2432c69b8237243a1ea45cb918aa1df38dc6dc8c1f186a3a1486090ef1d22182c22d8e03196e319c82c92df0e1a45ea75dcdd319223c2c6758f27085a31246218bb726721bf47bf90b11b86354c9758e371b7230cc83f537397523244785920725593a2e5d48c911e1633ac54b919123262e445cc8ddb1c2a4aac1698cb70e223dc474590589a232ea47858cbd1c26374c6488ceb152e34843218c43188e36646ab8db51a2247ec9949191232641945c88b991bb6418c70a8cb71ee2304c9b94d11992236dc6d88d571b3e36746e98f0b19d60984793842d1d5647e470c8d2122fa3e0c7ae8e8720d63e4474090652196344471b8d95186e169472c8f931efe37c451f8ebb204d34467858ceb04c22d3c6988d1126e21ea261fcba92462374c6488f27085a3aac7858e8f19d647e464a8e0f210e30fc6ab8db11b6e36d45fb922b24de45f47439065219638fc6988d429c7f2ea46488c3f1b623c9c2168eab1e16374c9188e8f1c1e355c6da8c95210e36dc5fb922b24de45f47438357025a38dc60f8c3522fe40146328c911b6e36c4793842d1d563c2c67591f91c3234846228c4722fa3d747438e3f1d02365435c86d50b4a3f546e593af0ab60a22937cf0b19d62a5c690864320f249bc590ce651a4d2fde6e98bf71a42190c7858f1719d62a5c8318cfd20ca3d7483c8eb897ef32446df8bf317de0a345fb8519183e3c2c67581671e4e10b475591f91a422c8470a917d1eba3b0c6938f911efa3a049a98b9723164db43d44bf7a0ee30dc65d91b0987f2ea46488f0b192a421c6df8dbb1d1e383c9188dd30c56003467582610f6a47e46908c4917e6310c5f7907f1a7a30cc83b8c3d187e30e45fb90651c6e418c5a78b511dfe3d74740925f051a25fc28c93531b1a38543ce893d1676413c9b88de90f523f8471c8fd0a4bf3c2c9188c91001a32548438bf317de310c6dd8c491b7e41fc6199077187a30e469e8bf71c6e374c67592eb24553bfe6e98f0b19d62c84975922a9643374c7858ceb152e25fc28c8b211c2a2e6468b4bf797523c2c7478e0f1ba63c9c2168eab1a42190c7438e6517ee2ea47438bf317de3c2c6199077192a421c7478e0f1ba6324469086431e2e33ac54b8f27085a3aac449897f22fa363483c879d1dfe3ae25fbd22b22fa356c9374c398cb2318c8c0526f97523c2c6758a9723f617a48c95231856e32446248bf3188632545f78dab2462421c6dd8dbf20fe30cc83b8c3924dd48c6648873d246132465d48d210c863c2c6758a971e4e10b47558e8f189232446228ce317ee497c6e992cf22fa359c8c98ddb23ea48ac8aa93291d1a2ea478591f524564b44633925f1e4e10b475592cf22fa338c6b38dd319d62a5c5fb8cb7116239c47da8e511dfa348432193290bbe4ba472a4e8d9d1a0adc3a38e0f0bd239946d38efaa2ab2ea48fa922b1e1633ac54b8ce317ee374c92f8f27085a3aac967917d236e41947d39154a3eb2ea492f8f27085a3aac78592cf22fa338c6b38dd319d62a5c5fb8cb72326376c8db8c671a42190c78b8e931886311462393471c2636ec8fa8f29226a44e46098f1b18760a22794cba923ea497c69086431e162fdc6718f27085a3aac967917d1ace374c6758a9723263a3c9a38e13197a383c2f48e6509c637dc6ed8c4917e62fbc622812d056e41dc7948c39207233ec6d39329269d47d65d48f0b19d6338c92f8f27085a3aac967917d1ace374c54b8bf7268e384c7288efd20d60f3c8c98e8f197a383c5f091ed1efe371c69086430bd239942718dbb196e319c8fc8e191892310c6238b61186630d46ca91392652369c83f52cf97523c2c73c8c6719c634843218f171d2633ac0b391f917e62fbc65b92cf17523c2c73c8dd317ee338c6758a1b1d1e47e49a38e13197a383c8fa8d1d17523c2c6758ce3268e384c65b8dd324be394477e906b18ce3c9c2168eab23f237c404d86c7129639547bf8e692366459469e92ea9a3b347493492e51cae052c8af52e5975247d47858e8f19d6338c9a38e13197a383c6e98bf725ca34744ea91631c294b3e9158893102a072c4fd88b1186241dc9268f1b259e0cf48988d6d1f6a3ae46fc90fea3eb2ea47858e8f19d6338c9a38e13197a383c65b8e791ba6497c7288efd20d6319c5fb8a1b1e4e10b45b08c3301ae46cc7bf894b25ca49a44ea91f49edf36946de4e8d98ce3d947458f70a36736ec6218c471b8e1af48d991b5222a449c77b8aa91d1947b66bb91eca3eb3a6470a51b79ace2e648c84e6997520bdc35e8dc71e163a3c65e8e0f1b76497c5fb8ceb152e3c9c2168eab1a42190c6248c431df2362473c8e6922fa355c6d491930bd23992972cba91e1639e47478ceb19c64d1c7098cbd1c1e497c7288efd20d62fdc1e78a1b1e4e10b47558fe5200214745ef8f7f1eee37e49728e331ca934761e78a1b14e64bac7fb8d531a96))) (q (ReplayFast.packedGroup 6 0x2f94537897f1861448e5f98acd21ee472c2168eab1d62190c78b8e9309a211549058ecd187f4bf475c53b9a29a42a279ad24925ee45b44be9289198233ac2bd918d1d820cb41958f351eb648c42f89086a48317545808b411a7e320c0b193b924812eee0b29249159a2f9c5f28cb7198233ac8fb922f18e23ed47388bbb18fa2e5c61f8dd322452eee73b924918e2427c7288efd20d62eec60f91cb085a3aac75886431e2e330467591f71e1e3ae44498e2921d12eee6f18bbb17e649249178c71196e05947da823521f238bc4be8ed9067a38ac8828e770c162b346998be717ca472c2168eab1d62190c78b8cc11862305478792e71d7245a470c8f8b1e8a17448d58de70252344c60a8b41239610b49f890d11efe377c51890b89a2714245648fd0a3573c6409b82a10d2a411c82585d31de23f142728bfd147a15b47de8bab064e44b47a94bbb98e248bc6ee8cb717ce2f948e5842d1d562eec72a91ab249205946f38fb5067a182c11a8c311a26305461b90b8a3572fcc638922f239610b47558eb10c863c5c8358e551e3249240b28137235625f411a8ed91a263bc47e2888b0a9a394a5ddcbf3263a2eec7af5123a85a43a2876cbf322d231c49179181256a30f486493df1e892fe6236819b1479427e6938fbf8cde3efa689cbf3245e472c2168eab1d62190c78b8cc10d5e3d4c6078eb91a253ea6566937918fa3e2a742c303214f2d046628c8323be3b5c8538a390baa3a1469b8fa9213e02bc88c8bf89d0b3a1487686b909c63f8c891918ea14f3b5c6b78b411a7e320c9fa918f2322138c6a590a714e6427485091c9171d3a160ae812117f33f8c5f1918ea14f2d0469f8cc51906477c876909723ae429a899cf251fb73f6c3545289a4924a22591cbf31645479e2bd90b31eb5481e6348dad1b1e481c5f9866f18d23a448f38c691b5a36e46c787891de600348329133218e30549b251e7a3ce493c5fc8ae513d2508c7a95207879a493c57289e9240e36e46588cab182a3a12903cbf3077e41946108db921063b0489d9207210e36f46df8c3320224202899cdb9186630e2832c6c9251530e6779800d0f1236fc61c829b21852dd654b82611286464c5ba8ffc9c3f31ac70f92e69c7b2fcc6358db5129e38f48ba8c0b217a1e22623cd9922e941f66338d8f0bbe1c8483e8e6d0fe23f02622cbf30ba21b047664f619ba63d829f4cb9927d139be69d8b391cdd4de69bc8f8aa47311547c5516d98ce500a593cbf3164d33865f98acd1f164874a078f1b23b2308c6704bc197e6359c5cc91b716de2f028fccbf321b6437c78d93bf236d3c9e8008b6b1ff130fe4498c3e9e1732fc6618e0f1c1541de5f38be51b7241da690c373276d31fe94b8f2d18fe397a648ceb10c8535c665e8e12a6ef32dc3888fb497e72fcc9bb8d711ce23bcc6488d210c863c2c78b8ceb0f6a3c9c21691f9255645b491c8bf31ac62e547858c671ae244d46758a97188a311c8328d711ce23c2c64892ab25be4ddc8998be9187645ea832c2891bb6374c8c352399d7248e48328efd25be418c8358e151e322e6459e91e902523f825f9d37717e635c47388ef319223c2c67587b51e4e10b475591f91c3234848be8f831eba3a1c8358cfd20ca385459e92ab22da4b7c6938f19172e04a474c91611b2a3f843e686c1245625fc8655377982635c47388c911e163a3c63293771c262efc7078c4318b64aac38893e09887304c6328d711886311c65b91389ec72ea46b28d6f27ea42a47b18d550432475274bcd1b1d2d4c469888e96978f2f1c74b51579752455a955cba925553dee7bd8e9697e32ea45f8523fa47e3a5a8fdcba923f54b5696a8e96a5eb4bd474b52f7a5ee3a5a903cba9240d3b5e76b8e96a5a32ea49684e139752384a78acf151d2d382e7058e9697972ea45e54e8f97523a3a783cf071d2d32565d491d4a15b2ea485650af975242ba86ccba921b147f68fe8e969eb73d6c74b4ce39752338a8ffd1ff1d2d4dde6b88c43188e4dda5f9cd7117e6310c64a8bef188e31d4a099351029631bc85f907b0ef24dcc609937519914d466b88ef31922318c8b68d71226a31146239351187a30ec14453519752504c6e98c911e16481c6d88d210c863c5c7498ceb0f6a2fcc5f78f1b217e49343bc8eb926a22e5ca16922aa8272ea463a8d71226a44cc7858e8f1886311c61a80d718c644e4a098cbb25993a667858ceb0f6a2db27b8d1e51f0538b60488e2ca46336fc65d84cb236130fe40a90769ae335c4915800d187e4dcc9188dd31ee230fc6b8922b18ce374c6218c471d3236e461a8cb726d13dc66338c911a42190c7858f1719d62a5c793842d1d563a1c732917d1ab63d9419e8e77220a45b47b88eb91bb62e548c34e99975241947858cbd1c2633ac8fc8bf317de41dc71b897f268a432a6b8cc3f192235c46308e991c060b4c8b682111cee0cf465b90529d332ea47859231001a30fc9b98dd31d323a1c7458f8320d635c463089651a2232f47098c911e4e10b46248c43188e4cdc8fc8e19169a458461e8c3b17194cde71b8db9186630d483f8dc31efe225c99b8b9324b92e366308c91188a311c1698b8d22d93a2e5d4906520c63c2c65e8e131ba633ac8fd8e8b1a9a479274ccba91e1632f47098ceb152e3c9c2168eab1a42190c732917d1ab647ec745919323ca) (q (ReplayFast.packedGroup 6 0x36c41c2931b279223f4980510d97e649248e5842d1d563ac43218f1726c62c8c6338165196e3a1c728910d1eba48bc7da860b176a31d494489652146357c6178d6921d641ac6608ceb23ee15ec7a48d9b1b3a367c6d28db1210a39947ad9113065a35d460e90291aea2ed49179249196e472c2168e3323623dfc6f98d3516120c2c89950299c1640a46ba8d3509322c241858fdb1e7540a67bf82f727ca40a432e80b51be23824874880f16ee1ecc7f94f4997e6472c2168eab1d624d8c5918e871ca244347ae8bb5245e059492490a30c863c5c6af8c2f1ad2319c875906b1e4632dc2bd8f4923023c1c8678dd31cce38cc7bf8d7d16123d6469a8fb50c164c8c95f8df10e5a37cc7048f25160a01f488f8ffc9eb33d6c196830b238e3d62886cbf3239610b47558eb10c863c5c9b18b2325121e1c92490a31abe30bc6b48e8721be44348838e9322d6418c6628c83198233ac2bd8d6f23e62e547608bb5229a4c048d0832d24c6462c7ad8dd51cca4ae46d58b1d10e21cb480591ad1b2d357e5f99363239610b47558eb10c863c5c63390db1cee3a4c641857b1902357c84890b51ade3bd46da8f5b1ef6455c4ec8e6d1a822ed43908b4723f22cf45cc93f4a2af33046758ec09deb39dc6408cc119d64a1c7604d5fa6c6428c5918e87239610b47558eb10c8639dc64092a51cca357c72890eb196e15ec72a8ef51cee32046608ceb1e123b0277acf5b1dea15ec7ad8f7b1102404c22e91571c162edc6b9902f132e1ecc8a890d5040e21647f54ef5a0263d74783922f1de942466408e77198233ac6d692871d814d8e5f98e77239610b47558eb10c863c5c749916b26c642447628c6727462fcc8e5842d1d563ac47628c6726c638ac73b909f23be472c2168eab1d62190c78b8c3ea3bf45a470c8f8b23be32046d98e62a3bf3e2477e8e5523be4d847ae53a3a1924fac86591691dfa3ae472a93a31902398c7c58c0323bf2b345a08d3f1906477c6b791231732314439d87a715924f448e491191a963e8468b8bb721b13b168489363159a38ac7628d4b1a6e4b7484f936117e6375c8e5842d1d56438c8e5842d1d562e5c63e92431caa1b9c9ec8f2f2319490e63e8cc119d647dc77e8f831ca2465474390e914de38da871cf8b1f1e438c92152dd97e62b3469b8dd7239610b47558eb10c863c5c749916b2192432c9058d0722d23a1c96e8cc119d647dc06b93ab1f5243a296ed17d172a4b72762cbf321224d8c5668f231c56472c2168eab1d62190c78b8e9322d63b149b090cb1776472c2168eab21da3bf472a86e7198e058c89250ed97e64d3472893eb1f163a1c6d790ec9d8b2fcc5668ec51682472c2168eab1d623e0c7ae8f8f1caa4fac2d486e721a2058c84f9124a6c32f9c5f286fb0c1a30c2892cf8b172e46348d18d5d25e1427e38887c9213d42465f99363159a2d048e5842d1d56330467591f70af634cc5da83df21224494762936117e615ec56683df16824d8c6999091224a34bc5da832d1aea4742697cf5b1ad234bc33b8be717ca3c8c8e5842d1d56330467591f7198a320c8ef922f18e236c48c08dd3187a3ffc6188b6101ae205484b90e9147e3ea472a9110a6c33e0c8be8f8f1caa3a1c63393610dce2e5c8e88f8b1af23e9c705902121d144965f98acd1cee4d8c6998b4107be34bc33b9125198233ac7608f23220a472c2168eab1d62190c78b857b18ce46fc5f99363159a39dc8e5842d1d5643dc5fc8bf3159a43dc8e5842d1d563ac43218f1718ce39dc6998b4107be34bc4cb8677198233ac8fb8f4f1c76493c75c91691c323e2c7d38dd3270643a27a7cd650af63d6c7bd8d7511023d3a5fcce551dfa44447c593a31f1146fe8df922f17f236b46408e6297f33ae46938e5109422b6477e8bf91caa3d14a148d571b623d9c22e8f5aa853472c2168eab1d62190c8c08dd3285146fe8e5842d1d56319c56683df176a15ec7c1917d1caa349c640924f1eb635d444091be97772f9c5f2814b01ae30c29b1cbf302ca472c2168eab1d62190c78b93631c3245a46339249196e3a1c5668e2b177638a49a48d331cee3efc75c8ec522fa48bc7da897d1db208d46b4928912ca0bcc8888de316822f9c5f29105198233ac8fb8bab07be3d4c69784a115b219dc5fc8c31271e3d9c6f888151de243a41b982f71bd649ea8a6cd33168234fc64190a907be4532762cb411a7e320c6b791f3172a3b145d683df27714b9e60992e6a6c738ac5dd81651f16304c63992e6977b2ef45ca9362a6932fcc0b291cb085a3aac75886431e2e3a4c8b590cb1f16304c63992e69c532fcc5dd8165159a38ac73b91cb085a3aac75886431e2e3a4c6608ceb23ee05f471490e9213e3e2c70c91691d0e4bf49a48b6123c649048e5842d1d563ac43218f171d7215ec6b78ed725ea2e541818e852652455c86b52418df645f29a4cbf31cee472c2168eab1d62190c78b8e1922d24bf45668b4117ce2f94749857b186249643068d3714e63e3c76b92f505024d24994509f982631cc4348fc097772fcc5dd816524922b345a08d3f1cee472c2168eab1d62190c78b8c830af6319c84f8dd3159a2e5c63e8b411a7e330467591f719063f84a168b010baa43a49208f351a8e352c9dc509fa13e45f46b790f71732448c7df8eb922d23ce47ad8f7b236e2ed49fa4e2997ce) (ReplayFast.packedGroup 6 0x3fea8e9d0a51702474c86090e91dc632ec8fb8bd51c254bee8c393f71fb217548528b8125f53e667c4941d1f313de67c1860d0df64c72911cc1f1c6e394474352a797e64c94593934d25fa3bcc46c89b11b6644447c58b991ba6408477e92a7183e38dc7288e86a54f2fcc71d8efd164e4c746c390230e3a3a046ad92a7230d4af671d9187231e359c78a90e90732176c8fe4eeb9cf23ed2826d19b1f6940866608b391a6e426c42c908ca69b4c9477e83df23754c969928bf31dfa4d3278acce31e2a338c5e6902125a93c5678a8cbf23ed3bb65f98b5316b2478a927c2b318fa4f4c636924f1c023bb415988e518da375c5668b411d7e0f7c9018eaf1cda39dc19e9312a49f3cb4955924f0f123bcc73b904ca4db4b445489054a09b0cf4964908714fa4132776cdd7235f190c78b929997e63b347498eb923c63e2c4348c7d1dce2eca63eccbf19862f1a6a7c9d5159a2ce46a78c7d176a4e126a7d3ab19822fcc5668e031a9e4d1c669907f2352317472f9299199a332c8d78eed172e383c0c6926d25063bac9d590e1159a334c8d489d510ae49a435c92bd1be21d349118eb11d5e3aac765817d02ca0bdc7268eb712ca21fc7bc52239eba488c8678f889dd73b347438eb91ca245f497e8f5d1d961e247758eaea4db4eac5f990e1235e2e5c5cc8ccb199a32f465f8e03159a46a44ea818d0fae4a0c7968e9319a645ac85b920b241e4fac864885727a63d748b48e8f1d623ae47078ecb24d21ae495e8d051d5e059417b93e50bbe3b1c9364d4fa5d2330285bd2b91a6642da8d7cc7d198246bc56691a913aa2ce458d8b19211a353c5da93a5270a473a63ec3df159946be92489d5159a2ce45b651a999822ce45398d37235141fe71d8551236d433e8678db31362363c6c38c211b72236483f90230e3a46ba867cef325f9408666191f69f0b4ae46998d69208942be5f98c151b725004a034f0d9e1a33028d3ccb7234d47be8f78cc0989728f462586c49ee33a3c832cd711c1d413665b904d20a5337e5cf8cdea3a733040068b8123a6430465d9087179e41947b890aea16b32342508cb7216a414a74acbf31d29315e5f98c23184242f29c2ccd1270942d63eb885f210d50166608db51b1e3a8c91a8d3d280a3dfa983cdbf201546ee5f98cc1269a4fac8248f8aa29733045f98acd22d24324699908ca3cf0f3c66050e194363302640c6a519814eae1758cc09e0f20dc6604cd1896e3302809c0f9198138ee54b8cc0a1671c4c660522f82ce330295cc261198149263da8cc09aab305c60c9022992b32546aa52f78a6e4b9a9b1cc3d230133ae0e98ad914794c865f993209983330467591f70af632dc9b1833d18ce4bdc874924925723d6c91790b31c76404c7e18cd11e0d42ce8e5842d1d5642cc77e93ab1ca942ce9178cc119d642cc9b1833d1f1232049dd8ec0a45f2fcc2bd924925723d6c9178e03198233ac8fb92f721d2472c2168eab02ca1c448708bf30e2205942bd924925723d6c9178e03198233ac8fb92f721d2472c2168eab1d62190c78b8e9322d6418c77e8f5d1caa479c44086c70b52452c5668bc119c143869a68e511f163a1c87091bb1a7e4c1c92492b9198233ac8fb92f721d216a48f353079caa3e0c6b78d6717324c1c8c8524998ce492485a8cc119d647dc97b90e92166472c2168eab190238ec62b50b3998233ac8fb90b321d24bde45892f726c60cf465b8cc119d6319c82c84a11d8142ce9b1833d196e472c2168eab2166319c92490b51c76395477e8f851ca21c44743905920420b4c8674f8597e63e1477e91111ca23e2c7438c7c9c7738ec0ed91e6a16b319c9b1833d196e3304675905309423b0263ecb9721c231f2924d363067a32dc92481651f6931f663e942ca1672fcc2bd92b91eb648bc8e5842d1d564eac859857b25723d6c19690e4a16745f47c18f8f1d0e39548dd85a921654eae9b1833d198233ac924816527763b029b1cbf3239610b47558eb10c863c5c2bd8e7726c62c8c9d590b523e64bd45a38c2f172a428c95c8f5b065a4682851cbf3239610b47558eb10c863c5c9b18b47185e4eac85a90a316463304675857b278243946fc9197065a3b049448b351eb54f066608ceb23ee43a45f991cb085a3aac75886431e2e4d8c5918e770af64eac85a92f51d26436c86f93c1168e3b5c9948531185e428c875906b198233ac8729197065a3b049448f5b176a1e1c6db86ff1f463462983c531260e429c90b53078a6205746419306968f39dc8518cc119d632046d992871d814eae5f990a31ba2472c2168eab1d62190c78b93631646319c86d8e871e4639dc6608ceb23ee48bc6d793ab058e46046e990e9168e399c6af8bf3239610b47558eb10c863c5c749916b20c633146418b97285a1e9c63e911723164c026afcc2f19024a1c76050a397e6472c2168eab1d62190c78b93631646319c8758cc119d647dc2bd90a31abe30bc6b4910d1caa465c5d58bb503b636040b1914f238e19dc6a98d591af23d847058a3f22de43a26c0cbf3239610b47558eb126c62c8c7438e510c863c5c6af8c2f221a465c85190eb1caa43947ae922f198233ac76084a103b644246c08d6918ce436c86f8e2b196e3a4c8b5906323ee331464192a3231a37545cb8b4718261c447e090590396302c11a90e92226479c51f8fb31836))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0493ccacd22d626c458d908d1a9634cc69b927927ae482a66fcd6f1eba337a783c54d25c530366068c0b08b52c7e63e8bb31ce24c4e3fd93129a7332dc0b2930f1f6942c63738e16a3cf31f45d992310be22f1a8b9c2b322e543869078eed20923e2a786cf0d264946969178b3323492dd65ba8cc09ec34ae47b053e99c764fa2737ce6f19814de69249378978338ec5e051f99c7647e2793d0e11e4d49a6870926896e343845b851b79c7646da5b7ce3b16dd47b68f391ec9cff2fcc73f51cba39642c470180251e8e3d729fdd24927f535fe5f98d7ea7374e6c660532da65a3302716ce2d19812f668f38bd89f9349247e4542da49250b2616cbf318593d565f98f54a81f2fcca07516f97e645ba9edccc117e64f6a86fcbf321bd3cce7998cc0a7574eac69c50db97e6436a680cbf31a013e6e5f98f9a9f3f2fcc7cf4ecd97e63b32939cbf324e53cde5f98f36a37343848dc505da0ba33029d2d3a51981335e5f98cd6a3b72fcc8ed5339a672330290ad215198141469d5905099a74eac6694c87990e3302958d2b1198148de91b8cc09f6f3edc66052e9a5d23302970d2e119814ff65f993fca31748bc8c552cb97e64b2a90dd21b19814f5e71d924927ad50d6a1a8cc0a6834d04660537d9c764df29d0cbf32741342e9178d0aa8174384a055381a7024c92959d2b319814dc695c9370a32b49248ca53bf97e64efa9c6cbf3271949ae924926aa7b349249ec524b97e6492a824d0491981478e5f991e2a7534ae49d44c51a492314267bce3b19ed407e95c901e9d473a8c6604f959f2a330281fd249207d4a6e95c929aa53f2fcc94f4fb39c7641e2948cbf325214c36924930ca65338ec99451e5a3ca33029a3d34719814bae9758cc0a6574cac6604d0f9a1e3302942cbf325094a8e91792a2a6674ae49995359a6b233029a2d34519814cbe9978cc0a4c748bc931511397e6444a894cbf3225142368468cc0a46b48d466051bda37a330291ed23d1981424e8498cc0a137426c6604f7f9efe41aa68bce3b1a2d47765f991dc9e8b2fcc7a25013a0263eca902cb1f2409420e5f990829ea72fcc7a950c597e6431289dcbf3227544ae5f9912a992f2fcc64b507397e641ca78ccf1920d5395672a9324a17b2fcc85e4ecf97e63b3a8b4cbf322d145ae5f9916aa4b32fcc92c520b97e6482a7b3d2b91ecd33be8588cc0a14b42946604e59a57239625b6d24916d93e5e9178f9697b743845ed5045a5724112612d22f2349468e91791a2a34348bc8d04ba9975230940ce51939c76464a8c8ce3b2321463e71d918ea077492481d518da45e4632818d2b9206140be8f3902ea31338ec8c451879c76461a668ccd10aa942ce8598cee9f3b42cc7ce4f77a3ce3dda806d0b320193c969d58f24a00343848004f93a5723e4a7ffd2b91ffd3ff695c8ffc9ff343847fc4ff7a1c23fda7fad3ab1fe93eee9d58fba9fe7479c7f94ff1a3ce3fc27f7d0131fdd3fb68098fec9fd3404c7f44fe5a1c23f927f1d0e11fc53f869248fe09fbf404c7ef4fdda0263f727e8d2491fa13f3e9248fce9f9b3c1c7e64bd7a7563ac47578ecb17ae34ec1e18e5f17aa3cea5aeceed16b93d466608b63183e2b340be908d1a6634dc7a8508b995a0b4c8454efd9d5633b421685ef252d49d6660932521d24a5c78a842d25d249d283ac547136241d2773c8691dcd3eae0b293131f564b9a593d3ab1a9a352c7924f839eba3e22812c5cd2049406680c8cc0a69b2fcc33d8751192d48b6924922ca0d741ac992536198e232dc7da936106794c9671d8bf3264a376c9a68f83164e3bf45de88691ba630f48c3931d172a42bc7c453259ba62fcc7c19325269a2c9c77e8bbd283e2e046278cb11a522f4c5ca94071f112f4e71d8cc1168234fc58d8b191ade429468b9191230e2f4c51c821917964bb484a4c4f97e64d347c19325164e3bf4a0f8c4f18ca3a047bc8f0127d64bc47c491110e222fea978d22f1a664bc2780cbf3269a08dc19f931ca5e34bc478051119b4e390aa0fd41f269a3bf488890e91b9a396c990511197e648bc71d9111269a4c9459388691dfa3e0c6328f8515b2339a7c2c2891d221e04720827d0f92374c7c493eb1f0a2e546858a2f19ed3dc67858f7123ed44469a69325164e21a477e8f8318ca3a041c882891d221e047208f7997e648bc13e87c91f124fac7808d3325e1507e660934d1f064c9482e8efd164e507c6dc8e371ca23a1aa0fccc117e641747288e871d9a38dca0f833f27d52ef65f98c651aca358c9f58f89046e4b4a67fce3b19fd507e699941f177a3e227c1cf83269a052c5f9934d01ae4c729a6cbf3269a3de45f9932522223e2c6e990211dfa3e6471d8bf3249233046e9932522223e2c5cc8d6f20422ce477e8b271a7e4d346c78c6125fa1e247799223263a41dc60a92fb17e649249928b27269a4bf47798efd22223e2c59c8dd320422e646288789244641dc6c78c61263a30549b28a6f1cee0cf46b392a727ee3f649fd8129252e43a421691f71e2a4aac1088d22a54f492471d8bf319824eac6b38d4b1a9a4c94593934d25fa3bcc69f8efd22223e2c59c8dd320422e646288789254e37c491190771b1e318498e8c1526ca29bc6d98d6f16323744694918f257a1bfc0aa8ee91ca23a1c766919923a649249d590e10baa28e47ec8ee316f6) (q (ReplayFast.packedGroup 6 0x352c8118c050e3a3a047ce8dff19ce0acc2509100a37743248dd8f95216e4d646ef8e551e2a37c42a68db5129e059477750f797564312916c857173248f49168f7116f20e648c753fd96462b348b48e19183e38dc8d48e2d1f1608dc86452198cde304c90c8d9904fa19bc63093fd25ed426e9ef8eb121363d748b48e1921ee4b4c9cb8e551f163d145918acd18c219bc96093df21ee4e5c72a8e77067a4c4c91452c1a5824dbc8648e811a66174480f5397a5a631b494b842d16462b348b48e191f163d1465b8f951d4616a415490c91aa636cc4d893971cee374c19e8fd10a123c641c6927d1bf24ac2969d24d16462b348b492d32192387c3378c1118d609f46dc93fd25ed387e7ca8e54a7fb363c586936527f943de5918acd183e38dc69b8b3f211a2c8c1ef8acca1374f7c84d8e1f21ed426e94b842d22d2386459190f725a63e2c5cc909b18c2363c5918db313624e5c3c4924d1b7245a470c8f45186a4d949ec926b1caa4fe478c52d398d64b4a70fcc1f1c6e45a470c8b23159a406411b8f8aa1ef45a470c8b23159a432487b8f951f16395460985370bbe387a7fecc61046e4b4a84dc45509a23b329efd3df16462b3460f8e371a6e2cfc84688591ba6426a9efd3df16463d148b48e191ffa3e2c7b3924d1d62190c674903f22d238647fe8f8b1ece3d1475891b727be2c8c7a291691c323ff47c58acd1ece4f6472a817d1672493437f8a6f240a4de45b6929719ce04a42168cb71d523c62902d3df1e8a45a470c8ffd1f162c8c7b393d91caa1bfc6db817d240a49346c38eb10c86349c8be84d127d249ac732871d07222c928dbcf15166646dc7ae832d1f1133a66748d2722fa13449f4926b1cca36a438e839114de4e7a674d1691c324de453790e8a07f4f7c5918f4522d238647fe8f8b159a3d9c9ec8e5502fa40fc902924d1b0e3ac43218ce91a4e45f426893e924d639946d4871d072229bc97191691c323ff47c58f671e8a3ac47008c5f284a43a2971d39f1e2a1bfc592d02311b20e247638b251756407478c832b085a31f464b539fa7be2c8c7a291691c323ff47c58f6727b239540be924d1b0e47ac62e90e9085a509478c86ff164a4e7a902d1691c323ff47c58f671e8a48149ef91691c323d147fe8f8b1ece37e4758924d07ea29bca1290e918be3c52902d3d91ca933a65918acd22d238647c58b39176a33a27b3cb99172e3d9a62fcb3322d238647c58c5f236f13448db8d17180f00947b85425a2d238647fe8f8b1e8a4de442b8d2722fa2e6495e8b792459317e7ae918d1f1136466c88cb918bd43ce63e93d29ffb4f7c19f924c9ecf45f469353df9e8a45a470c8eb10c862c8c56690c927be34cc7b38d2722fa35944a18c651f2a21a472a864b0a6e4bdc3c08b0d03fe3a447508ffd1d624f7c8b48e1921923d146328b23159a3e5472a92f7002a3b643c090f31d222c34434942516464bdc0ff8ea1002a3b643c08e91161a21a48b48e190722508c60386af26264812a12d4251646192c43492e3164630146e78acd19b23c046f88b411f2a485472a8ddf20e133665918acd1a663ac43218d2722fa39944a1901ea84b509490286af180d3ff67fe8b751b9e169470192e31cca0e44a11920519723362a12ccc322fe5092603cdf10a6e2c8c325907120360cac47790c49ecf3ac49ef8b23159a45a48648d331e8a35a47b38b23159a3e5472a8b230a6e2b345a092151bbe37c4632886920e24b9c603832b0f0200547488ed928463bc44778f52a7bf45a48648f451c322c8c5668f8b27be4d047c1507198ca192c29b907125ed3c066998d6920612cce6b58d671f053f7664290af262231f45d990959e1238743c48e77067a489a642cc7d190a385c84a91dd27a63a3c5ee8cb71d7e2f4c6d8931118e2128468c8f4720a637c45e38e0f0c164afc6f98dd3016a4a5c2398bdaa12b42546d892e91e59425675f8cb7212a37c468ccbd318fa2ecc9888c7109423d1c8298bc712fa36fc7568d18a12b3afc84a8c851d723c5c3218eb1202732dc5e98c7d17664c4463884a11e8e414c5e3860b1ce24afc91886bd280f4a5c8288eca990b321c6428d4d1e65321663e8bb30dce321478b86431d624c446128ebf1f6e486c0ed8db11d963564a03929708e6404c7ee8df1166634649488006990b31c47498c8723ba32148ed8d6917563ccc6a98d591af2397c8b79297147e3d82642cc851a9a1b9c90d4c859d2645ac8318c87159a3e6c373918d172e0b1c78dcf1b1852309c6424f1b9e36308c6108c849ef34a7c95b4e4397ce2f946d6814b01ae390c76f907a991737046455095964645a45668f95256a4322976ceaf0c852f2e3218f171d2548ce4588cb711a22f4c9198f69178e16cc26592baa80f31f45d988b1196e23445e98dc30f3a346491985b318a62f1a5e9cc7d08fe2eca694c7d710be2f1a6bbc47f196e3ed4829865114fa4aec8634ea7826e49f47538fc49feb34ec6bb8ff4a15f31f48574c4f98fa1fec5d9531198fa39e40c6809d26224f4aa0fc3df256142be1598bb2a63b063404e90c6977b31f40dc8bb2a1c3345c7b84f3b959a153475786431e2e3a4c4d8827d23763cec2a68e551d5610b463e8acd04fa3abc3218f171d2626c487093d31cf22ecc6348acd191a2d048468d53256237e49e683cd1c3a4b248814f3b9eba) (ReplayFast.packedGroup 6 0x31f45d98c6d1a522d5c75f8c7d176627a473b8f0896af0cf45ab8d770f112d5e4f48f089e8331b46d681cb279a3d048ba4f379bca3a1c79b8e9322d6418c5668f9b16a24c048ee90f316ae3f745da81db25262d5c6da8cb720794a4e75c86e71e66491c9498fb71a9a35648be8d0d231a23f47658b911cca3fb46d58b42a5274a4c6604b43a5562c8aa05ceab1d963adc28e940aa66745ac8318acd1f362d4499993009fdb37c479b8e9322d6418c5668f9b16a24c045ab879d02aa4a5c8ed93339c5a49cc08993329e6f379465b8b57190e3ae47ca8f37207b31b48578c7d176634a481e4b57a5d23cb25a6d16b170a432c8648b4d20563b3a5a8cb5116ae49ca7f7cfef09863fb25ebc79d06923ac47578bd71d962b3448d8f2521be436c8de8d352162492a9e9cf251a6a476a7b9cf731db94ff663387891cee38d495d833d27f9491e37390e4993f34ec0fd8d7d1e4945e68ba8c9f22f13016648916a9cff39fc6028b61248e418c8b58e9311264a0a73fce7f1d5610b463e8b5327a630145b092471686384c65e897f219932f651b934496872d0c73f8eab085a31f45a993d31d1e32f47078c0516c2491c5c18d1712fe43325a1cc05099639fc755842d19762f34831916b1d263c5c3218c7d16a64f4c6fb8b61248e4b445a1833d0c16437c63f92bf159a2f7475f92371d5e303c70b4b43980a39fc755842d18fa2d4c9e992d120c645ac7498f170c862d0c5b09247173e309c5668d372566500c5c893a4985348d47654d179aca28dc68b52b3989e4acc7574c27a5a2132c65d8c7d184e30a46bf9073246246c46e28c971d7e4c4c7574e7fa0c6361e75886431e2e3a4c8b54c0596c2491c8318c0522d6361c216929718fa2d4c9e991fb0502317474992eb20ba354c6a58acd23ca464c8c88e7f1ee22e541e685e91c2e347c85792a49b0f418c8b58e931e2e190c7558eb0a047318c6d689d926cd30165b09247180a4a0c78b86431d623aac21692971c5a18348664c05a0c63a4c8b54c9199223a4a604ce951f154cc66058c09266141ee6aa907320f630146c390229dc32a948f08ee120392c8e5e98c7d20121e1c2d98e711aee2eca95ac9e31ee145068a09174a7cf4d9489d4c3998ea30e49f34e879d0e3792648cc911e2d37966f292b5164538667658e5496472c8c5668e19249a2d8c9ed8e19249a052c6f24e199c322c8c56691692192412459183df159938668b48e191f16035c6f24fc982263f226f2d16916462b346f290c91a662d049ef908c968b31f45d98b4527754f7e59183df159937966f293df1d5610b48f58c5d19ce38dc94b8f451d463abc5918acd22d238647c591a91d9a48b49bc8f5d1f1242d46fc89e921363c5285ad2fd1cee0cf47798c611d5610b465b90b51b46353c78a4e3796462b341ef8b411df229bc71b4ef99a6e42325a2c3df1bf211fc9588d751e293a8e8b48e191d463e2c11b833f24993a8e8f593df1d5610b465b8b23159a2d0463e93d323de39bc1548ecd1d963a8c5b68d531722486c5ee8ebf1bf212849558dc3168a494a7a2d3df22d238647a28f8b16463aac2168c7d17660cac8f58c5d159a45a41ef9049219205f477c8f150cf636dc37f8e9d22d22c8c56683df2092405c8644e9da52e46a471b8d87203a127c1a78e9d217638948118c3715423adc76d8ed11d96277c828501794de25fc9264ef99df22c8c8b48acd07be4124864817d065647ac755842d18ba31f476c90171d5a3b64591817d065647ac62e8acd1132452c78a867b20b62f2468a5017a52e059480b8dd11e293be64be8b2322d22b341ef9049219247ac755842d18fa4f4c6ba941f1bf23be4250926c9df33aac2168c7d16462b348f592971786334c6a78ef8a02f19ec37f9016a29735d4a0f8df91522405a9fccbb51af21bf46774fc998fa2f0c04d8f7113c649a27a2cb23159a0f7c8b48f4521922d0490a54079d5610b46f885210c2a501a7a2c33f046e49326f2c2371bc93a6e69b92ea9ba3353c5e18cd31df3397c77c8ecaa3534a5c8d48acca13735d4a0f53dfa7be426c8b48dd11d3643247a2916927be426c6e88e9b219238645918acd24323e2c1ef90489e8b3d1472a4e9ba1d247ac62e842d1bae45a470c8b23159a3ff47c591a91c6e3a6c72a8b23159a45a470c8ffd1f1646a471b8c151b1e4bf43c48c611b724d9476688571f924fe42848f189e870bdc0b28f429d372c8c6f18e9b198137468b48dd11caa452c92691bb1ba23d1472a51bb92fe43228a5cb23159a45a45378f95219137469ef8b2322d2386456692191f162ce46e88a6f07be452a6e8d169249a37444bf90c89ba349345b18b2327be48645668dd127b5426e8b4909b23762c8c5668b7327be2c8c2a6909b132a2b346998dd11d6245a470c8c451f4e426a622cf8b286a311482493db1eba377c5809359203e37c4740866f0bbe369c7774b739f2a39528ddd0c914de25fc9264f4596463e54566521990d248629fed08b20a5426e84d93df16462b348b493fd249a3d1419f8869243243247ca8e549e8b4f7c591866f27fa3d145668eb122d238647c589d5245a3d748dd8b2325fa39dc5b98e03067a32dc6d18ce696e72c8c9fe924d1b0e27547a28857159a2d047e48b2325fa3bcc46c83cd136236cc42b866f159a2dcc5bc8b7b237240048468df11a8a))) (q (ReplayFast.packedGroup 6 0x35d478b92830c86359c7588ecb12963eec5d8902e9feb3a4c8ee8b5d1dda3fd4765917d20fe3eac7c54ff592963fd295bcba1174a321472a8eaf1d96190c4a58ff51e2e3a4c8ee4d4f990a353c78b86431d5e313c7588eab247e4a5c7019311250641fc5998ba717422d645a98ba318fa32dc0b282f717663344989833d12fa437c86d8ed9256e3e2c8218efd1ff237c43a690150a0a3ada668cacd1682313c5da83df246e33449018ea71df9353e5998b5916a648fc94b8e9323ba2d746a7923725312cce59990af1b1e319c8798c7d25563cb491f92971786397c62e8f71209633346658cbb1b764c447018c851f363a4c78b92830c86359c83f8eb11d5e05945ef8ecb05ee46e46428e931e2e190c7578c7d06060a04682924f176546e68c985e917c6347c80091b91b4e4a946f88e6b0f1245048428f3b21793e6e59990af1bae319c8798c7d25563cb491f92971786397c62e8f71209633349888e03190a3f8c7588eaf1f36353c5ed8c7d252e2f0c7b88fc91d3638b49708f4323b53f267cf8fc924d22d344a58f42a35f3f247168f9e97bf14744a591ed17be3fe27a1cecb154a47846d98f429fc73a1c7968e510c863d7478b8d6720fe389c8c984e317c63f8c53991af1f3d389e181828125323e7a599cde51d0e43cc9558f2d2622380c7288b3318fa43cc9558f2d247e4a5c5e18e5f199a332c62e8f712622380c6428eb11d5e389c7498e17250635ac5ca8fb320fe33fc5b781811bb617a45f08d1f23da3b2c17b8d05159a35c45a2915f056e4f942028d9d2695389e6f290f325563cb491f92972622380c7cd8d4f20fe4a0c75c8bdb1c4d2cce3218f5d1666374c9944d0583020a04682915f21be40ac27f8e4d1855341617b8d05163e4f925edc7cd10ae3e7a713cb9728593e6e6428eaf189e319c63e90f325563cb491f929718ba3e6c7e48e2d23c63e7c7c58fab17653e6e6428eaf02ca45ac8318c4f1d6243cc63e92ab1e5a48fc94b8bc31cbe31747b8904b199a332c6b88f9b169a3c6c1b78e271d9614744a58dd317b5389e17b8e4d130a389c80d4d71990a3abc6278eb118ce31f487992ab1e5a48fc94b8bc31cbe33346658c5d159a334c7658b4512ca39348658f8b1f562eca5a2c1651ce22d1293ece2d24e5412e6668ccb19764aac796923f252e4c447018de90bde412c7438de5252e17bc63e8f2d190a0cf473b85d5160249f47968c7d252e2f0c6b88b01128a175411a90f91c5e182c712833d1cee4a5c4ea8de9190a319c7bb8e931e2e4a0c3218d671d623abc5fe8c4f1f1635d48de832d1c2e32749528c2b1a3e17a48c94f779d0e37946338b010baa389473b8c851eee45ac8318b01128a443c73b929713aa37a45fe8bff1d0e3e2c8b59297190a39445668cd31d96411c60f925920ba38b47ae90cb1c9a3aba823ce871bca32147288dd3200a393497e8eaf0c863d7459993289eef3ac472a917d0c86313c78b8d75237a0cb475c8fbf208647e293ecced1d6239548be8643189e3c5c5d98e931aea46f4633832d1d7227647df8e6d0e4247e2825d04b24fa3a1c6f28c851ca237e48578c4f1d5e190c7ae8b331e2e4ca475c8589172a3ddc5f08cfea09731f46428ced1caa313c9dd8bb297ff3e6c78d4bfd8d2a319c7159105182602dc7e09043159a2ff45ff8cd3211a312c82590471d9634f461e85d326763ef2821d10f1c56437c86d9042a47f48fc96890f2990b321423992971e6e48fc6bb4f379e6e2f4c7ee4f379e6e3c5c3218eb1190a086c6768de918fa491c65b8e710c56182c5ab8f371e2e190c7588c85043633b4239929718fa314c843897725421e7475f5247a0aa039c5d94b57990a11cc94b84c318fa2d5c79b8f170c863ac47659247196e3f747009339179e2efc68a8bd70c1625f463f8ead1be62ecc6be8fb71e66416c26d8e17246a4f4a5ebcf371e2e190c7588ecb248e31f47ee8bd31aee32dc642821b19da44840738bb2a6733cdc78b86431d623b2c923933918ba2f5c7b853399e6e3c5c3218eb11d96491c79b8f170c863ac47659339190a086c6768473252e31f465b8d771fba397c5e992311ce237f45d95247990a130c5d28ba1248e3eec5a08d3b2735321679b8b57190a4a0c78b86431d624e1462e8bd51bc63dc47598b71270a3f746f18e5f1b7e3acc62e8f7117aa31f45e98d77196e3cdc5ab8c8525063c5c3218eb11d5646d42d986bd238546d692986bd257646d430591271dee2ecc0ed8dfd273a33b46f889c3109e3adc8008f2704de0c0c0c0920b21623f7a5b8cecb141e176428e8b271f762f6c7fc8b7116960a045f18109231245c45c58b890b62334459b8b5e9bc72f546f18f371e2e190c7588bd526723b2c9c28bcd1a2a31f47ee8bd31aee32dc3ce8bb314fa2f2473991209bc74fe494b4bd5a70a43cc79b8b57190a4a0c8fd8eb3179a2edc5ea8bd11bc52f5e5e68bb717aa2f446f1cd1521e63cdc5ab8c85250647ec94b8fdd17a635dc65b8c5d1e2e190c6f18ce714fa448419e897d1d5a2f246f88bd69d674a5c9c28c5d1cbe339c5d58fdd1b7e2f4c6bb8cb71bc622c475984cb22de48c487a8c55225e39c489b8dfd224232bc650888f276648ca7eed2e91e59301e0da8c069aef43cc95592e91e594e169238b410b522ed49c252479e6e2d5c642928323ba491c70b4b579d7e) (q (ReplayFast.packedGroup 6 0x415a987cde51d0e48f46428c7d262236c4987937f1636395475786431e2e3a4c75c916b20c6318c65b8bd31e8e2ecc68c8bc7094237c46df9053202636f419e860b12fa4c047328f23257e3ab46ae88fd230237cc35e900b1bb63b2c6ff90b31afa2c246a28f24a61f2e6c30a86ff261e36c49888e1918fa32dc0b28c7126b60cf4305897d1ce22ecc8828f23221e3b647569181187a48cc6528db118e231f45d9847f196e115c6908fb5178e25f42f88ead201532968058f47094232946538bc71f8a4b1c80391cd1156313422d5233a6222e6c65b816526b60cf47918e7118fa36fc95690869c333a1c70c8d151ca2321463e92331d5e3d746d88bb3196e2f4c45892d918e24c8c5e35233a61e386463e8bb3262232dc9194e199bca48f46428df10692234c2908e1926fe2c6c72a8eaf1d56190c75b8f171d263ae48b590632062321491a8e18a063476c9808d691a6a1ddc8184c77996e31c44588c769a2b345467f834923cd33fe67f8b9516fe4ca458c8d15190a43945da8baf1762479c6f88e1927564f4c91a809323b649cc69a8f62a3cf345463e8bd3196e4c445d99233a466479c6508e71224138663ce85211c3133fe6f28d15247a321467f8eb8a65334546428e9319ff3c5c3218eaf0a422e6a68acc7d17a648f464292971a2a3a4c70b8f17172a358c3218cff1d623abc6ed816526522ecc63384a127760cf48898d1f1736501c8c59290a22744148838dab0e923a2472e9112a6532b346428d151d263c5c3218eaf1d62501c5cd4d15a52e31f45e99311190a3454566932923f61e3c8798d391dda31cc9bb93a112fa483c7568d3310d23eb43258fff275239546f88eab1ed23adc2798bb29ddb4a5c99491fb21e63bb43c78f8b173250b2994cd15252e4ca494b8b5919ca31745e793f91ee14ca669c8dd31bca2b3463e8bd3247a32148c8932917222e643218eaf20ba478c7d58bb29a73379463e8bd3262248f46428d631ab63ae468f8f170c863abc63383911a722ecc4be84a1065621c48964fab9f563e2a68ad29716ba43cc62e91fb1a2a2d7487991fb18ba45ac8318b5517a638b41408a73169a4bac9958db71aa6352c78d91e5232631cc3888f711cbe2f8c9918df11fed34567cf8ce5179e4fe47b84bcfa1e647ec9888bcf09c649a468a91931be236fc6338d571645342626884551f3d48f6988923d1a123a1c70d8e51190a2ef47578f5d0c8631b48579311247a500c19e8e771e2e4a947328d5b1d2631f45d58c0d17662ec44ec8c9f250e39b46cf8f3b22de2d745a68e5f004a32f47cf89431a9d30366428bbd18da42bc988923d2806182c712833d220a39dc72a8c7d176a35d47db909b176646f47658acd13b24a1c2508ddf0b9a36746cf8c0d205a307485e4d099a123cb25ded23d177a4c4463694031c9641345de8c7d1cda27645d9504d8e4215349888aa5209a2ccc62b8e1b025a4a7c81b4cdd92ee33748bd8c4aa09b39c48264dd78ba23e7a5a4c995084617345a4504da6223c7a91ed0af262248f473b833d1e3e3a1c94b8e1b1ca232147578f5d209a375c2a88e87190a3abc3218f171d26386c7288f5d1caa4a5c630923d1cee0cf46d08ef30f0e4c446eb8b9920fe4fec8c791911e5a2de46ab8d4b1aca48fc975920b1be2055473a8fe4a09b48f473b833d2622318494b8c7d09b247ec65b904d1e5a19449fe4dd79d0e375c630923d1cee0cf498893769baf190c78b8e9322d6418c70d8e511eba4a5c630923d1cee0cf46d087892622375c7c58ce11dda41748798c5d27f249647098f7108a232ec95f8fe2a47b3a1c94b8e1b1bae394464292a5247a37345f692c31a523abc3218f5d1e2e39947498e271ab62d7474d90f31f3e47ec6a7523da54a318494b8e1b190a31f491e8e931e2e4a0c68f86431d5e3efc8f08bdd18fa3c245d94bdd9e5a2f748ca8f8b1856356c988934709b2464c2f48f7116663de462e4bdd9cda27645d9523d9d0e4a9463092971c363944642923d18c24a5c7df8b5116ba43cc62e91af1e5a3c245ee523d9d5e190c7ae8e651ab648f4566866f168239b41ef9278a47b45ac8318b551e362d745cc8551247a438462e4d4f8432464a694cc6118fa1c8473689d917653de662b8f789b434c446f48da0966729a43058f1f1b054ef694f877927794ede6a2900c9bdf315c8428def217d386e63e8bb3215e386a6e2cdc5276d48fe63e8bb31ed240242f88dbf178d2d468f08fbf16993b1e51b8f9e9c374c4470e8dad178e4b249434c9f9b664a1a9e9cd7d193e4f4a93ed27d23b5415e30a8df1280e3b2c8ed8d7d20ae2c2469a8f249b7b36c44388dbd1c36402a82bcbd3262237cc5d088971cbe32ec6df90569d3738b474d91da973731f45d9930f262232dc0b292d9178e36fc5cd81650f0e16cc7388ec71a424154651901497373da46528ca120aa182c4be8d211735422e1408d0e996732cc1cf8ef31cee38d419e905322ee422c6e286512361458e7288e86a5db4bb463e842d1d563ac2976c6431e2d2c6e5a78eab085a32149768b1a969f2c6c758864296372d5478b8e9296ab2d5458d8b4f24e539fe73f9162a6ff4dfc3218f4b1d5610b46428eaea6ff2c6478b8e929e973d2c5f9937e96332c645a853119c064c4491f8b331a523cb46a78e87252e4adc6278ba1174a31f45d98c671fea) (ReplayFast.packedGroup 6 0x3794755923d1d62190c5ad8eab18c63ac43218db1277a30b41088d151d562d3c7a58e871756363c73f8eb10c86318c6d893bd18ea4c9c7db8f7f1b86494c8ee8b4d1caa3c3490d93011aa63abc8c08dd318712d6e6718f171d72330c8cd8b5aa3ef48a48748c8d23ed2d6e6618dad19c63b0470e928725aa1e2468a8fb716b63dfa661ccbf19864b5290fd301077a4ae490f4c179d563a1c75886431ccd3abe6c7800d1d5e1de261cd3711ccd47766c78dc30c2a40243c385b31d5f3bcc6f78f091d5d4f9e00693e70ef12d367558eb10c8647745a64e3d9826363c6d88c630e4245d471e8c17187132e66c7800d0ef232e477993651e1244ea737cd151cde3e548f78f7f24a6341a65cccb91915494e6e18d8924a6430c2d94ee1929e363c6d88c7523c21bfc55287891de63b7c77088d920f627ec8428cab19764d1c65d8cb919562a940ff9331184613d486290c70372328c65491e1079a3a4472e856d20054d1e3c491e10372253c9148ec11c264d1c67151dd9e2e3a4a91ed23d26c247725e2ce8f19862f1470753ab9a2a37c437f86152756341a9b0cbf11d562b345a08df91d62190c78b8e93190e0f7c8b58e55242a05949b08d071a6e42326e0cdc324a53da68048f691b7e370486385f12275477691e8df918c647745f88eab18c648f46fc8eb10c864d8c0068ef3279a3cb29b1cde526c63c5c75c51dd9d563ac43218edd185a3bcc9e64ba99e162ea29d5d3ab1efd48f65668b4107be507c6a9908c98bb49647c54eaf995644ea715c00d1dba4d8e6d68c6926c53cb67558de51d62190c78b8eb8969f3aac5a74f4b9e963aae7558d15885a32166428d151e5a38ac75786431e2e3a4c62e923d2136477291ece871bca31746428e2b1d5e190c78b8d151e5a48f475c8d6b1ca22d8c7ae8b95234131766f2923d190a38ac75786431e2e3ae468a832d1e592d8e5b18de5190a38ac75786431e2e48f475c8c5d1d2645ac8318d151e5a35ac58d91a1172e3c6c98892b503964a5a988cde518ba38ac58d8c851d5e190c78b8e9322d6418c91e8eb91a2a3cb46b591a1172e3c6c3888c67196e39549888ce71aea3edc95884a11d96216482c932d1ce2371c72f4b639a2a3cb484d8acc9c5738ac5b18de5247a3d5475c8f170c863ac463e8bb31746313c0b28ef101ca3a849894ef1959a3bc417b8c2896c7436c19e8b629c573794715923d1eaa385c5b18e711dba25f476c8eb91e2e190c7588c7d17662e8c6278165196e2d547548de516aa304c715923d1eaa385c94290f316c639c476e8c5d1d723c5c3218eb11a2a3cb46ba91af1ada4a5c0e592832172377c17b8ecb061634d498493ab09323e7c7b881b516e93aa65a682c706de4a0c754901d20361a2477e850505ee4a5c6e9940b1d96422c7cf50b99bca2d8c4be8ed90c1648f47aa8eb91e2e190c7588c7d17662e8c6278165196e345479690151692259c76590b916120c2c69a8df326112d566f28e2b247a3d5470b928516c639c476e833d18ba45ac8318b551d7234547968f1b21f247e46f290f31d1e2d8c19e8f2318ba48f47aa8eb91e2e190c7588c4f196e34549888f2d1ede36bc68f89fb1e8e358494b8bc71c1e4ad44ea8e3317be3b2a8fcd283180e47e287ccc7d17661284715923d1eaa385c9428b631ce23b74315823521f225f476c833d221644248828c5d1746313c0b28cb71a2a4c447968b4d1b0a46bc754901d20364a5c6548505252a33748cf4b6398fa4c4c5d94e2b98fa2ecc989897d1db20cf4715860b247a3d5470b8ba3189e05945b1929f1eea478c5668ef1167e34dc6ef908c9eeb4a7c7ba8d4906563bc47c5901d1bbe2ce47a84f5598fa2ecc7aa93129b8f371c35e91b09eab25f476c833d1eaa3c5c3218eb11d563454796832d1ad635d463e8bb31746313c0b28fb7246e4ac476592911bbe2c044128b49234a405494b89670a0a30946768eb7165624e47e64f559d0e3454796832d1ad635d463e8bb31746313c0b28e9326260cf44be8ed91f6e48dc9588acd23ba377c86d90df18ba468480d8f55172a2e5c7c5836f23b646bc94b8b491d96072c8be4ba39bca37c462781651a2a3cb491e8d7517463ae470b8f170c863ac47558e971bca48f45d18eb91e2e190c7588eab1c2e37c468a8f2d268e334c6f28d151e5a4d1c91e8ba31d723c5c3218eb118fa2ecc989860b1c2e4c4417b8985164e37dc0b28cb71a2a3cb45a98b5917422e9c8ee8b5d241e42dc6684b2796b6397a669cecb0a3a334c5848b2723ba4f4c62e8ab9256a47b47b84e97a52e158444c84231d6e3b2c5848e9727a643cc62e849918e23dc47b086f9250606d47f84b5b9b8e2d6a5d1cd151e5a35d46f88d6b065a48dc8178fb717463a1c68a8f2d1aea0cb495888591f6e35ac6f8902f17b23fcc91b8bb5189e32dc728856108463b2c7bf8eb1271a3adc32190f318ba203c7478f711cca383c01291cb1b4a45f25d1d297256a31745d18ba5271a38147558ecb234a261432e929d1d6e1ddc640905e9ec331f48fb8c71112620549258d351ec131c66f28cb71a2a4c44796923d1aae359c6b08d6b1ada3ae470b8b4d2506347c6388eeb18ee39c433388151db94ad668a8f2d15c24ad28f6d1ed0df23ada68ace8718fa2ecc68a930f25063a4c6428e511eba3abc8be8e19252e2e6c63384a10dfe)))) (q (q (ReplayFast.packedGroup 6 0x1284169927099ab399466a8b991f16496482e92d523ed33566ad8e031ba64642667cccf19aa40ca96aca41137e4b526bdcc61159a4bf48f78e551af63efa943cbe517ce36d47558d010f1242fc23683cd1d2219bc6309423218f1f5c42f90c69a0319bc6308acd25fa4d9c8f78e54a65f3ac43218f171d71507e6a58e7f1d62507c8b192271eba4cbc68082111cfe3ac46358d4b22c63d749468e77067a4dda680cce31986466c75886431e2e3a4c6618ce3244e31ac6808e77067a4dda680d22718d6363c758864325862d346b28ec718264ddc65b833d0c163a846808e25250e36646ce8d9f222a42148398c1d1f5a1c8472a8f9526664c048fb83bd25363e4c7bf8df120494a1e9438ec09f5b31ac73687f11f59343e6ad8d0f1a9e3e7a946ceb10c863c5c7498db518d64b0c9469175254a2d346ea87211cca35947638e551f2a4c041de93711a8a34c48c2900c99ef3b1c67b93710432437a763c9431d8d437e6988f9ea30b08647cf532fa44e4cbc6718cc323363ac43218f171d26352ca0f91631eba3a545cc922718122db472a91851e3e0cf486f93bf1fc14cbe9138211283e39fc6048eb11a96458c7ae8643265e3ac43218f1b1e2e3a4a78dd41f1cfe489c6048eb11a96458c7ae8f1b230a4872997ce55265e3c5c749532fa44e3ac43218f1b17320aa49978cb718c237649528d0127fa19447da532f9cca4fa49978f9e96db2e641548b6d05522e649974b6d96da3e7a74ace7f1d62190c7c58e95281e3f5a997c4551fc146169138eb10c8604a41038f19196e3c7c8c28d01169a4fa4327932f1f3d48765cc8eb10c8648745cc92a50f124a7c9df8fe0a43b39949f48f9f08aa3f82604ce7f1d62190c5a08b3d243a30226e0cdc102aa362464c8006a83f3ac4321941f181e354ca0f4c0f9e2e3ae45668eab19c6330c7608c0f0cde31846fc8be717ca4bf43c48e771dbe42fc19e846d20ea328c87e4c0fa3de303c72a4d53975637e45f38be51aa649443c490bf08da49447798787079a3a443c4866f1b6a31845669423218a33ac1c58c4100ce470478390c71caa36ec68a940520d533aea118c4b19d6328498390c69aa73ac43218f171d7147be7ca91ef1a0d507e5668b4107be507c6a9908c9a972fc473f8eb10c86352c78b8e931986338c78a8b5b247a3b046a68df90dce39549898f23058e3c6c6e989fb172e50b48744f239cfe3ac4321833d1e463dbc7328d5d12fa3b640b28b4d242a342c9808f1b11fa0ef40e590e924fa39640898f7f1f2635a417b8df116f240546f090929a9b352c6618ce31d8239fc75886431e2e3a4c5ad923d1a9a0b1c8d14d4d9cfe3ac43218b4d242a4c049518d0b11fa3c6c2508cb71cca399c3888da52785468e5da8f1b172e2cf48d1918d1a9a46f4a0f8b011ed1352e5f88c631b622d6c91e8e7f1a9637e459582c7169a305c0068e7126ed305e8c08dd31bb648549808c171ad335a447e9371077a4eda90acb4124293ffe6f886151ffe34d47bf4b2ba47a2d6c75886431b62318c9de8e951f162e5c5958b5b1cfe3ac4321923d1b62318c9de8e951f16352c6fc92cb17562ebc5d88f171d26342c5a693ab1d5a2cf45cb8c631b6231d46ec918b260248d477c8f7f1f3e370c9298b6d18b237a49404ead98c636c47338e651d5a46043a4800d1ce244ec65690529657395459e82a91ba63f82685ceb10c862e5c59e8f171d26342c90a93011656375c9248f6c9baf375c81d50539956414a6a5ce7f1a962ce45d58d4b1cfe3ac432182c7169a35a4612918d1baa3edc6098b891efe185490a930111fa36c463193bd18ea399c75691810cf60efc9f38d9326352ce672a8b39190e4c046b48f332546354c5978dd320892ce61638b4ca42b0f7c90a4d4b9cfe3ac43218db118c64ef474a8f8b172e468c8c68d4d1a962ce49808b2b167a4ac45808fce96732ce41ef908c9ed34c045958fce9d5b318c6d88e671cca46040068779160e44d47c68ead1d123da485e8c0b1e554cce7ca8a3f26653aae7558c049b0f3aac6c34c919d56324492c4f1b969e3c6a743ceab1d0e38ec6e982c720f24f1286eceab21b93d2e7a590a89f1f3aac5f98f8ea2fb3aac8be8e869bcb4df46f2531ba6363a1a9cccc85273241aa8ebcf4b23ad3dfe68a8f7e9f4b2d3c7d24eb19d563ac275cceb91bc93c6668a8f189cab3aac72a53019e962d3c9804e659cca3a1a84bcf4b169e425a992cd151d3e4c92733ce671d0d489e7558de51d62190c78b8eb896b737947558eb10c862d6c9138b5b247a2fc47558db11bf2318c73f8eb10c864ef461693271d562d3c7a58c631b6231d46098f091972339c9569181058e072c6e98e3d182e2d348748e551f2a487a993ceab17622eac6fc8c631b624c9c73f8eb10c864ef474a8f8b212a3aac68a8b4f1e96318c6d893271d62190c9de8c751dc247745a68f7f209234d49808f411e2e3a4a84ace55212a39bc78b8e929cdf3aac5a78f4b1a2a39fc75886431b624ef474a8f8b11c2363c9658c751ba639bc9808fd1165a08b47f4927d0bb2494c7bf5095a12a45b491452279e2e3ae45f88dad1986338c6fc8ec1250e38743c48e77067a489a784cd8f1b62318c9de8c75191a3c2470e8789218e36fc65d8dee9e833aac7438eb10c8639949b886c11bad45b68b6833d1cee44247a04b5b97e2) (q (ReplayFast.packedGroup 6 0x311c88a51c58bbe27648e293129c57489c6a58e2b1cfe2f0470184d9004a06d472791f71e163b048cd8fbf1d2a12845cc8c6d1d62190c4589177255e327c5a6943526023c5c7328e9319ed3efe63684a125d239545488fbf1c9641525e0ce2b1782352c56692e9213639546fc8be7178a489c6368bab1f7e1e2473b90c5067a4c4a5f3d22717ce38aa5e0cbc11d29393e01281b520c93b9e13e8ee71c9e337c7204be798da2b345f38be51d62190c78b8d871d2619bc8f78789079a39dc85f8e91067a11b4a11905d23ee45dc7b289bf1f7141766a5905d20fe31728f7cc6d159a4bf48f78e550bbe3efa8bbc8b1196e1e2473b833d22ee500c82c8c9b21892f066a58eb10c862f0478b8e929c57489c8be8d4b25d239545d58e2b1c863d5c6469023263a1e22721ce550e4214dc7218dad1b1e38d481193bc9c57352c9748e551c5639e46a592e91caa3c3c7798edc9cf33a5473c8c8d20464c743c44e7996a231a473c8cb702ca177c7608cad25da3f0c749833d1cee4782715cd4b25d239545d58e2b277a32340dc90231c3a39dc9649088a77b36b463493bd18ea363c72a8d4b1c0232dc78f85df067a182c4be8e77221e38948628def210a44a464e93cb197e3f9c60e85cd084637b49924f578e4236b46348e790bbe12bc7ab8ec122ea32b46e44e2b98d2352c5668e2b21363bcc6fc93cc96a32ad473c91f6a0cb419474751e193aa352c8f08b51216e026c9ac927c9c6b304c63a8c630f123bcc73b8e3526ca003400a918125163f0484489dd27593b767158edd18d234041e6866f033611b47488f2b210d34067558d0099bf4314586517393b245ca843c18d013a421a680cdad1a01352e75886431a96337ca0f8c091c062d746b18b951bca2dbc78b8e9323122b348b58f1523fe2d049d291d7212e4b5414090e8a313358c5ca918916de2dfc7cf8b69176a4e947a591d71d8e2ebc8d0516ba83e2b346438e5522d6439463292f7046e3dca872ceb11a96337ca0f8b5d1812380c6b18b9523122b345da8b4116fe3d2c9d291d716de190c6f290e5175e3b1c64890971f1638448ca88d123ed45ae7588d4b19be507c5ae8c091c06358c5ca9189159a2d049d291d7176a2dfc7a586431e2e2e0490a8e9322d6379491c8d0710d22d4c5b392e70bd22ebc64a4ec796a62d9c2f48c9496bb352c8be4c0998122d747638eb11a96458c7ae941f1ffa2ebc7434c09a65e30225aecec7265e3ac43218f171d262d746a591631eba507c6048c651ffa2ebc3738e551ba614dc37f8df91b6e3ecc68491e519ae4c8c5d44d098a6e37e46848e8f19ae383a684c68923ed302673f8eb10c863c5c749941f1a96458c7ae8b951ac6337c74a8c091a124e948eb819f245e342480c941d1f3d48be98093d7245e38ec5ca935e9ffb2e546b191a09d8f39fc9978eb10c863c5c749941f1a96458c7ae8b951ac62d347638ffd1f66461c87292631bb637e46ea8d3518ca3d6c6ea8df91d62190c7ff8dd51d62190c7ca930123162cbc732929b1f2636ac7bf8df120113ffe72a8fff242a41127adcf1519c63d6c66191fd1d82383c90a86e70bb64ddc25093011caa43a4305897d23162cbc7328f9314ae4e04282912ca70332149c04d35a83e39fc5a68d0b1d294116980918b165e39948228dab1a6a3dfc804cdc320121e1c00385b3226a441c6bd4e879e2a507c3448e8721d247948fe52e7959a321c72a853718ca4b9c3c08e9103fe2eac6098f971f6e37547bf942308b618549a68c9719463882997ceb1283e4cbc5ca8b7f1a96337c5668b4117ce2f945b58c8707be2ed49d28e551e962e048a3910502fa3ac43218f171d262e546b18dd3230e36dc5668b41162e43949319235211a37e48c18f7f1a6e08646e08d030a8e3b3a882cce319863b042508ad92626319c19e9105186211b422d4b6b9d562d041ef9215211a34dc6834b5396a62dac8568d7919dd48e6a0f8eb10c86379475592151a0e432c91c532f9a9645f2a0fce7f1a96507c997922716da3ac48b18f5d1c064b0c7588c6b22c63d746da928d0f120f347798e351e7e3a4446c80151cc22d344618d0f055642f460c8c1b1aaa266481a50bda17a302c7204d0f98d636d475891631eba4a343c483cd1e7e3a447018e61169a230c6e98e35002a3bcc46c86431e2e3a4c7328d0f1efe05546aa90bd18163902961cce31986466c9618e77067a482476052c399c6330c8cd92c31986338c75886431e2e3a4c6b28ec72326466c9528e65043217a47cf934523f92db67588d4b265e458c7ae9227283e380c74a8c0917323ac43218f171d2634245b69191231e39546ab8d5b1bb6399463082ab26ce1e2494383cca5874b0c5a64e619b6a3ac43218f171d26380c6b28ec72326376c7308d651d62190c78b8e931d8e464c15589d91cca08642f48f9f268a3c2c5d590c49cc3398485e8e891cca08642f48f9f268a3c2c8634ffd9aca3b1c8c8528d814e4a32943cf3f1d2235ee7448e6121794cbea0f932f1af6352c943917d1d62190c78b8e9319c6361c5668ffd243239547ca924b1a0e417428c91f69af7352c943917d1d62190c78b8e9319c6361c6618acd16822f9c5f2866f1af61e241e68ef31cee42fc79f8e9121f6236419e846d24f2330c98990f6a4f339542d491ef24f236cc2a3926519aa0e2c6258c892066) (ReplayFast.packedGroup 5 0x31843c4936514de26c46d98e9323ee11cc9cc8da3173232dc7c591e3060639dc70190c724d240047f28b7d0dfa464c6b391fc9b474d0475c92fd18c22b343c48b411b7238ac6b78d8f234e2e049d24e779cee0cf46d18cb3210531465668dd318a147167158c61182a32dc8e285df02ca39b488a8e771756420a9a0cb6122fa2b34758864325963c5c7498eb926822d848be8ddd183e2b3475886431e2e3a4c91a8f7f286a3e546998f8b1caa478c2a68943203e39949b787891de639dc85d8e25025a127c73d9004a683432c90593411f1535be6b7917c9bbb37748bece2b22fa4e1c37d8e2b22fa4e1c06b8d911b0e418a6c8cc23184245f467a8d91169a342c8ec517da2fa36445668c63190e3952631ce2b18c636b491b8e0117e236c291bc6fb159a48dc5b092351efe0bdc758864325963c5478b8e93242a4c4c3fd90cb241625f49bc8b4921d136c67158c630cf636c456692351efe28c46c582f70c2a370c7114c6398c62b348398165196e330c6d8837f07ea18548784cc3a46e330a839d2351efd36b606b8e2a9b23364491393871c5636b462b878918c241cc8118d8322f141ce6108c231c5644a483990db18d232c45d590829b0738ac62b8a6901ae1bec6c153879c563e3c9c34d91a2fa38ac60f8acd1d62190c6c886fb1e1e39547ca90c91d9e38ac5668f0f1caa035c758864325961bec7ca90cb1f16481c86292750552215c7e885091e324ba46d68c6317e24b7c7259172a4eb205493a50c5a5d2330a767cecf1e2e3a4a787ce2b1b7230546c78c631e1e1e2473b9365067a4c4c5d590c49987330c6718ec09b233ac43218f171d7131a67158db9182a31a46c893c71956420a60fcc1f1c552d865b08e2a984330847154db99b7238aa611cc231c5738ac6098b951a9635ac19691a09827304c73f8eb11d2a458c7ae8c6f18d6380c71586432602352c91b8e2aa6034c0489582c7169a4a8c6ea88fd1cca399c6d28f6f001a1de458391351f1a35ea74acacd1c5648dc6a54c1398263a548958e2b172e352c6b5918c98272b3471592371a9531ae6a58e2b1ad6380473f8eb118d6304c8b18f5d188e4c048d282c7188e2d3465b84af1cfe4c046a58e2b1ad63ac43218bab1aea0cb481792a3013623f45a88e651cce36947b793c3001a32b4250913aa34b39543fb91a51fde11743638b4d13f649d2623ce2b246e352a895ce2b065a352a609cacd1c5648dc6a54c6b9a9638ac6b58c6b159a352c91b8e2a98d73a545cb832d234138ae9138e2b18d62eac6a5871125d2304c65b8e550e42177c8e29115218a44ac5868789188e41f288acd8f196232b47e1833d1cee))) (q (ReplayFast.packedGroup 4 0x38aa5cad341172a45f26b1d3411ac645f25bfcb7f26834d0491393411d62190ca008f171d71489e9138e2b22fa3b9c5a68d6518ae182c86d8bcb128636e48be8bc51d1e319465b8711232645f47018e4f26ee08446715193a326138c70782d31f860e7c15990829b73308c6108e2b1b72315c5868ee7169a36cc3c4912918223ac43218f171d2647dc9998e550a6e32dc83e4db3892638aa5e5cb6117953b9e19f8e2aa80338ac6dc8869182250047735341a682489c6118b6122fa3ac43218db319ea361c86e8f17170a2e647498d651f3e4c344a293d69b67308c6108b6122fa38ac75886431b66318462b878919ea361c78b90631d2647647cf8b9927d2399415593671caa0aa49864bcb9d622f2c7cf50dd984243747d286432596418a9a0d3411d62190c78b8eb90cde26c48e28b6122fa4d0475886431e2e3ae497e866f18c23a4c7798d3f17323e2c8f18db91c5645f474783cd1e7e363c60a878926ca36cc7588643196e39dc70192ab19c6359c6e991930432138c7328e0f0e3a333a69fce2b16c22b3475886431e2e3bcc9a08eb925fa1e246308a6f1b1e3a4c5a08d3f18a23e2c8f18db91ade38ac8be91a7170242945db8e1320ca114495d84e31ba64af28e2d1c51ca93bce7158db916c245f49a08eb925fa3bcc46c8d8f182a) (q (ReplayFast.packedGroup 3 0x4f5a5e5ceb1179533d686e8cf498af315c9bb4b6fa2fa358c5ca8b6ea6834d045ca8d632341315e62b860a99eb3ac46118cf498af3ac462b8e2a9d6345f49a08eb10c862d846e98de496c32e545b08d6316fe35bc8be9341159a2d0458b8e03183e4d045668c670e224bdc7158c67196e1e0458681ff1d42416465682d30942440c64b84511b894bde97b8c871ca9307e60f8e111ba63ecc8c39065176e3d2c852914723ae425c10c918324c5307e8be8c1f184235bc5ca8b411d62190c78b8e932596489c8fb83990bb646547d893a523ae42b2965cb611ac645f45a08eb10c864b2c90a920b21964f5c7c5522794de) (ReplayFast.packedGroup 0 0xcf518ca2f2c5b78e03268237e462b4cf5979633d459e917d1ac6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040080020000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040080020000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,101,102,106,161,175,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b80,b87,b93,b102,b120,b121]) rfl
