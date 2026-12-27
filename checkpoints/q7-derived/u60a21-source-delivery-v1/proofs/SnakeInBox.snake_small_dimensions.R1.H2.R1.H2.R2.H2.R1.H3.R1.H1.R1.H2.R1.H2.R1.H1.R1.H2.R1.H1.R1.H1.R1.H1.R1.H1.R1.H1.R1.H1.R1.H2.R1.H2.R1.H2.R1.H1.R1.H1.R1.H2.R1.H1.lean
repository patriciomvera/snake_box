import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 38521659407)) (leaf 4424149)) (.fork (.fork (leaf 112706183635021) (leaf 990414902064898750246649167888)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 39058595863)) (leaf 35737953542169)) (.fork (.fork (leaf 4407767) (leaf 55531042086981)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 13745036271621)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 141304224751841) (leaf 125909316690019)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4211019)) (leaf 473443525411)) (.fork (leaf 132505178595533) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4538781)) (leaf 55401045)) (.fork (.fork (leaf 123709622493337) (leaf 46173003905)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1163730740281207899548793618518)) (leaf 629)) (.fork (leaf 464449839883) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141303419314385)) (leaf 134702322458677)) (.fork (.fork (leaf 99515801968661) (leaf 4260113)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4571523) (leaf 461630923525)) (leaf 53332287332425)) (.fork (leaf 58384761) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4243797)) (leaf 80823433846787)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 121510330736797)) (leaf 4301323))) (.fork (.fork (.fork (leaf 673) (leaf 119311441764563)) (leaf 4260161)) (.fork (leaf 25840603750407) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 58384687)) (leaf 4210987)) (.fork (.fork (leaf 132506789404841) (leaf 437468783299)) (leaf 5021748))) (.fork (.fork (.fork (leaf 56367819) (leaf 4555237)) (leaf 841863303177095435342177665044)) (.fork (leaf 473577759523) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 846815668756404478836625522758)) (leaf 5014110)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 57629541)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4227393) (leaf 127007486189767)) (leaf 1188499817268446144018875940960)) (.fork (leaf 631) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 7147429601283)) (leaf 87420906365063)) (.fork (.fork (leaf 4522451) (leaf 871577492225609516479219892256)) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 141304358772959)) (leaf 140204444672231)) (.fork (leaf 91818818592899) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 133606166782051)) (leaf 35737953558581)) (.fork (.fork (leaf 136905372803241) (leaf 4342101)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 52828443) (leaf 990405230067978467210733617168)) (leaf 4325661)) (.fork (leaf 58022805) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4456895)) (leaf 4497955)) (.fork (.fork (leaf 70927023349823) (leaf 141304224768237)) (leaf 4571563))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1044876405701877051850725834790)) (leaf 42336097181701)) (.fork (leaf 85214097530891) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4292961)) (leaf 114912724033613)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4555239)) (leaf 56351433))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1143928535577249675704961974350)) (leaf 469282267927)) (.fork (leaf 58384693) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 2698708711537573147103288501221146424141955106)) (leaf 57088803)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4555255)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53332287348821)) (leaf 26939175854089)) (.fork (leaf 4358501) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 67, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 452637237995)) (leaf 80814775779332)) (.fork (.fork (leaf 31339772813353) (leaf 4473303)) (leaf 55433817))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4374837)) (leaf 4522491)) (.fork (leaf 132503030833297) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 100617327796375)) (leaf 140204578857083)) (.fork (.fork (leaf 57662313) (leaf 141303419248833)) (leaf 4456919))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 67627817787491)) (leaf 103915996749877)) (.fork (leaf 4424129) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 70925010329689)) (leaf 127008023044231)) (.fork (.fork (leaf 623) (leaf 140203907735783)) (leaf 4522419))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4489713)) (leaf 136905372803301)) (.fork (leaf 141303956250817) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 101717107974297)) (leaf 4440573)) (.fork (.fork (leaf 139103322218653) (leaf 4227381)) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4506083) (leaf 34636696870927)) (leaf 455590388467)) (.fork (leaf 101715094462601) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 112705109844037)) (leaf 131407143526567)) (.fork (.fork (leaf 4456959) (leaf 1247920940039705221737177874552)) (leaf 4227357))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 466060649233)) (leaf 106114751766673)) (.fork (.fork (leaf 113809185431687) (leaf 140204577906811)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4342045)) (leaf 4407731)) (.fork (.fork (leaf 4473321) (leaf 137997098901595)) (leaf 4276563))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 447939044063)) (leaf 52231030431771)) (.fork (leaf 53332287348809) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 136905775325399)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 130307497500845) (leaf 58039191)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 53598585) (leaf 45099130993)) (leaf 53330676293649)) (.fork (leaf 448207512287) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4260145)) (leaf 52822711)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4407695)) (leaf 4235779))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 985462537371051437238592258062)) (leaf 85218258313243)) (.fork (leaf 140204713140347) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 124808731320451)) (leaf 86322065793051)) (.fork (.fork (leaf 135805190037703) (leaf 112707257475149)) (leaf 4407803))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4588003)) (leaf 114912724066449)) (.fork (leaf 123709890896077) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 1158785629216065251710269030484)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53795217) (leaf 1228113899115955198962762645616)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 476933612333) (leaf 767577834835439091427274276902)) (leaf 4555235)) (.fork (leaf 83022322917507) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 66527500738633)) (leaf 99517413531813)) (.fork (.fork (leaf 4473317) (leaf 99509896421429)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 55630449)) (leaf 127005875314855)) (.fork (leaf 68727597867061) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 891386950410734484999266664520)) (leaf 53331750412361)) (.fork (.fork (leaf 99516339658901) (leaf 473711993635)) (leaf 4473289))) (.fork (.fork (.fork (leaf 4571585) (leaf 4571571)) (leaf 34637770743823)) (.fork (leaf 747768374289135386171611070478) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1247918824308831417896466317432)) (leaf 68727329169461)) (.fork (.fork (leaf 44964896879) (leaf 117110136348821)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 26)) (leaf 45631544647683)) (.fork (leaf 127007083520135) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 54712833)) (leaf 464718308107)) (.fork (.fork (leaf 44535388905489) (leaf 135805726941411)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4325659) (leaf 4440571)) (leaf 4456953)) (.fork (leaf 655) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1143923699357457876775989264462)) (leaf 68726792233005)) (.fork (.fork (leaf 54663675) (leaf 53762445)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4489645)) (leaf 4342043)) (.fork (leaf 4424133) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 931005867666333557035696324664)) (leaf 56171187)) (.fork (.fork (leaf 4555179) (leaf 70926889590881)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 58384741) (leaf 136904835915945)) (leaf 69823350956087)) (.fork (leaf 57729259741193) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 6 3 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407687)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 22541129293831) (leaf 1010224360840251973481320742936)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 35736342749209)) (leaf 51944013910)) (.fork (leaf 4432411) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 92919001391241)) (leaf 134705812644067)) (.fork (.fork (leaf 4530727) (leaf 1129071441495734758279226654792)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 53926305) (leaf 4292891)) (leaf 112713566560333)) (.fork (leaf 55073325) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53614971)) (leaf 645)) (.fork (.fork (leaf 53330676293661) (leaf 4571583)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4588005) (leaf 4374835)) (leaf 111610833232003)) (.fork (leaf 4260169) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 441898509007)) (leaf 62129454227497)) (.fork (.fork (leaf 4571549) (leaf 56924943)) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 40132468775) (leaf 56875785)) (leaf 53582199)) (.fork (leaf 35738356211759) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4505987)) (leaf 52883652708)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 137996964618331)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4309257) (leaf 78624276406403)) (leaf 4530727)) (.fork (.fork (leaf 56187573) (leaf 4456849)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123709622395033)) (leaf 57645927)) (.fork (.fork (leaf 4227457) (leaf 737863646672391243276268879882)) (leaf 55024167))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 46574649350)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 141304358969585)) (leaf 4522421)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 113810124972175)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 56154801)) (leaf 110512261111943)) (.fork (leaf 4325697) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 70926620958809)) (leaf 139103322218701)) (.fork (.fork (leaf 48051224604) (leaf 1105924)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4440523) (leaf 140200686117047)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4555177) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4473299)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 69827243728991) (leaf 53025075)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 54139323) (leaf 124807791796355)) (leaf 448073278175)) (.fork (leaf 122609976598687) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 95118829920301)) (leaf 137997233119347)) (.fork (.fork (leaf 4522423) (leaf 66528305913909)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 42334217674757)) (leaf 4325755)) (.fork (leaf 583) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 945862961526514563876414799934)) (leaf 4407759)) (.fork (.fork (leaf 4243837) (leaf 53332555702301)) (leaf 4555191))) (.fork (.fork (.fork (leaf 54696447) (leaf 53286355050)) (leaf 114912858317001)) (.fork (leaf 437334549187) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 70927023743041)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 117111747322053) (leaf 33538661785629)) (leaf 4440451))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 30239724216359)) (leaf 74225826193411)) (.fork (leaf 57039645) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 132506252353681)) (leaf 437603017411)) (.fork (.fork (leaf 136901614280873) (leaf 97318389293101)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4489629) (leaf 4473337)) (leaf 4292939)) (.fork (leaf 53332690018391) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4292929)) (leaf 4587977)) (.fork (.fork (leaf 4489679) (leaf 1158785629363652716749034913876)) (leaf 4538835))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 72019286745091)) (leaf 55056939)) (.fork (leaf 132506789388457) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 34638307647519)) (leaf 141304358772929)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 643)) (leaf 54335955))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57990033)) (leaf 752720740753933180650568089616)) (.fork (leaf 1158785629363652716749034520660) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 985452865374135659451705769998)) (leaf 70926620958785)) (.fork (.fork (leaf 58384725) (leaf 1262776220732490710621275799678)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4424185) (leaf 70927023808609)) (leaf 871577492225609516479488393296)) (.fork (leaf 4473315) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 69825498701903)) (leaf 4424161)) (.fork (.fork (leaf 53565813) (leaf 86322064891931)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4538837) (leaf 109411541508227)) (leaf 4358525)) (.fork (leaf 4522497) (leaf 57728185999369)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4260151)) (leaf 70926889607285)) (.fork (.fork (leaf 68725718556701) (leaf 119311441666201)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407775) (leaf 469148033815)) (leaf 123709890928845)) (.fork (leaf 48856629288) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 66524816023605)) (leaf 136905372803303)) (.fork (.fork (leaf 92918464454791) (leaf 464584073995)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 97318390276241)) (leaf 101717107974313)) (.fork (leaf 76425118900227) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 43891023967)) (leaf 69827243532351)) (.fork (.fork (leaf 53008689) (leaf 109410601984131)) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 55220799) (leaf 112706183602251)) (leaf 1084509830362490931463398277174)) (.fork (leaf 871577492225609516479488393248) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4407707)) (leaf 455456154355)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 58384737)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 881482221023039860632889884708)) (leaf 136904298930377)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4555257)) (leaf 105015642742935)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56695539)) (leaf 569)) (.fork (.fork (leaf 461496689413) (leaf 4571559)) (leaf 58384727))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 123709085556937)) (leaf 56892171)) (.fork (leaf 747768376060085868192602570766) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1208304440340565946931072008296)) (leaf 434515632827)) (.fork (.fork (leaf 56548065) (leaf 4555261)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 470893077275) (leaf 443375084243)) (leaf 822024830477183337389646970892)) (.fork (leaf 123709085556881) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4522393)) (leaf 121509793849421)) (.fork (.fork (leaf 137997233119323) (leaf 123709085573321)) (leaf 55777923))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 53331750395921)) (leaf 119309428007063)) (.fork (leaf 47830836371463) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 128108474425541)) (leaf 4309265)) (.fork (.fork (leaf 17043571204103) (leaf 12644987756547)) (leaf 4268551))) (.fork (.fork (.fork (leaf 475054334761) (leaf 55237185)) (leaf 58384685)) (.fork (leaf 57613155) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 135805324288227)) (leaf 98)) (.fork (.fork (leaf 4587981) (leaf 57432909)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53221707)) (leaf 452368769771)) (.fork (leaf 1223161534422098876556561989742) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 43433863553039)) (leaf 4301323)) (.fork (.fork (leaf 42334217707533) (leaf 18144022454287)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 66524279136309)) (leaf 66526426882133)) (.fork (leaf 4407711) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 132506789388489)) (leaf 58006419)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 103916265447477)) (leaf 4555199))) (.fork (.fork (.fork (leaf 49796268086) (leaf 141303956119769)) (leaf 69827243728959)) (.fork (leaf 85214231748619) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 226)) (leaf 4243763)) (.fork (.fork (leaf 131406606491791) (leaf 4440501)) (leaf 4571535))) (.fork (.fork (.fork (leaf 460020114175) (leaf 841863304062557166928214507588)) (leaf 133605897429091)) (.fork (leaf 53823291506) (leaf 4456863)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 132506252353741)) (leaf 4391267)) (.fork (.fork (leaf 4334095) (leaf 633)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 114912724066501)) (leaf 250)) (.fork (leaf 53959077) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 475188568873)) (leaf 44533509398537)) (.fork (.fork (leaf 4276601) (leaf 69827109511223)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4522453)) (leaf 4473241)) (.fork (leaf 128108608643271) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 127004935774343)) (leaf 45501833335)) (.fork (.fork (leaf 140204578660475) (leaf 136904835899561)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4571561) (leaf 4571575)) (leaf 4391287)) (.fork (leaf 4276533) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53328528793617)) (leaf 4227373)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 106115557138605)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 455724622579) (leaf 57072417)) (leaf 87421443301511)) (.fork (leaf 4456905) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 67627683438643)) (leaf 55253571)) (.fork (.fork (leaf 4440475) (leaf 87421711769627)) (leaf 4342113))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53332287299657)) (leaf 4456943)) (.fork (leaf 4497955) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4555249)) (leaf 29140078370853)) (.fork (.fork (leaf 469013799703) (leaf 47380054034)) (leaf 56859399))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 107212249784323)) (leaf 926053502972486242928262037558)) (.fork (leaf 1188499817268455153417153937504) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1238016210762704572061983604852)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 141304358969569) (leaf 4276581)) (leaf 58384695))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1109271653573455062323789299776)) (leaf 4456945)) (.fork (leaf 473846227747) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 99513654517813)) (leaf 69827243729007)) (.fork (.fork (leaf 4407791) (leaf 55040553)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 452503003883) (leaf 762606125262424593148619816980)) (leaf 140202833862815)) (.fork (.fork (leaf 57729796874249) (leaf 4407779)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 132504104607917)) (leaf 138005018599603)) (.fork (.fork (leaf 62125695672361) (leaf 54843921)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 87421577420827)) (leaf 653673446877058986333161201670)) (.fork (leaf 931005867408065628105368862776) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 467671458581)) (leaf 24740152582149)) (.fork (.fork (leaf 107211712913411) (leaf 69823216607263)) (leaf 57269049))) (.fork (.fork (.fork (leaf 42817151055) (leaf 136904835670185)) (leaf 4210999)) (.fork (leaf 4522431) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1025081454921766890906921844766)) (leaf 53332690001951)) (.fork (.fork (leaf 64328477483107) (leaf 140200551833759)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 673482905652448238364382052364)) (leaf 4210991)) (.fork (leaf 130) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 95115071168557)) (leaf 51129237069845)) (.fork (.fork (leaf 4440533) (leaf 4505991)) (leaf 58384669))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4358523)) (leaf 4588001)) (.fork (leaf 641) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 72019286777859)) (leaf 132505178546321)) (.fork (.fork (leaf 457201197817) (leaf 112713163448397)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 54352341) (leaf 454113813233)) (leaf 95115071070253)) (.fork (leaf 99517816021045) (leaf 136905775554793))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 4465183)) (leaf 54303183)) (.fork (.fork (leaf 4292909) (leaf 22541666164741)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4563499) (leaf 66528037642341)) (leaf 445254361817)) (.fork (leaf 110511187435657) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 140204578824415)) (leaf 443509318355)) (.fork (.fork (leaf 70926889607261) (leaf 657)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 85221748859011)) (leaf 473980461859)) (.fork (leaf 121506572230797) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 54893079)) (leaf 123710025162959)) (.fork (.fork (leaf 18143082831881) (leaf 138005018534011)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4506095) (leaf 451026428647)) (leaf 136904835801289)) (.fork (leaf 4235779) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4211043)) (leaf 52229017165851)) (.fork (.fork (leaf 444985893593) (leaf 34637770743847)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 58384671)) (leaf 990414901474535384244131266576)) (.fork (leaf 16079734143533146123) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 679)) (leaf 39033266823171)) (.fork (.fork (leaf 7194383321030331514884) (leaf 119311441272983)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 140204444672215)) (leaf 141304224555201)) (.fork (leaf 4588027) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 1188499817268455151218130681952)) (leaf 66526426865737)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 7129)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4374827) (leaf 140204578889967)) (leaf 136901614280857)) (.fork (leaf 55530505150469) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 134702322327605)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 140202833862871) (leaf 950815326183454880137059500096)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4424189) (leaf 139103322218709)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53332555767837) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 42280214599)) (leaf 4440531)) (.fork (.fork (leaf 4473267) (leaf 99517815234611)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 43756789853) (leaf 105014032031887)) (leaf 599)) (.fork (leaf 4227429) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 42951385169)) (leaf 54494462076)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 120406926254107)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4325757) (leaf 22541666164743)) (leaf 55958169)) (.fork (leaf 123709622509721) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 70925010280481)) (leaf 4587989)) (.fork (.fork (leaf 4456839) (leaf 138003542139035)) (leaf 4358465))) (.fork (.fork (.fork (leaf 4538769) (leaf 4407755)) (leaf 25839664226311)) (.fork (leaf 101716973658265) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140203907735759)) (leaf 100615985488007)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1049843277800703140339202981928)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 601) (leaf 1109252612881106658073752371264)) (leaf 53332555767885)) (.fork (.fork (leaf 443643552467) (leaf 841863304062557166928214392852)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4424137)) (leaf 68725718556749)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 836910939368709853920291733522)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4227369)) (leaf 4571547)) (.fork (leaf 140204578824383) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 85218258280459)) (leaf 139103053652125)) (.fork (.fork (leaf 120407060602907) (leaf 4268551)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4506097) (leaf 35738356146207)) (leaf 67627683438675)) (.fork (leaf 4358441) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4374811)) (leaf 35736342749201)) (.fork (.fork (leaf 4292907) (leaf 54499815)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 48453926946) (leaf 445120127705)) (leaf 132506789159081)) (.fork (leaf 4243835) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 50467438656)) (leaf 56531679)) (.fork (.fork (leaf 55614063) (leaf 57219891)) (leaf 4309293))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 85222151577731)) (leaf 4407719)) (.fork (leaf 4588017) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4391293)) (leaf 58384717)) (.fork (.fork (leaf 55528894341157) (leaf 4489631)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 92919001325703)) (leaf 4571537)) (.fork (leaf 4210975) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 455858856691)) (leaf 58186665)) (.fork (.fork (leaf 453979579121) (leaf 4465183)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 58384681) (leaf 1084509830141125496230477217846)) (leaf 58383297)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 16084238292916330507)) (leaf 136905775440087)) (.fork (.fork (leaf 14844279480323) (leaf 44535120011273)) (leaf 56711925))) (.fork (.fork (.fork (leaf 4391269) (leaf 577)) (leaf 4473301)) (.fork (leaf 1163737994057491022556762914902) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 58384719)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 35738356211743) (leaf 23641312026627)) (leaf 4522465))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4407723)) (leaf 4407743)) (.fork (leaf 66527500738601) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4309289)) (leaf 46732801122309)) (.fork (.fork (leaf 58203051) (leaf 118207768879239)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4292989)) (leaf 1049843277800734667185996464168)) (.fork (leaf 112711552868493) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 136905775440055)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440525)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 56679153) (leaf 1257824460501553204927940493436)) (leaf 66527500640329)) (.fork (leaf 52212482138) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4456951)) (leaf 4260193)) (.fork (.fork (leaf 4276565) (leaf 85218258296859)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 122) (leaf 457335431929)) (leaf 727958917284696619459446849542)) (.fork (leaf 101716973494325) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 432904823479)) (leaf 72019286728707)) (.fork (.fork (leaf 67626206978075) (leaf 26940249612297)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4440477)) (leaf 131407277777123)) (.fork (leaf 4374813) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53385567)) (leaf 98416693764227)) (.fork (.fork (leaf 34636696870935) (leaf 132507057823917)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 16084304263614980227)) (leaf 112707257376845)) (.fork (leaf 935920755438411884356153589818) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1138976170883411369896697168012)) (leaf 53778831)) (.fork (.fork (leaf 105014032031895) (leaf 4309347)) (leaf 4489627))) (.fork (.fork (.fork (leaf 55450203) (leaf 119311307448473)) (leaf 53942691)) (.fork (leaf 4538777) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 30239321546759)) (leaf 43432789811215)) (.fork (.fork (leaf 57105189) (leaf 4489665)) (leaf 4506023))) (.fork (.fork (.fork (leaf 4325685) (leaf 4325653)) (leaf 4260129)) (.fork (leaf 4391247) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1134023806189564056888371396682)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 57056031) (leaf 4325715)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 708149458509379421723259224078)) (leaf 40134925950983)) (.fork (.fork (leaf 45636067449) (leaf 95115071037483)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4407683)) (leaf 40134925950981)) (.fork (.fork (leaf 4210971) (leaf 132506252353737)) (leaf 4309291))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4538849)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 26941189365801)) (leaf 615)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 443777786579)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 44531361898505)) (leaf 436126442177)) (.fork (leaf 114908697059465) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 141303956250849)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 127008828317795) (leaf 1188490447982663666200514658400)) (leaf 4522493))) (.fork (.fork (.fork (leaf 4538779) (leaf 2163392811492445440261135065858036871672676356)) (leaf 70926889394241)) (.fork (leaf 841863304062539150880236142612) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926889607277)) (leaf 132507057627309)) (.fork (.fork (leaf 53017886822) (leaf 35736342732825)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 50064736314)) (leaf 4276521)) (.fork (leaf 128106594902153) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4555259)) (leaf 48934106603603)) (.fork (.fork (leaf 647) (leaf 4292941)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 625)) (leaf 4596271)) (.fork (leaf 101716972740661) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 118210990497927)) (leaf 53331750395977)) (.fork (.fork (leaf 51407077454) (leaf 4588033)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4260137) (leaf 127008828350631)) (leaf 931005867666333555936184696888)) (.fork (leaf 121509793800269) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 85214097530899)) (leaf 70926621139049)) (.fork (.fork (leaf 50601672770) (leaf 53975463)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4292987) (leaf 139104664461493)) (leaf 4440493)) (.fork (leaf 4432411) (leaf 4456855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4211027)) (leaf 121509793341517)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 125908377215173)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1049828770395719859609753681960)) (leaf 120407194820635)) (.fork (leaf 4489725) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 127008962797667)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 70926621024345) (leaf 70927023824991)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 103915728511021)) (leaf 4391251)) (.fork (leaf 136901614297269) (leaf 1104319288916514748262167855166))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54155709)) (leaf 35737416605737)) (.fork (.fork (leaf 4489697) (leaf 66524279119897)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4292893) (leaf 76424849481731)) (leaf 123709622509769)) (.fork (leaf 70927023825015) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 123709085573325)) (leaf 119307280490633)) (.fork (.fork (leaf 44) (leaf 747768376060022817247728025614)) (leaf 4424141))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 15971647750865510403)) (leaf 671)) (.fork (leaf 4506001) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123709890863261)) (leaf 54532587)) (.fork (.fork (leaf 4424177) (leaf 68726792429613)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 52642485)) (leaf 121510330736837)) (.fork (leaf 136904298930329) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4440541)) (leaf 124808194449539)) (.fork (.fork (leaf 575) (leaf 51129505521691)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141304224686305)) (leaf 91819355463811)) (.fork (leaf 46734143692805) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 119310501748873)) (leaf 457066963705)) (.fork (.fork (leaf 53205321) (leaf 29139004465157)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 51809779796) (leaf 67626072694811)) (leaf 653)) (.fork (leaf 18143888236565) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95118293082253)) (leaf 127008023060679)) (.fork (.fork (leaf 53330676293663) (leaf 112705378295877)) (leaf 4374825))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4522395)) (leaf 123710025162911)) (.fork (leaf 665) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 683387635040034771392100712452)) (leaf 635)) (.fork (.fork (leaf 70926889525313) (leaf 72018481422339)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 133605898084451)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 136905775308983) (leaf 4473257)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 29139004497941)) (leaf 99509627953173)) (.fork (.fork (leaf 124802288099427) (leaf 58384705)) (leaf 172))) (.fork (.fork (.fork (leaf 57285435) (leaf 4325753)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023611969) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 460154348287)) (leaf 35736342732817)) (.fork (.fork (leaf 4374801) (leaf 4260167)) (leaf 4506089))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 727958917284696616160911966214)) (leaf 122608365592731)) (.fork (leaf 137997098901619) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 140200686117023)) (leaf 4522397)) (.fork (.fork (leaf 4243795) (leaf 931005867666333557036501762104)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 58219437)) (leaf 56138415)) (.fork (leaf 4555201) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 116008879808643)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 53332690051161) (leaf 141304358904033)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4506029) (leaf 40266702889)) (leaf 130304007577645)) (.fork (leaf 22541129293829) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 100615985504407)) (leaf 4489643)) (.fork (.fork (leaf 136905641205941) (leaf 4276569)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 130306155323469)) (leaf 4260105)) (.fork (leaf 56908557) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1084492905179650891422031331382)) (leaf 141304358985975)) (.fork (.fork (leaf 4571573) (leaf 4506057)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 4489723) (leaf 140202833862863)) (leaf 85214231765019)) (.fork (leaf 4227417) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 55974555)) (leaf 4555181)) (.fork (.fork (leaf 53332689936415) (leaf 585)) (leaf 4276579))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4563499)) (leaf 135805190037671)) (.fork (leaf 136905372803273) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4506027)) (leaf 123709622493385)) (.fork (.fork (leaf 44535523156041) (leaf 5021876)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4227425) (leaf 139105067032699)) (leaf 46843117578)) (.fork (leaf 4473319) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 137997233135739)) (leaf 54876693)) (.fork (.fork (leaf 4391295) (leaf 110512261243017)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456857) (leaf 43435608825863)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4211023) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4571565)) (leaf 139100905971885)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 138005287166179)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 69827243663455)) (leaf 461765157637)) (.fork (leaf 118208171548823) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 478275953455)) (leaf 69823350956063)) (.fork (.fork (leaf 95115071037453) (leaf 106115288703129)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 649)) (leaf 53331750412365)) (.fork (leaf 138003407855771) (leaf 122609976631495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 112706183602245)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4325683) (leaf 4366867)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 66526963769429)) (leaf 454248047345)) (.fork (leaf 120406926319643) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 53332555735117)) (leaf 4342025)) (.fork (.fork (leaf 464852542219) (leaf 56515293)) (leaf 681))) (.fork (.fork (.fork (leaf 653673446877058986333161201668) (leaf 4424089)) (leaf 4424093)) (.fork (leaf 4424105) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 57596769)) (leaf 4506061)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4374849)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 4243741)) (leaf 134705544077493)) (.fork (leaf 57727649128457) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 57809787)) (leaf 639)) (.fork (.fork (leaf 35737416622125) (leaf 49259331630)) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 46734412161093)) (leaf 470758843163)) (.fork (leaf 1059748007188411278803332268172) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac418e814d18fe15441134d1593d619d41644d13944a344c5888b13130a147c04784c89a27336449b81111076023c4c28b170a3d33c666d8ad3053606a439e8ce69a2334246868d110af629642fc88f9018e33a45508277011e33c428f8b49185a0b12678c6d50af629642fc80c711f233c2688cd0d1a1223e42bd80c7169a2d4c687c2c518521a02684c6d51a1b08d445d8277144a342c6868b13162e3422686cd0d05ea1eec45d836504ee29f40478bf90a3d343608884c9126e3364588898517e62fd428f8a7d0d4a0d943dd4d0b962a2c64684cac519b22614683c83b126d34165bf8a849a070c441fe84849a0315444214cff88f60e7409287d51596187c0738a030206249a67dc47b186a30bc67d4cfd927a190c4da884319e533ee57380390cd633e63408b49058933de226851e99eb063c26886a70aa233ce2028c79044d33c63408ce918662a8428f8277011d33be13c807099d7287c6754ced8d4233ae3e8846099d333a45a48b51058a30ac53e4ce98d0230a461882c5169629f2673ccb7197633962398bcb0fc5338e5e68bd119c311cc65a87e299bf292466ec9cf19b72b4c1c24cd98e5e185a66bc7430b3933561c5859c99a7238c2ce4cd183561672667c9d30b39333632d859c99971f742ce4cc988de1672663c03f0b393316548859c99871c042ce4cc184c2167265fc59d1426076a65ec59d05ba076a65dc59d0962076a65cc59d123e076a65bc59d03c2076a65ac59d0792076a659c59d09062072658c59d01962072657c59d14be2072656c59d0db62072655c60d0d1d32a6124868e994f1e443474ca5884e1a3a651c0670d1d328655d868e993f259c40e4c9d8bde207264dc22910393266204881c992f011440e4c9595322072649c709103932461ae881c991f22b440e4c8d8a762072645c82d1039322625c881c990f03fc40e4c858ede2072641c81d121e12b2640c81d058e12b263fc81d102212b263ec81d150212b263dc81d0dea12b263cc81d112e12b263bc59d03fa03ca63ac59d07be03ca639c59d003a03ca638c59d15e603ca637c81d10520f0a636c81d096e0f0a635c81d01fa0f0a634c81d124a0f0a633ca3d0d1d3196198868e98c7220c3474c618a121a3a62fc14f0d1d31764ba868e98b7180c3474c5987fe1a3a62bc68f007a0b5a62ac68f0dfe0b5a629c68f114a0b5a628c68f0a5e0b5a627c68f02da0b5a626c68f132e0b5a625c68f0c4e0b5a624c54f01e5311e0c680f2988b26cc0794c438c8203ca620c27b01e530fe3e080f2987b0f8c0794c3b892e03ca61cc0f314e6246261bc0f3067e246261ac0f30a2e2462619c0f313062462618c0f30c1e2462617c0f304962462616c0f308522462615c0f300d22462614c0f3157a2462613c0f3105e0f0a612c0f309760f0a611c0f302020f0a610c0f312560f0a60fc7530d1d30761cd868e983723dc3474c19878615e40794c17878606dc0794c158786278c0794c13878619a40794c11821e0f0a607c935078530362db83c2981707fc1e14c0987c20f0a603c01f0785301657a83c298071d941e14c0187520f0a5ffc90507852ff61e1897d00012fee1e1824300012fe61e1842100012fde1e1806100012fd61e1872500012fce1e1837500012fc627a81da97df257c0ed4bed8bda076a5f5c22503b52fa620181da97cf2a5c0ed4be58e0a076a5f1c35703b52f8617181da97bf209c0ed4bdd896a076a5edc1db161216725ecc1db0eee16725ebc3bb03b52f560ed8a050b392f4e0ed82cd0b392f460ed84a50b392f3e0ed8a890b392f360ed834f0b392f2e0ed889f0b392f260ed88bd09592f1e0ed854b09592f160ed818b09592f0e0ed89b109592f0622c82d6977f028416b4bbd946e0b5a5ddc6b505ad2ee616184ac976f12b428e881c976b12b430a881c976709442564bb1895a0a3c40e4baf83b6054448c4bad83b625dc48c4bab83b6181448c4ba983b608ec48c4ba795ca0b5a5d2c19505ad2e8e32482d697430a0c16b4b9f8f8e0b5a5cec45705ad2e6e35782d697330bfc16b4b97908e0b5a5cac2d701021a3a5c9c2d7142a1a3a5c8c69305ad2e3e16b82df0d1d2e3616b88230d1d2e2e16b80f70d1d2e2616b85a30d1d2e1e16b81e30d1d2e1616b80090d1d2e0e16b8b070d1d2e0616b87750d1d2dfe16b80e90d1d2df623e82d696f7162448c4b79838624625bbc9f112312dd615d891896e7124c48c4b7181b224625b7ca6d12312db6373891896d7108c48c4b6980c624625b3cab712312d96393891896c70ddc48c4b6192321f2c0794b5f9232027c0794b5d923228d40794b5b8d6624625acc919109603ca5abc919023603ca5aac9190b9203ca5a9c91907da03ca5a8c919004e03ca5a7c91915b603ca5a6c919072203ca5a5c91911ce03ca5a4c9190ade03ca5a3c9190a3200025a2c91902ba00025a1c9190c2600025a0c17d05ad2cfe4d282d6967b18cc16b4b3b84da0b5a59cc7af05ad2cde22182d6966b000404489189667000450d89189663000434e8918965f00041758918965b114c0004b2b81320002594ca2d00012c9e3548000964b1cfc0004b23870e0002590c8e100012c7e000895707852c7600085e507852c6e00088a307852c66000899507852c5e000862507852c56000843b07852c4e000807d07852c460008a0f0785) (q (ReplayFast.packedGroup 6 0x138c3ea8acb0c3e039c50181030f5a08ac2f88631097a20c41dc85951026127c44c8165086e01d40d18655148e0c2c01c875508f629640a485f919d226b467b8a7d154209dc72b82e69d4b05dc04289c108ee3a8e4a288ee9d4335bc05c4e9f8b0e077274ec86306793a6e71a87689d3310cc4154e97877a25c274ac5050295396660e8e589d2736340eb4e9183ae0ed2747cc81044d3a3649381ed1062244a741ce83162226142648d1109c61f54565861f01ce280c08189269d172f6421f4e899b1e31f41d88769067229ac44385e71b0a304c60b8c589a33343468c875514fa30c43404e878b36300c1694e85974e351453282449d07336449b81111a22138c3ea8acb0c3e039c5018103124d3a0670f8a7c9cff1f544938acb0206187c50180e69cfb2fcc28f4e7b8bf21fc41624e79852639de565861f01ce280c73ac103124d38be7178b0e9ce737d422584c5058a010c5d38d450f7a0912738cdef05ca25ec6c481709cdf0ed46c68daf035e0b4a736c3c51caa073a735ca6b0ed219fa734ce4b12e1399e4f787f49ccb363c6e6832f0dba0ed40428c5b1b5e00b434b8e6385a6021c3bd88630f5539860608e5f87ce0efa72ec37d1cb70f3c0b189869a1736d448b4cf7963633dc6854ce9873a1c4c20a85f914b21fc43aa8ce89cb31be40e74e5797ee2fec6894e5593de07ca729cc1d195613141a6887a9ca3256c2c380b49c9f38f443d4e4d828e2162725c3bd161d39264318a5a9c8f36f422787bd105619fc2a980429c8b052c282861a9c87081449d8a6b0f361582720c3e708c938fe4f783ce9c7b296c4318b049c77161c2d54e398df221ea71bc33d1c6b218c1114e338f36261c53589ef12760f3c1028d990cfd38c63748e2f877a005a716c3d70a0a003a715c2d31c5319fc713cb0f077a2bea68ecbfd17f629f458d8b511a16147c68e844d19d226b43aa8e230e25389602487ad081a0b9c5fb8bfb1a26072c13b8d3109c61f54565861f01ce280c08189269a472d245a5868114fa1d546914e2394b217e2710cd0d0af6138c0e54e1f954209da684c1cb129a06e46844e1d98fa32042028227136a045a70dc473063a336c70cc31107f9385e70587e29c2b0b9c680cc7d19023402709c29b06220ff424285ff12c938462768e0f8cb211ca706c22b017a23bc4a287cf157e29d42c686431a5213441d784990856194426c87490fd204f41734e0b95a61cf266dccdb0351337666e80b29c1323e46844d0d818e3432703c72f138d38160578a409c071afc1834e0190a613726ffc121129137f62eb82189bf70fdc01a4df995c61d3a6fbc39911e937d62bb81b29be7277c3334df1854e1fb26f7c479018537b652a86ce9bd70c8c4394de989fe050a6f3c40f0095379654e870e9bc70d844594de18a8206026efc9a70c69377613887b49bb7111c0464dd9821624ba6ebc5b303f13756577875e9ba70e944804dd193d619d26e7c2b71001373624680d29b9715fc6754dc9837a33aa6e3c9e719d537163368cea9b870abc6754dc18ff633aa6dfc72f0f5136f6675845f0d1d36ee67580ab0d1d319e6338cea9b73174c6754db7842a33aa6dac3f319d536ce0188cea9b632b7c6754daf8e9633aa6d6c39719d536ae4788cea9b5315d46754da7836233aa6d2c2ed19d5368e675883319d9368667584c119d9367e675810719d9367667585b119d9366e67581f719d9366667583db19d9365e675801919d936566758aed19d9364e675875d19d9364667583a319d9363e67587d90d1d363667584690d1d362e50c8cea9b131a646754d8785d233aa6c2c72f0a1e0f0a6c1c78319d9360620c8cec9aff014c6764d7d954a33b26bdc71719d935e61b48cec9aef33b401b82d6974f2e9c6764d7599da1d4416b4d7394ae33b26b8c6d119d935be43a8cec9adb14046764d6b828a33b26b4c96d19d9359e1188cec9acb10446764d6399d61d846764d6199d60e9c6764d5f920633b26aecced0b0a33aa6adcced100633aa6accceb091e33b26abcced01aa33aa6aacced14d233aa6a9cced0dc233aa6a8cced156633aa6a7cced05560b5a6a6cced0fe60b5a5becb7d19d9352e67682c119d5352624d8cec9a8f03846764d4594ee33b26a1c88f19d9350652a86cf01d934fe36685730b9e1f3c146894502ee23bc4bd8d3d88ee021267fccff029134ee43582e69a7310fc2394d37802e34d61de855c99bf337c66d8ad30076178c188831d053606a439e8ce29a3b0e745fe8bfb17ee34643f88a7d0bf22c6c68587131a3a147a698cd091a1a15ec47c8a59018e17e45508ce89a672594375858d1a52320c6408c7d0bfe12146998cdb15a6337c6418c81053606a4692873d06b6338c24c831d075e178c26882b1029a34c2699c31100760ff4158831d029a2ec4680c4051a02089a698c551044d34a649e8c811a5134be15387ed18d631bc4a04d2d84fa089a695c93d1a5326d41134d2599b62b4c5e98bcf053606a439e8ce09a4f34345ab8b55169e349c5aa8b4f1a320b146148c2d1a4a1a02693ca7d185630c416286810eaa031a692cd130eaa09dc691ca591a4317e45504d1f99b224dc5628b5916ae01bc21889850a3e29f441d84151a3b26b42264d1b9656096a68ccd0d073a031c3f887550bf21a045508c3304ee344a68bc6430bfe12145d8803b07fa) (ReplayFast.packedGroup 6 0x34446c68c5f054213241b5898512e223742488b0f1d213c1e2158f069f4302f44778945075e126421589c102ee194426c874905460214172898d1b7a3df44db8dc912b604cc278833914d603e419e879b1d9a3cf43ef80729f3f0b9c6948ef09f3b2d3c5a486eb14ea10ac1ad8651186a136434089270e9238243f484e3027a1f543188acb10623b5e76b85249f3734241728dc9124e20c42ca849f0a4a2b2c14983b5035e2ae419e8a6b044639c27cccdbd136e37244ad4f978cc621ac0bd8b49186a30dc61c8681124e382434d84e307721f544098acb0692149403a849f0caa272c2ca830b076a20c46918d8d0c6209dc09e8d1313b6237404282a11b6a0c644c68f9594163e040324ed98a4a3b644934f9391de11da7c8c3af0ece1264021842b048227040bb4f8f9e363e32758cba716ba3ac27c6cf8d1a7e10327c6c2e717ee3a0c3d68d3f00913e2e67a8cfd1dee3d0c1ad4f898abe213a77ccef901793ac6311852d1d613e1e3f18f8591be1f6a7c1cbc3178e00127c0c0db1eff058c1e24f7d9b7a1f3c4e08abf02ee29d47718dc90ece17ac0218491136e0c5c4ad4f0d8d9a15cc2e780a70e560d042c6890914ea010c55f87cf051a251408e817711de099c77184771e193dee24c842a9ef336246e580a506aa2a6c7bbcded1d9939de73b8d089eeb0ef43744f4397a232e465e84730fc63d0c4b24cf3911a27e45d88cf317a23dc42c68a7506b632e465e84730fc6259446f87871ee71f6c530895511fd33ce10387c304fa045c6794f719eda13b43ad8485176233f47b7c5ff12c93db62b5846b0cb2237c6714f0d844602145358acd1e193dae5d38b5d178219cc7b4cb91048a18ac3df85109ecf13b4670c46b0cb2237c6704f659c8210027b1c2b90d8d3ae66c78eb89ec3379c3c74f5f9e26337c05e88ef128a1f3c55f8a7500421d9c24c86a70856101432889c109b205dc3a482a3010a01dc7a5ca171e953d761de8a309e832e9c5ae8609087a3ac2709ce13063a32dc7a089649eb7384c18e8965196e3d062ff8f4108e53d662af81769eaf0a8c3a484d90abe09040bb4f5586161d527a9c1771ea302142af82a309b21d22768ccbf1da20c727a7c7670dd53d362af84d89e97363c6e588ed1d713d2605e88ef128a30dc61c8c75197232f423987e312ca382c32c84ed0eb612142ff8cfd0b1a1bac21589c11dce05dc2008223067229ac443819f1b1202946078d849e8f218c3cd4eef8e923bba73cce791a113d1615c8a6e9e7f31d465c8cbd1e7e11cc3f1896519fa3d0e70585ff1e83196424284ed0eb53cf605e88ef128a1f3c55f8a75075e1d9c24c8043085619444e084d902ee1d241518f3c9e7f02f447789450f9e2afc446858d12121bac021842b0ca2270477384d902ee088c3a48a6b05460cf479ec08505ca3c9279dc7870f853ce624285fe9d7730dc61c8eba9e6f37ec23a8f35921a35ec05c4ebb9d76072a73ace7514053cce789889d02d2010c04280210546126477f4f319b7a256a73ccd0b1cf20ed2685cd8d1a153cbe05e88ef128a27040bb865109b21d24151808505ca2ae4445833d067229ac58182231dce32c46424f2d886a3cae1f383009e530c2c0b28f2780ea1952792c98d048d3c8e0b28f2180ea272a676cddb19d93c7e535849109e215744ad8da30d713c766f881309e3729d455f4ceb98de31ac6348bfd17f61b342b985cf014e1cac5a7858d1de23aec1ad834114ea242455f80430f9e0a344a2817711de3b8c23b8223010a29ac4c68f0c9de31634375842b0ca213643a48c6f18d631a405e8ee7054623bc1118085128a29ac3e7833d157e091c446898d1de133b622487b719da054c6754f199be2088278bcd29085616343754f1595f23c4e17d8cdf831e3afe75f82b10076337c67883109e23359430c4f0f8ca213643a480bd1dce0a8c4778223010a2514535816913820cf40bb82e5048d3c3619e82469dcf02f44778ee712893c2e6fd865c9e1310ac3188f078ca204f426c8f058e921fa2781c47b073a0c2c76dcedb0ca93c0668b84d09def02f447789450f9e2afc53a83af0ece1264021842b0ca2270426c81770e923bda77fc74908563bf632884d89df73a5c3744ef991de16344a286eb0f9e10ac55f86511382223426c817712121d240218ef78546107c0424ef58e920fbc7774ef39a563bc648480429ddf0a8c0424eed87fa337405c4eeb94ea1d9c0214ee993de21f2773c651138213640bb87491dc60a8c17280849dcb161c3944ee3952a368c3814ee1986a348c493830b0d36158c1dc84371dbf204c44c4edd94b215ec27189cb1db701d449381651db320c476bc595093d3b565a48c350d02249c704883109c616544e58ed3893e059403a4ed1997211cc681c96519b6340c2ff4e779cee0a4a767cdbd18ce08f2766cc2718de31d465881e49d97045c4fc4e5d9d6a2d3c3d6826b1d8e20ac1ad8c671cb93b2669a82569d8f2d2461a8681124e382408184e31d8b280c761c7d501ce187c5654ec19086163275fc14d12c93af61f383b09cbb29d43b38043113a2ac472e867e9d772d2461a86811d4e249a75cc08715723a743d54eb798fa0b9c0e585f10f5a3a0a75aceaf0b5a249a759cba716ba25fc3d38eb1848a28a45c84eaf8d0a3ab654182591d571ccc2318d089d532b144c24ea79c12))) (q (ReplayFast.packedGroup 6 0xd6c113855109a20ebc24c842b138205dc36e865109b21d24151808505ca213c13388d71eb615ac0ec8b251b9a35344b285ff090a3cd466d84731f4237b47be4f358eb602f44778945138205dc32884d90e920a8c04282e5176a0c441fe86c3063a32c4773822314d60cf455c8dfb07de3cd27afc04300421d9c24c84d10856154432889c1044e136442781770e92099c4b282a31a2e021418882e50aca258466d824708e60cf46e48a6b044639c2748cebf169e3b441ad8b151d223c4c66f80bd11de25143e78abf14ea00843b384990d4e10ac20286511952213c7af82669d23010c7488c7f176633d44b2831d14f617fc14e8485140e0ff46a0831119b611cc6558fa09d233afc05e88ef128a1f3c55f8b4f1da20d6c53a858d19ea089c1d785510932210c2158e910809309e7b5886d065e1b746e68b4f017a23bc4a2864309a238541d787cf157e373c6138b4f017a23bc4a2864309a238547878f9e984f0d6c53a84990b1a1d9c2158d291a56010c3288c7f09b2213c3a482670546235c04289611e7a222c19e833914d6221c23280f90602088c7738c271bda07946f8841310b2254460c8c951b0a2a6c1f54f97974e2d745a78b23164a2c845898bc10ce63e5c1224fad92c201927d5ccdb0fc60c4465d8e0f863a3ea64b28f9987fa3ce2784cf771dcd3a4665480bd11de251432889c109b2213c0bb874904ce0a8c46b8f4b01093e6e5ae8b4f164a2c845898e8514ca3e5e304851106260a744c080551ec21532787cc75169e02f447789450c86134470a83af01be09346948d2b03960b9c78780430ece1bac215865113823b9c26c884f02ee088c3a4826714d60a8c19e808505ca15944b082469e1f249c61a8c39186e3c3c3a487e9054604f40428631131a3b5441883b50b2a3634150849f02ca01d432a830b1a4609dc689831911ba01946da8f65892a3a7c5054f0f98ee31d463981a1060a00bc26c86bb0abe099c0bb88d71e1e18c409e89db010a0b944b08ee31eca2162787c927186a31dc6398c39186e3b5441883b50b2a127c0b280750caa0c2c69182771a2602dc46e885908ca0ce41df8c5f1a1538561d787cf157e31c41ad8a7509321d9c2158043138216d40bb4f9f98ee31d463980bd11de25143e78abf111a163448486eb008610ac32889c11dce136442781770802088c3a48267067229ac15188d708ca0cf43cd8085024e01cc172809515713dae05e88ef128a1f3c55f8b4f042617445918b211a9a3dac5c18bc1177e3d04758831319e6224c5d94f6b95fe02f447789450f9e2afc5a782130ba22c8c5908d4d1ed63afc57f80bd11de25143e78abf174e2d745a7821311020cbc36e8dcf16462c846e68d4d16262c445bf8a8509420b2c343831308da0a743048af10d121bbc2d282451d0a37d43398f9f17622f0c5e48bd119ea357c1d78d611de233f47a181cb06b612642158651138213640bb87490546021470a8ebf05ca2ec467a83af169e33f47a1835b093210ac32884d90e921fa47ce8767008604f4318898d1e1e15444218405195234245d884051b963ae401683b51db20a4a787cd091692089c49388310b2a127c2928acb0faa0a4c27183b51a2238240d784c90d022ae44c2888b11ba0c6429e83391072131a7cfcb4f162a35045eb8f9f1da23c3c5a78ed106b62ecc0e58b111e663e5c7898ebf017a23bc4a287cf157e29d401087670932134421585510ca2270411384d902ee1d244b287e90546345c09e8085062218c466d8f9b08e53e5e65280431e2a3afc79982bf049a0684182802f1f2e13442a8822712ca345c1888cdb08e636f44db89271d222b2c292849f0b2a20c4318813d0fd2276c3a4808509b21f942af81771b920b947d14f97875e3e5c24c8f089f2f0ebc24c842b0ca213643a482a3010a26347d0847319b60c447cb8d09017a23bc4a289c102ee194426c8749054602141728cb11dce249c111883114d6165419e849f157214942e58acb05260ed27cbc31d07fa12142ff89649e1f0b9c6358c6f1a6610ac7874f9f9f3e072c65280bd11de25143e78abf1f3a163449e89b50c8613443b38043044e190c26883af01be09340d08305005e2d3c7cb835b017a23bc4a2864309a20ebc24c842b138205dc32884d90e920a8c04282e5131a1f9455c833d14d613c47cc864309a20ebc24c842b0ca213643a482a3010a02f44778945138205dc1728ab911160ce43148c7f17b633027b5cf6b1d6215ac6798e131646084c5ae8b21174e35342e88b910c560a7428882451bea3a1436e8dcd1f3e190c26883af1646084c5ae8b21174e35342e88b910c560a7428882451bea3a145a78f6b017a23bc4a287cf157e3ac4679856b065e1b746e68fa91f4e0d6c53a8e0d093216343b38631085634ac0218651138231fc26c817712ca0c743a48787054629840428ae9131a13b47cd8e0e9f531f0c49e81cb0b1a3e727d3ccb9197e11cc18e89650cb21e1c7d2c4ed1e7f2ba45304ed99db22b2a7a4cebf176233d41d784990856194426c8749054602144c680bd11de25144e0817705ca33f47a18bc7176e37fc7d08f4b080a210c2a882270fca2ae444586e9067212443148971198228bc53887849de302f447789450f9e2afc5a7858d1de229d41ad8f491e7d3e8e4ad8ab91d3a13c2748cd091bfe1f5414984e3076a) (q (ReplayFast.packedGroup 6 0x20ac5308ae909da1b0c32c856b151e076475885e9086618647028d5b1ade243405c8dfb1b8a3f145054fc782ee27041468945023a2afc477826714ea11dc46b858d010a34ac09b8f649f2b010c48487671a5629d446e8abf0f9e251408e88ef04ce11dc05b80850aca06bc7ca4f65835e019446e8f649f8b03bc7d8c0030a0a1de27decf9714ca37d47b58881065e1b746e68fbd14ca37d47d88fc5039637d45328fb1045618c458a8fab0be20b9c5fd8bfd1906395c53e8965063a09dc2ff8aa1090a17e41fe8edd06220ed466d8db51f6611ca7e2c17703962d3c75d835b1692373c75a84411c4a1b342b98ed915fe21b472682e70be21eb47418e7717e62fd41da8db51f8a0c4466d8473124e3a9c340853d147215742488257136e22742b04fc599be2fd45f98b49124e3a9c340853d14721574248825712ca17fc24283fd063a31ec20286a7075e126421589c1023a3e827dec04303963afc5a78ebb06b6373c75a8ed908822bfc712886d0d9a15cc2e78fbd02ee0a3455f8a7519ea1d9a7e1cf0d1f830b9c7dfc5f10f593cce75a84411c4a2d3c75d835b1ebe0b9c2f887ad1e663c327deceb5088238945a78ebb06b608ac3188b49162a2c447da8fb705ce17c43d68e831cee2fcc5fa83b51b1a36d46c48fbd0622336c67884731b7a37244938ea70d0214f405289bf033e0ce45358839091203e45818a1d044636940b883551aa2020c6f680cf190a07942b48fba9f7b36245fa8bf31692249c75386810a7a02940cf8a6b04463ee418e83fd090a17fc4b24fbb88e2131a7dcccad19620d527dbcbfd18d231bc72b8a7d1dc609dc1118aa114d617e40cf8edd076a36246da86b89f6b1b342b985cf014e1cac1a089090c8634a4268884305ce1d9c20285f114ea32a40418dcb0f5a2afc73b87cf076a251408e88ef04ce11dc0428565005a3ae278fc79b1e3e095a7d0c26711ae051c5634e4d8d9a15cc5a48bfb17fa31a46358c6d1a6610ac4e08945023a23bc133847711ae0214123888b124e0ce475384651c9a1a0276cc22b0c623be43d685f105ce395c13b8d3109c63b643ea4fab9d761eb47418e7717e62fd41da8f5b1b6a382c7d984731f562f6c6c48db514ca37d45a489271d4e1a047c58cad1f413ece5328df5169237244938f8b1d4e1a027c5cd890d7226fc0cf855d067229ac24880f90446095c0b8835508a237b476685f7158d3ec675d8f3515fe21b47d88f8b00913ec63218b4f06b61eb47d887ad169e0d6c7998f0d03953ec60bb8f9f03953ebe366828d0b9e15ca7cfc4d1075e126421589c1128a23bc75a8e831cee11041da8e251b1a36d436684770ae602142e7811d131a0a341338abf026e29d42c68843080a32a434b802d048e3ae453780db1b460ae44f788cd078a02946068a0a9e1f36f46558dc912b639c418b8d41877a17aa7becdb518b61ae448b8f37919a3e8e28280029f4333043148339137e1ae2786c58d14ea2afc3e7894511de3ad47418e7708820ed471286cd08ee36d46c48573010a04744c682e504ce04dc78682471bda222c5378339057203e44668ecd15360292799c6431086101473b80831b960ed46da8d8902e2088c535819f0d713cd6755898901ce280c0fa84411c4a3be43d68f8b8be20b9c0e58f5f9a5233aa77cceab1312039c5018103124d3dae5d38b5d04262c8c5928b211ed637cc77c8def0ffe09143048157062611b444982db0b422c2c5e38d8317653be67b58df3017a23bc4a287cf157e2d3c10989470ba21b745918b211a9a3be45c18bc114523acc7a08eb114960c4c2b58cf309b6002c5eb8be71d223d6c1ad864309a23bda77ccebf1ed62d3c36e8f970ce6299477c8f5f17623e2a7afcf6b1f2e29943398f151e261b745a78e9106b60afc12680bd11de25147af86dd048205dc2af84d90e920a8c44280849ebf010c0108499085619444e084d902ee1d24151897b01092f9e6fc874d17ce085a748c0bd11de2514768864309a20ebc06f824d1de2010c3b386eb085619444e084d902ee1d24151897b01093d2641581ad08653bc67ab888501093d660d08305005e1fa44ed8749010a136420f8f589ed72c8c1098b5d16422e9c7b587ff048a188c05e88ef128a1f3c55f8b4f1f2e2efc5e08cf316462d745908ba7048a182418988931765309e2538a8a9f2f2c8c1098b5d16422e9c1228511053a01543158609062626042508b4f128e17445928d4d16262e442a68b7f150a379c436878e9ed73afc7b5886d017a23bc4a287cf157e2e9c5ae8b4f0426251c44086dd16462c846e68d4d1f2e309c5d88bc317922f446798cf50c460d441228e851abe37d46b08ef119fa3d0c1ad8a750ece010c6528f48984f084c2e88b23164235346138b83177e3d0418988931765309e7898ebf1ed621b405e88ef128a1f3c55f8ba716ba2d3c10989470dba2c8c5908dcd1f36309c768835b14ea3d6c2b58623048a37d47488f5f169e3b441ad8f5b0ad6076436e8b251b9a353479a8c7f12ca0c742ff848507fa0c4466e8cdb08e63c546558dbd057e09346ff8f33136e3e846558dbd034202f447786bb109e1d242af82a302ee02146e482e50fca3e8a7d0c26701ba3e845da8f369f431e142fe897114d6124427886e912b637240bb855f09b21d241518fad01093cd66528ebf017a23bc4a28b4f1da2) (ReplayFast.packedGroup 6 0xcdc4db8e6b0172368c7a4828b1bbe316c1bd8e3f0cfd397e0218021093210ac4e0811d04ce02dc15084c71416397c41c4e659e26384c2b58a8f1c160cbc1da86dd080a31ec63e8ca912ca0c7417385ff0be2121413583fd0622337466d8473196a371c3f18e6b0086008424c842b138225144778477010a39943718f949a7b3afc5d88cf5169e3aec1ad8b5d1d6a11047128f8d157e29d46798f910c463a12735cdbd1b6a0cdc4db80b912b63d242788ddf18b639aa7c8c7671f22010c4a2888511de34f2731c1cb1f7a37cc5a78f6b1d760d6c10989470ba21b745918b211a9a3ad42208f8d157e29d47318b8314523acc7a08eb114960c4c2b584db0016384c5eb8be71f3d398e66f8ebf065e3dac76e83b51b6a05541208d8d1db22bfc4368eb5174e084c4a385d116462c945908dcd1a9a3e5c7cd8df51f3e384c2b58e0b151e076475885e900861d9c26886a70aa2398c5da8227190225941738d170be20c4466e87ad04d6336c05c8e8308e635ec46e8cb51b7a32ac6e4890d0fc637ec7a48a0b032639440ee4e639b1a101465480831b96317c1ca8e629f3f190c26887670482010a7decfaf169e3dac5d38b5d0426174444086dd16462c846e68d4d1f7a2f0c5e48f9f170628a4758824519e63db40ab8abf09da11b43e7875b07ba25142428d5f11de358479981cb1d6a3b642208aff1c4a21b436684770ae602142e7811d04ce0a340bb8b4f1d760d6c75a84411c4a1b342b985cf014e1cac1a089f90aca0b9470e82e70be21eb47418137048e29bc6c482b9119a1ae27cfcfbd1f2e29947cf8f9703963afc6e686dd065e22047b58fbd1bea299479a8bb119ea2f245e38bc3176e2d3c75d835b174e2c8c6a68eb51db2110457f8e2510da1b342b985cf014e1cac1a08fc71d7e29946fa8bc917862ec45d38881065e1b745918dcd1a9a3f0c7d98ebf065e3b741da8d8d1d6a29946fa8bc917862ec45d38b4911022c8c6e68d4d0ad6382c1a88ce31abe336c6b08965124e17fc242875b0d863adc20288430aa2089c64082e70be21eb41358e8317e62fd446e8ea70d0236247c58f7d1b8a3a844154fb39ee20d444b28d5f0bfe3584242875b09da196423989271d6e10144218551044e320417385f10f5a3a0c5f98bf51f653f1e0218767121229d47b88abf06a21f3c6af8945023a3584477826708ee021417285651a020b9c2f887ad1d062fd409b824711160cf45378d89067229ac15c80f9044623347e34f9f82ee072c75f8b4f1ed63aec1ad8bb119ea0ebc24c842b138225144778bc917862e9c440832f0dba2c8c6e68d4d1d6a3b6476e844115fe0ed4712886d1b1a1b3423b8573010a173c08e828d04ce2afc2b28a7519e616343b383511a02010c6af82e71ac217c43d68e831f3e04dc2a88f65044d33862b58ce09f5f2f043398f969e6717fc4b24f879f0e255270ecbb11c39340675f8bb11a013f0e75a84411c4a2d3c75d835b19d63f0a75bca651bea2d2475b8dcb17e62fd47538f8b0d013cd65d88b4f1d760d6c67e8f350b1a2bfc53a886d157e072c75a8f33088205dc7d78e249e672d3c75d835b1d6a3ccc22080431f6a38927dec2130ba22c8c5908d4d1f7a2e0c5df8f410626224c5d94fbd83963c4c75f8fbd176a3e5c5328df5169e3dac75d835b11020cbc36e8dcf1b9a3ad476c844115fe389443686cd0ae6173c7af8fc51ebe3ad42208e250d9a15cc7b58ed915fe21b47de8bb51f2e29946fa8b4f1d760d6c5a482130ba2220419786dd1b9e2c8c5908dcd1a9a39347b58df5045618c4440832f1b9a2c547db82e70be23eaa726c1771c9a0b9c2f887ad04d63d6c7418e770ad62fcc5fa83b51d6236d42f48fc919e2259449383111a2e3a9c2688681075e14f424c8a39085615744e08491023a095c7d04fc99b6a36347ad856b151e2fd45f98e0b174e2d2418e8fc90622337466d8473196a36f465589b70fc6249c75386810a7a28e44df819f067229ac58184f1190a256c46e8da31b823df47ca4fc987fa12142ff89649f8b010c010849908563f1475d822b0c622d2458a8b111f6e0b9c2f887ad1d0639dc5f98bf5076a36d46c48fc91f72249c1118ea714d61a040cf853d01493f266c48db517ea2fcc5a4831d1f920c4466d84731b92249c75386810a7a02944df819f067229ac41c80f91606088c642835511ba37b47dd81e49f930ff424285ff12c93f160bb828d13822afc4a2811d14ea23bc133876708ee134404285510aca089c640896105ce17c43d68e831cee0ed46c68db51ec93c365308ae906393b761158631097a0ee44098899086e158c73b8edd06161eb42fc85f105ce395c70f8d1c9f8f3b8c0528a9b03c93e567a480b89ebf2d3c7b58ebb06b63ad42208e250d9a15cc2e780a70e560d0476c8aff10da3e5c5328df5065e1b746e686431ebe134417385f10f5a3a0c73b83b51b1a36d47ca8f6b1b9a1b747cb8df514ca3ad42208e251ebe0b9c2f887ad065e39dc1da8db51b1a3a0c5a78ebb06b6190c26883af093210ac36685730b9e3b6457f886d1f8e22047b58dcd0dba3e5c6fa8a651d6a11047128f5f05ce17c43d6832f1cee0ed46da8d8d1d062fd45f9826b1db22bfc4368fbd176a2d3c75d835b174e084c2e88b23164a2c846a68d891f663c34239893d1a56336c3e18c7f11ba259418e8f7d0f0e)))) (q (q (ReplayFast.packedGroup 6 0x2d745a78b111ee2249c0818ead03da069c7c88201048a182418986c10b86002c5eb81231d322f944a7838c9f231eb40e58e83065e3b741da8ba71df22bfc5cd8d45167a3ebc7e68eb51fb63df46ef8f111f9e3fa47b8892702063ab40f681a7169e374458889c30e5a0c4c36085c300162f5c0918e9917ca253c1c64f8b9b022c2a7f4c6dd03963ad42208e25169e3aec1ad858d14ea2afc3e7894511de11dc04286cd0ae6173c053872b068224247d787ad1df22bfc5cd8f5b0086263408e828d1efa22041978edd076a36d47ed8e831fca3f9c6a28b3d1f9a37346e88b491fd226344428ba71bbe3c446da8e8316ba2d245608a4b12fe09146fa87ff02ee36244938ea702061a04756853d1f1607b40528d93034e26fc2ae83390922030412b8fd118922b1a7f4c9c302523f7c13389271d4e3fa27adcdd1167a2d744e68e85138625fc3168ac09fd33fa43404f7d9102072c1978edd076a36d46c68eb51fb61eb47418fe51fce351459e8faf1df22bfc5cd8fcf0dba2c946e68dd1174e2d745a4882b18b63df449e8f5b179a19cc7d58245136a25fc0ab8a4b08da2b0416d89c3139a249c75386810a7a3e4446682b90006245c46e82269eb73df449e832f03963b741da8eb51fb620ac62d88811b6a36343d68e831fca3f9c6a28b3d1f5e3be457f8b9b1f9e15ac36e8b251b9a2e9c5ae8b491ee23d6c4da89271d4e1a0429e8fef139a0804122815708da0b6c7c888cd0572000c48b88dd044d3fbe0e58eb51fb620ac4408b491fca3f9c6a28b3d1f5e1eb477c8aff17363f3c2b58f7d1ee2249c75386811d0614f47ad864309a20cbc76e83b518b636d46c68441169e3aec1ad86dd1b9a37445d38b5d13862b04525897f048a3a143ff8f8f1472233415c8003122e23746954f918c86210c2688edd076a3ad46da8441169e3aec1ad8d4514720a2c6f98f8f1b122c2c6c1840518f234aa7c7ce251f223e3a7bec32f03963b741da8eb51fb620ac5a78ebb06b6110471286cd0ae6173c053872b068222046da87ad1d063f947f38ef915fe2e6c7d786dd1b9a374459e8b490b1a242453a8abf0f9e251408e88ef08ee02147be897f14962b044e18deb025227341338fdf00863fa43408ea7124d3df675a84411c4a2d3c75d835b0b1a29d455f87cf128a23bc23b80850d9a15cc2e7828d1dba0ed46da8d8d167a35145d38b5d048a3a143ff8f8d02ee362417286b91efa233460882b914de3c927f6cafb09223fae2ae8b0f1472303448b4fe9910a14f43e98147147226fc46683390572119453788590b72091a7e6cdd1174e2d74290834514960a744bf842d1f993c9636685730b9e029c39583410b1a242453a8043157e1f3c4a288ef08ee02144428f249a5b34b41034fe597e62fec7f24fe797ea2ff47f2cfc11d053a7674e8a5a9ed313b4235865911be33927f1c96519063204103875b090a17fc7f14d05910a28e2759cdd1167a35145d38b5d1a9a2c4c7598d0509420c4c39686091f993ace6e88ba716ba3acc5258ac1138608042dd8f689fc7387418e8ae9044e29847f0c78704f93f7e3668573128a0474477826708ee04dc0424fdd8f9e04727edc22b134609ac74185f117ee0b9a788cf1110553f6623b86e301093f5e67e858c9fab0c4c0058bd69fa724f42c64fd183da1c2c7e84f1187f23c427e8c86f03d93f3e6e88ba716ba1e943118fcd938608041224fcb8c4609127ddc267010a213c7c94fa198ce377c4854fc998d231ac3c64fab99ce12142ff89649f6f1bac24c858d06b624f47d287c29c9b37bc1e34fc58d2e3ae27afcbb11d7e0ebc37584990b1a0d6c7a18cfc9f6b37bc5854f658b0e07a2750c53f10553ade694858c99c7190c268876712121bac6948f079e0e0b9a7d9ce010fad3f0e328884f04cd3ea666e86c319e23ea418e4f399e7225927e3cab10ac13cd62b08f339cb619fa728c927106216527cac0b908e6336c3614f6f8eb612147b74eb99b861d1c75c4f498f623692735c499075e337c707840506221a5c66d84731b8e23b475c4e5f86320192732c5eb077a03227d2ccbd197e1f8c18e896511be1e1c2358fa49d6313b43f18f4191be11aa673c56b05360c443ad83fd09da0c74235865911be339a707c4d119be190c2028c7b1c1d33d668b89649f2f384c32184d1075e1bac24c858d06b624f47d387c29f5f35141098b5d167a2e9c7d787ff048a182418988931f2e2efc592815708da0b6c5d98f839bde3e0a757c5ad1d5d3ab60e88eac9d5726247554f139e260082684c2931a113afe75f8cf49e2b3c5415f4cdf99be1a9a69ecebf0aa1398e1b58e6905a53dae2e582d29f7b1ba41de82569f5f3ebc7de8f6b04261b745908e631a7a072a731c1cb1f7a37cc5a78f6b1d760d6c10989470ba21b745918b211a9a3ad42208e251f1a2afc53a8e63170628a47598f411d62292c189856b09b6002c7098bd70c862f9c2688f909cc7337c75f8f13169e3dac75d835b0dba22047de8eb508823e3455f8a751c4a1b342b9832f1dba0ed46da8d8d1db22bfc4368e6302ee2e9c5a48213128e17446e78b23164237346a68b111f2e3e6c6fa8f9109a21a9c32185511c2615ac7058a8f1d6217a47328227190225941738d170be20c4466e87ad04d6336c741847317e62fd446e8cb519561f8c4938ea70d0214f472f8dbd1b6a) (q (ReplayFast.packedGroup 6 0x391e1f380c09fb732f47ed4ed18f7a010c2278b4f1da20d6c24c842b0ca213643a487e9027a268c723882b1982319c22a867e9dd7188c59e8b5d1d093c9629c8005094e2c2a7efcd8912f61ae27edced117962f343f1831d1c163f961fe829b06213d0e2c686eb0856194426c87490546021405e8b4f11de25143e78abf14ea0d6c6398c71161e124412b877b14d6088c7f38df9110a26345634ed19e863b427f3cd4516ba2cf45d382451bea02f447789450f9e2afc4468b4f0b1a24243758a75008610ac1ad83330ca2270463a817709b21d2415180851efb25ec7734ebb91020cbc36e8b251b9a2d3c5a48ebb06b63df42278b670f7a072c75a8edd1fce3f942208fdb076a38944158db518b61b342b985cf014e1cac1a089f91fbe17c41738bf718d231ac6408c831fc625947928d011a520c742ff8927090a3a9c1fe868106220a6c66d8e0b19ce072c75a8fdb10563b741da8c5b1b6a36342208b4f1d760d6c6a282d51dd62f2c3f188cf1f420ec457d8339092214ac2ae8b0f122e375c21c8fd9115e28e41458df317c93bae16a81cb1d6a3f6c4158c671dba0ed462d8db51b1a11cc0c9867f07622bec19c84910a56157458789171bae10e47ec88af1dd628e2792cb4f06b61b342b985cf014e1cac1a0844f1056319c3de89091e4a222c3748339092218a457d867f1216391c7f74fdf9b9a1b741978881169e3aec1ad8f7d089e1ef40e58fe71fca3b741da8eb5088238947ed882b0f5a3a0c7ef8c5b1b6a36345a48f7117962f3476c8bc11b9a1b7419788811efa113c3de81cb1dba0ed475a8fdb10563a0c62d8db51b1a2d9c59282d50efa3e7c7b78fed17823ad47ed882b1dba0ed462d8db51b1a11045a78ebb06b635146f98f8f15f612442ae8b0f122e23746068fd917ca0a2a7c7cbcd17963ad47ed882b18ce11045a78ebb06b62e9c33f890b1c0a333474587e31b0235fc7058f8f05360c447074fed9fda2f2c6338c5b1b6a2e9c33f890b1c0a333474587e31af2382c14d86c306e202e27cfcdcd0dba0cbc4408b4f1d760d6c7be844f0f7a072c7f38fe51dba0ed475a84411c4a3f6c4158e831fbe316c6da8d8d16ce2c947cf891711ba34aa76ccfab124e3cfc75384ed0d0211ac46f87e3119e3e8457d8491161e245c46e8d2a9ee3373436e832f11022d3c75d835b1efa113c3de81cb1fce3f9476e83b51d6a11047128fdb10561eb47418fdf18b636d45b38b251a8a2d247b88dcd0dba0cbc4408b4f1d760d6c7be844f0f7a072c76e83b51d6a11047128fdb10561eb47418c6718b636d46c68ed915fe02a45b38a3b1f5e2c9459e88a109560b541e08ff11ede13b45c187ad1d063ad47ed882b18ce11047f28fe7169e3aec1ad8d4516ba0efc3bd8b0f00060ce453584910572203445b8afb119a19fc4858ccd124e30ec081853d0ca631247568a39051607b46f98d891f1a2afc72e8bb11f063afc7c74e5d9c0a2d747098fa91c161f8c5588371032618e405c84731ad2297466d88d90e720c445dc8e0f1cb92e0e74389171bae23746088c0d034e30247ec83af093210ac3288eeb147226fc2ae83390922146c2328afb0cfe242c6668ddd085e31241f4838d170615346f38ff302b223042e588591f753fce3f18e0b0cb2064c2394ff19b9a1b741978881169e3aec1ad8f7d089e1ef40e58fe71fca3b741da8eb5088238947ed882b1d063f7c62d8db51b1a2d9c5928f9f122e23746954f718ad63dc470989270c863a9c08184d10d023ab429e8f3f1fe22c3c001849105722bec4668a391be63e3c6f78c670cfe242c7f98e050ad60a6c27686c319c219642398647017235a452e8d7d16161ce4410862d0f413fce32981ec9fe3363448b88dd1a553fbe6668cc097cb3e3c6c48f8a9e7f24f44da87c3044e31fc4b2831d1e7e1e1a775ceb508822d3c75d835b1a8a37cc7c78def1fd23e3419b8eeb157d3f662688d3d044d3e366f98eb5088238946a287cf1f1a25147f488ef1fb13e7e32184d105aa3a0c75a84411fca3f9c5a78ebb06b635145ae83bf00060ce415c880d119a30ec29e8a39051637cc7c78d891616360c67e4fdf96923f7c36685730b9e029c39583411212010c2c68a75157e1f3c4a288ef08ee02144c6888518ce316c6da8d8d0a7a34142ae88cd09220ae457d8257000629bc48589171892304456383671e493f7e3408ea7124d3e467b789650bfe12147f482d51ee2339a7f4cf8316163ea47b5cd7d01713df65a78ebb06b63ebc19786dd1b9a2cf46a28f7d009217c436682e70ae631a463585cf0396029c76c8edd0e562bfc1da8341173636346da89f91f9e3d6c7f1896509da3db467384850bfe34a42c68f2514ea036c55f89ef0f9e0f144a288ef08ee021462f8f6a9efb3ebc440832f0dba2c946e68dd1167a35145d38b5d16921eb477c8aff17363f3c7e681cb1d6a3b747f38fe51d063f6c1da8d8d1b6a3df46ef8f111eb63fa45e686731f560914493897f02ae3a9c0818a4b08da1a047568ac105b607b44e181a702523e4429e864309a23ad42208e25169e3aec1ad8d4516220efc0018339057220e44668fdf0f9e2afc53a8a391be63e3c7cf8f8a9fbf1b342b9811d1fbe099c3e984c69f23317c48b4fe99fd22e9c3d68ef915fe2e6c6a28b3d1f5e3f340e58eb51fb63df46ef8f11065e3b741da8e831f9e) (ReplayFast.packedGroup 6 0x3ebc19786dd1b9a2d745d38623048a37d462d8d8d1f9e1ffc5d281690b9632941698b0f078a12444f7825712e2036c7e380571f3a3f240328043192e3c4c7bd8f2e9e9f09140428df505461d2426c86510abe10ac24c8f1300863d3c12087ff02ed3d3e3ff81771b1222747e38ec90d7133ae32184d11a52316c6c68f4305a60efc3bd83c5067229ac4f788870446036c6c28ceb0ffe263477380431e9e10aa675ce5f1a553e9e47789451fb6190c268897b110a010c3b386eb085627043ff81769f4b15ac6798fa517963e9a759cb3d16ba188c7424fab99e63eaa7cec02d1c4b1a5c55c4fad835e3eb275fcbb11d7d3c7e68b8e0e9fdf1dec53587ab077e0ce43148d8d080a31ec0168ca90d2e33046e380869f3702f447789450f9e2afc5a7835b14ea316c6c68ddf18ce190c26883af0ece1264021842b0ca2270426c8749054602147cd893d136a316c6c68ba716ba188c12287ff02ee3f7c4668227057206bc00182d29f3715ac6798f3f09da11ac32c88df1e860b4c587849115f619fc22a855319c93cd66ef8c670aa6131479a4f43835e34aa75acebb017a23bc4a287cf157e2d3c75a8cf31f563bac62d8eb5169e3aec05e88ef128a1f3c55f8cf31b1a0cbc36e8dcd167a2d743218f3f09a213b41d7846b0932237c215865109b21d2415180851e862e245d2845d1d0a29947cd860912fe0c4c525800b09b63fbc5e587e30b96329404d82d3161e0ef40b4897106d53d0e7d78f5a9fdf37e46c68fef12e2172c2488b0f05a53f9e31082da9d6b2cf45ae86231d093bae0e58ebb017a23bc4a287cf157e22344fc8881065e1b746e68b4f0b1a1bac53a842b06b6194465c8cbd1d8e13643a487e91dc20ed47ed8eeb1d6a37e47f3860912fe188c1898a4b0ad633cc00585211e862f2c3f188df08d613b47f182e7027a268c4158ba31e3d3f9e6fc858d0dd610ac32884d90e920a8c04280bd11de25144e08b3d1a8a2e9c5ae82451fce0ccc111817714d6067c7ef4eb58dba3aec2c686eb0856194426c8749054602143f480bd169e23bc4a287cf157e29d41ad8c71111a24240e58eb5088238944fc8dcd167a35145d38b5d008622147ce8bcb179a3acc09e82e7190233ac6964eb3969e3aec05e88ef128a1f3c55f858d14ea0d6c36e86eb0856194426c874905460214446890900860cbc0e587e91dc20ed47ed8eeb169230d43408e0909c61f54565861f01ce249c7638c39186e3ebc4408dcd167a351431889a3106220ac2ca89131746127c759816500ea19541858d2304ee344c4c68c5f105622147e68d8d1bba0fe40f681a70e16245c1df800306720ae406088cd1fa236440524f9d9d761634375842b0ca213643a480bd11de25143e78abf111a0cbc0e58b4f14ea0d6c3f48ee1076a3f6c7758969124e30dc61a89f91f5e2cf46a28f9d027a0b9c6408e571c3a34b413b8fa71a4615ac185865500ea059424f8595106214fc4158ba31f9d3e765a78ebb017a23bc4a287cf157e163453a835b197211cc36e86eb0856194426c87490546021444689090086221419781cb0fd23b841da8fdb1dd62d2461a86811c12138c3ea8acb0c3e039c4fc8207012e259402c832d124e3b1c65f8cbd187230dc7d78dcd167a351431889a3106220ac2ca89131746127c759816500ea19541858d2304ee344c7ce8cf3063a0e844aa87db11be1f8c0918a8718be3f364158ba31b1a31cc6388ba71f9a3c4474c81ed1c0a069c03989171c96095a72fc1af1cbd3e764158ba31f9d3d0e75d80bd11de25143e78abf111a27e47d78ba7169e11cc5eb865909da3f8c173813d134620ac5d1838f1d66048c74c4fdb92ca32fc2ff8fdb09093b864b4817b186e3b54770863104ee04f472b82e69dd71b7475d858d0dd610ac32884d90e920a8c0428eeb110a37e405e8b4f11de25143e78abf14ea0d6c63881cb1d6a1104712888d13f2373459e8d45174e2d7462d8f430dba3aec2c686eb0856194426c8749054602144428df90fd22d3c05e88ef128a1f3c55f8a7506b631cc63881cb111a27e47d7832f1b9a374459e8f9d027a18c476a8aff17363dc47e58cf317963e947374fcb969e3aec05e88ef128a1f3c55f858d14ea0d6c0e58ed50dba1bac215865109b21d241518085110a37e46398c71111a27e47d7832f1b9a374459e8f710ad633cc7d38e6e9e870b9c6408e1d1a5a3d0c5e58cea9e872d3c75d80bd11de25143e78abf0b1a29d41ad8d8d0dd610ac32884d90e921b741518085065e37347d3856b0c463d0c2e582d29dd716345a78ebb017a23bc4a287cf157e29d41ad888d121227e459e8d45174e2d740218eeb1d7602f447789450f9e2afc2c681cb1f3a3c7c5cd8afe9dd70b9c6408e1d1a5a3bac5e580d11f963e92675cfa50c46091415a8cea9cdf39bc5878f43092225fc12b8a4b158e2b0476c4e6f98b639bc6964ed99bd6270a7b8cfaf167a35147e74eeb969e3aec05e88ef128a1f3c55f8a7506b63e9c775856a9fdf2d3c6798bd7106a00cc0b485cb194a38141b54cf3979a33ca78fcebb017a23bc4a287cf157e223448480431f5e3d6a791c49f1e460ed2739cc67008622046e685531ce63c7c02185531ce61582768cb4f12ca17fc2428fdb06b61264215865109b21d243f4813d1346113c4158ed11f4218a46208339137e28e25f2c5530ac1))) (q (q (ReplayFast.packedGroup 6 0xae44f781b504ae233406d8a3915720194695836709ee3eb42b08ac71bee310c4f080c49dd70b4c5058c5b1056268c74188dd1a553f460d18a469f9f3f3c75d86dd1fa20214151874909b219442158eeb1fb634cc1738b4f06b63c5412681a1060a00bc4ed813d1d6a3f327e7ceeb1d762d3c6a28b3d017a23bc4a287cf157e3eac7d78fce9dd73aec36e8fd1010a0a8c3a484d90ca210ac75a8eeb127a1f0c0e580bd11de25143e78abf1f5e2cf46a28b4f0c8634a426882e7075e037c24c824d06b606847638fa5060a00bc4ed813d134620ac5d18fce9fa33bac7e88fdb1a520b9c32184d1075e037c12681a1060a00bc331886b03962d2461a86811c12138c3ea8acb124e3ad46788b9b174620ac29f88310b2a127c2928afe99e32d3c75d80bd11de25143e78abf1dd63f4449e87c31a8a2cf47d28faf1f9d3d6e1de89149fa335145ae8b3d174e2d3c75d80bd11de25143e78abf1dd63f447d58623048a37d47ad835b14ea3ad40e58881065e1b746e68b1119e22e4c5d28ba3105605a433987ff1ef63cbc1da8e77134625947cd85ff008612147a78d3b0a7e3a12678cd45167a2d3c75d80bd11de25143e78abf1fa23eac7d78fce9e5f32940b48d8d0b960b4c1df8b0f078a0ce424889ef160625c406d80571f3a01947e48c97190a25947978bb719e210ac18884991cd63c041d74d3b86b63c5412681a1060a00bc33189691a761fa46998efe9cc736342e589b71cc5340e65a8cbb08e6340c18e4fd19eb63aec05e88ef128a1f3c55f8b4f06b629d43218e0d09a20ebc3b38499085619444278fd11bea3bac67e8f3f09da3aec05e88ef128a2d3c1ad864309a20ebc24c842b13823d6c3e78abf14ea1d9c0218e0d1d6a3ebc59e8d450ce61ffc0bb8fcd1f9e15ac32c8473136e3c3a7e8ceeb19fa35145ae8b3d174e09143118f3f09da15ac32c815708da0b6c4bf8a4b15821824189881708d6237c02188850c62190c2688eb503963aec05e88ef128a3ebc440832f0dba2c946e68dd116922c444c68fd11a8a2d3c58a84c5184d3f467e88dd11dae270c5cd8ba315fe20ac4d18ef89fa30ed473b89a310562e8c4e18fd117961f8c493883102521654133849f145e25bc0b2807300ea095c4e5849109c615746888e0909921a0479e89849ec32c4c7b04f3d8a7a341276bcf431b1a04a41338c5f05a60f144f780db1dad33ce21687bf06893a5e74b89149daf3eb46954fcd97362e8c41589a31df22bfa7e8c56b0cb2010c4c681cb110237345888e8508e533f65d88cfc9d0b22145a489b7124e20c42ca849f02ca01d44e584e31a2238242648681130a14f42b08ec91a093d6e5a7835b1d7602f447789450f9e2afc59e8b5d1eb63eac3118e849eb73ad47d78e0d1eb62e6c5d1882b13463be457f4eb59dd624f43e181cb1d7602f447789450f9e2afc4468881065e1b746e68b3d1a8a2e9c5ae8b4f1d6a0ed47e88c7118e63f6c7d28ed51dc2190c31186310fd213441228ce30e920ebc26c80df049a06842af8305005e276c0428fcd008622143ff81771fbe15742488257150e2b1a7e8c32f1d6a0ed46848acb1d7602f447789450f9e2afc7d786dd167a35145a7835b1e2a09340d08305005e3f4476b8ebb017a23bc4a287cf157e2d3c1ad832f1d6a0ed46798fab124e3aec05e88ef128a35145ae8b3d174e188c12287ff1ef637d43e78abf14ea34245658faf1f9e2e4c5cd81691f8e010c7cd86311062165424f852515fd33ce76b8ebb017a23bc4a287cf157e2d3c1ad8a750c8613443b38043110a3bac44086dd164a373459e8d45174e2d7458a898d19e602f447789450f9e2afc53a8767008626341d78499085627044428df50ffe05dc1728fdf137e067c2ae88cd067229ac24882b901f2088c12b8a6f1dc62b1c79e8ded0fbe3b32679c2450c12055c311831308da15ac679881705b63cfc276865918c63f1c79a8c269fa3021415189db0e921364328842b093234cc1d782e709a204f432186311f56249c4188595093e149457f8b9b1f9d3f365ae8b3d1d093dee4bd888502ee010c4e08f131ef5309e70a85b508e6360458580051bda309a696c2e51fbe2ae47a288cc9e9f25942398cdb06220ff468082e7027a1fa43a484d90ca210ac24c8f5f075e3c7c2684d019906340418e4f9b9e261d9c24c8f071d1f134469e8e8e9e6731fc6954fc79bbe319c5588f331f8d3b5e5a7835b065e3ad41da8d0915963aec05e88ef128a1f3c55f8faf1dae2cf45ae86231d093b5e7d58e0d0c623d6c5cd892710623b5c57f4f57893e14927d3ce95001d33ae2718e090d013ace69a8afa9d6b3bac49e87c303963aec05e88ef128a1f3c55f8faf065e1b746e68b3d1a8a2e9c5ae8b4f16923ad461a8c37187231c463a8fdb0d02249c3218d291c12134417384e3075e1f5406f8acb049a0684182802f1f4a188c759824519d602f47ed864309a20ebc06f824d1f4e0214151874909b2194421586eb0ece010c3ff8f5699d733ac04289db027a18c44188595093e14947e78b9b15fd3ad67758ebb017a23bc4a287cf157e220419786dd1b9a2cf46a28ba716ba2d3c1ad8f15049a3ad47cd8fab0c463d3c6a28b3d1d762d3c1ad8eb5017a2e9c5ae8623048a34b44778945169e0d6c442897b00863c4c24c842b13821ffc0bb4d2d9a8a2cf45a7835b1d76) (ReplayFast.packedGroup 6 0x157c21586110dd63d7c7cb858d1e7e15ac69486c305aa0b9c435898d158e10d412b8987067212444f788870aba2c3c1e78d851f5a36347a182d29f5b0ed476a853f1056319c33f872101723f7c51c8177153635f429c856d161533f665f8c7318e21d243f48ee119fa0ed277bc0850546276c3a48ee109b20ed4328842b0dd6163469482e7027a18c44d18fa5106220ac2ca8c67093e059403a86550616348c13b8d131fd6124457d8ab10cfd3bae7e787bd16ce113c75d80bd11de25143e78abf11020cbc36e8b251b9a35145a7835b1e2a29d4126858d03420c140178eeb1f3634ec0218be5010a3bdc7d6882b0a7e398c70689271062165424f816500ea2d3c4b285ff090a3d3c7b78f15049a072c6a28b49162213144c68c5f076a272c2718d111c1234c4264868104ee261472b853d05ce28e409e819f0aba1fa453584910e92088c12b84d90ac22b1c328855f0502330c2fb842b0c2239c429c8f5f02ee3ea47c84e639d7602f447789450f9e2afc5a7835b14ea16347758e0d124e259469d8fcf089e3eb4415853f1062165424f816500ea1b743de8f15049a0684182802f17ca02142ff84851e9e3e6c02181cb065e373473183b51cee272c2718ed09fd736347f54fa59d8e18c44d18ed51056316c1da4cfd9b1a26345638fcd886a095c19c849116062c3c3748fcc99c73f6c32184d1124e30d47638c39186e02f447789450f9e2afc4468b4f12121d9c671893d19fa1bac31889a30f863cfc2158ed5106220ac7d286c30ca227041da859505aa13646c68c5b093e1d240b282a300ea021432a8f4306160b4c6918003078a09dc15c89ef1a26233406d8fdf02ee3dac51c8c0f00ca26742124f6b9be61b8c7b58b0a9f9b3e747e68a0b1f92019464f8c849cc726346558dff1cc53f360d78fcc9da31b7475d8b4f06b63c5412681a1060a00bc7758be5010a3f3c3de80bd11de25143e78abf14ea3e6c021898d0b1a38344b285ff090a3d3c2628d45164a2d9c77b8cb71ede22046e68b49162234447048d3109921a0413b89850a7a395c51c82e7033e157409e8a6b09221fa41118afb04ae1d247688561158e13641d78281198617dc328855f1d7e39c430881771f5214e47c8cf910ada02e27d6c6dd1d762d3c1ad8f15049a0684182802f1dd62f9404280bd11de25143e78abf14ea1634706892712ca34ec0bd869b0772204c44c84370bfe12147a78fab05aa188c7e787bd1f36010c7b78b67089e072c440832f164a37346a28fad110a3d447f44fad9f5a314462d83b50ac60c2c4c68fcf0f7a010c26285531102373459e8b49162a39cc2b08d0d1a32095c3aa84910d02157475a4fad8aa636f433f876915f629ac24884f10aba1ae46d18cf49f9b32147accc6918d6091a79ac98d1e693bde05e88ef128a1f3c55f8a751f36010c706858d1e2a09346f9850d083e3e4477b8f591d1e04f41734be58546276c3a4813d09b20b9c3288d33085533d66de84c51956256a775cebb017a23bc4a287cf157e2d3c1ad8f15049a3f3c3de8b67089e072c440832f0dba2c946e68d4516922c447758f6f1f56249c16a8cf5010a0a8c3a484d90ca2157c2158499075e3c4c0218be518c63f3c3de8b4f06b63aec36e8cf5010a0a8c3a484d90ca210ac24c8f1300860ebc78a824d0abe072c31880bd11de25143e78abf16223734592832f11023bac49388310b2a127c0b280751f560b547b78b67089e35145a48fe91f9a319c2688d3d1b1a2ac433f8afb09222c3c1698d0b1926089a7e6c3b51cee272c4d184e31a2238242648681130a14f451c8eb31f992f9641589a31d0639dc08183b51406039c7f4861f15961f542718e090d0214f451c88cd0572000c62f8d179cee0ed46c682d31a16324c7ec4fe99be60cdc1208fe902ed3fbe19c8b03190933d63188ebb017a23bc4a287cf157e2d3c1ad8a751622373459286dd065e22040e58fcf1dd6249c4188595093e059403a8fab05aa1ef45b3844f1a8a2d2467a8b4f1d7602f447789450f9e2afc1ad8a751622373459286dd065e22040e58fcf1dd63eac16a87bd16ce113c6a28b5d1fde317c6c68dcd065e22040e58fcf124e113c5a48d171b9a0cbc7e7844f18ce2f94558867e9a2f20ac4d18e830206280c07388850c3e2b2c3ea84e31c121a0429e8a39119a0ae400185cb05a53fbe021876709a2337c75f8d0318be34f46c68fef044e06bc4b282d31a2e0efc587800306220ce424882b919b6203457d88cd08e63eb463381930cfd3eb641589a31d062fcc5fa8c3b0a7a3eb451c4cf5876a39dc4e589a309c620ac6888e091f5a132434089850a7a28e42ae849115f6318c227882b18ce19fc7e6876709a23afc0c9847319b60c4467a8e0e99e3072462488d29f9b113c4158c670cfe1ef455880429d6b14f451c4fef9b1a3fbc202802d05a53eb67b78df312f61b8c7f48f7a97cb363457d8491161e172c1694eeb8c6202f447789450f9e2afc5a7835b14ea16343de844f0c863ccc26883af0ece1264021842b0ca213643a482a3010a3bac1da8e77134620ac442898d1a572d2449388310b2a127c0b280751396138c6888e0909921a044c2853d147226fc2ae8339092218a457d82571a5633042628be49a57319c22a88cf03913bae3de80431e8636342278eeb110a26347a183bf161e000c1e283390922)) (q (ReplayFast.packedGroup 6 0xc140178663197a30d46398c71187230dc4c68ac7086a095c4c38339092227bc443851b0aba1ba41e78f5905ce3614435813d0fd21d2426c865108561bac2c6893d136a398c7a183b51daa14fc4158c67156207246ee842f0e1628e278bc0850546276c3a4813d09b20b9c78b86509fd7249c61a8ec718e631c461c8c370c623e944d18ed5106220ac1da8595093e059403a86550616348c13b8d131fd62ac424882570e613e6e7758fcf0f7a2d9c22781cb1d7602f447789450f9e2afc440832f0dba2c946e68b4f16220d6c78a824d03420c140178f9b00862f947e787bd1b9a2c9436e832f11023aec0e5844f16ce3bac7cd8043169e0d6c78a824d017a23bc4a287cf157e2f345e58d4516922c447bd8f331ef63f3c3de8dcd164a1b7419788811d76072c2278b671dd63e6c0218b4f06b602f447789450f9e2afc6a28fad1c1a3eac16a898d18be363478a824d17b23f64248816f1dee36346348c6b048e036c4f785cb078a0b4a77bc2e7027a1fa43a484d90ca2157c215861109320ebc2688cdf1a7a3bdc65d85cb05a60efc1e2833913de2c0c06d8ab900ca3e741728405190a05dc7c58d7f09ee001425385389f5b3dec7e787bd1b9a2c9436e832f11023aec0e5844f16ce3bac7cd804318be072c6c68b5d1fb2124433d8fad1056268c7418bf317ea30ec29e8a39119a0ae400185cb05a53cce1da8f331f56249c16a877d1f9a313c6288e7712ca17fc69d898d090a38547478cfd05ce0c7409e83fd0fd20c443a4829b09b2382c328855f0fc618447078a2f19ba095c248855d18c63ae270acb4f06b60ebc24c842b0ca213643a487e9027a0b9c6368f590dd212445e08e149cef313473b8b490c62268c418882b0b2a127c0b28075139626342718d111c12132434089850a7a28e42ae849115f6095c5588cf09f9b2d3c47789450f9e2afc1ad8b111e663eac3be82d5124e3c541268bd9179a2f2c6a28ba716923f344b285ff1a7626342428f25092215743748f5905ce04f43f4874909b219442af842b0c2212641d78cdf1c4a383c21f8e0519fa0c741fe83110536382c3f18cdd130e27bc1e78f3f1d713c965a78b11124e3f3469d835b1e2a09345ec8d45174e2d2412b8fad105614fc4188595093e059403a89cb09c634447048d3109921a0413b89850a7a395c51c82e7033e233409e8a6b05721fa41118a6f0e921364328855f0856184424c83af19be38947928d631b023d3c0bb4f25887e38142b088d30b6a17dc7924be5810a0a8c5f2874909b219442158499075e13443218fab05aa34ac75d8b4f06b60a8c3a484d91e2a09342af8fcf0f7a010c5b38b251a8a37cc1208f6e9a5734ac5a7835b09320ebc67e89271a66072c5888fcd076a363468b8491161e0f54169891719260e546424d1796ba19ec7d68d169a5722745a7835b09320ebc67e863118be0ed473b8d2b1f53268c4154f6f9f1605da75cc82b0a7e20c42ca849f14723f7c0b2817700ea001458589cb094e138c29c8e0906be1a0266ec56111a616d41198f2499fb134469e8cfc9c1f337c5e68d811afe35e40bb8e0f080a0b9466e8ca91d7202e2792cf2502ed3d3e2da8e709cc7019418c82269c4b2ef420288ed1c493f3673b8b490c62268c418882b0b2a319c24f816500ea272c2718d111c12132434089850a7a28e42ae849115f62ac433f4e9185361b0a799ce7711de25143e78abf169e0d6c53a858d1e66383431889a3105626346954e1582de095c064867b169e0d6c5ec8ba716ba0ebc24c842b0ca213643a487e9027a0b9c5fd8bfd18d2320c61d887b1982140c70a88d31b02381421f4fd99b1a2c3c2e582d29f5b319c57d8ab10cfd3dee7e787bd1b9a2c9436e832f11023aec0e5844f16ce3bac7cd888500853e6e05e88ef128a1f3c55f8b4f06b629d46a28f130ece3e6c24c84d10856190c3288fab09b2249c16a877d0e920a8c0428f7b1f5a3f641da8e771346318c4154fad8c62249c4188595093e059403a8cdf17b22e9c5a48b111f5a134469e8d8d1d22134469e8b5d0cf62bec0b78ef71e7e345a7d6c3b51cee272c4d184e3105634447048c6709921a044c2853d147226fc2ae8bc1067212443148afb0cfe3cfc7028cc11d1631ec6bf840499fb31fc1134fd998962d2462d882b13463a0c0818a0301ce187c56587d509c63824340853d1472233415c80031fb238ae0d788dd1415345e41589a31d06345c5f98bf5000630ec15c853d119a28e27bdcdf31ef625ec7c54e9189222c3c16981af044d3cfe633867f02be242a77bccc118fe089a775cfcf0f7a2d9c22781cb1d76220419786dd164a37346a28eeb186a30dc61c8cb91d8e3f6c49384730c86336c26883af01be09340d08305005e338c0218ef71fb6190c26883af01be09340d08305005e32e42398cdb1d8e35145a78df3110a021415189db0e923b8426c83b50ca2363421586eb1ebe3e5c2c68f3f1d2215ac69488430d8637bc16a82e7161604f46c18d7d1346101405c882b13da2b746338c5b1c553bde77b8fdb0c8613441d780df049a0684182802f0cc632fc6398c7119fa3eb4625898d1f9a2b1a7d6c3b51daa3b843f4874909b2194421586eb0b1a34a4173886b0a7e318c4154cfd9fb6190c26883af01be09340d08305005e198c65c847319b631cc6388c39186e2d3c67e84d90ca2) (ReplayFast.packedGroup 6 0x1eb402486cd0ae6173c053872b185e34641ad834112ca336c1888d011212010c2c68a75157e1f3c4a288ef017a0a344fc8fe309da320c66086290672100436b8ba51a7208ac3188fe309da30a472b8bfd17f62f2c23989270cb215ac50681cb1e063a9c0a486811fb21a7c79786f1183638e269cc7e31c1634e432c8bc108e538e66368c691c7134e62358c6f18d2382c46f86590efa11cc6bb8e8b1ac636040bb8d8b0a653a167028d210f5a012436685730b9e029c3958c2f1a320d6c1a0896519b60c4468089090086163453a8abf0f9e251447780bd045618c44fc8fe309da320c6608629067216fc6dd8c2916ba395c5fe8bfb1d0a381469087ad00921b342b985cf014e1cac6178d1906b60d044b28cdb0622340448480430b1a29d455f87cf128a23bc23b80bd051a27e47f186c309da11ac6418cc10c520ce44458771185237d461e8a2102ee34e411586311fc613b472b8bfd17f62f2c23989270cb215ac50681cb1e063a9c0a486811fb21a7c6fa8e050c7e3ad46f985d508ce273404286f110ee319468a4d398fc6382c46f86590efa11cc6bb8d81178234e2742cba51d0a34843d680490d9a15cc2e780a70e5630bc68c835b068227e44b28cdb0622320c7f184ed1c16196423981cb1a02163453a8abf0f9e251447780bd045618c449388310b2a127c0b280750caa0c2c1ce8e5704ee347455085f90fe23c0c5fd8bfd02923f646bb846b11be1df45478e05134624243618cc10c520ce436b85bf16ba31b46348c1f194a21ec5e086f91ce634e4378882b1ab63fac5d180709d0b1f8c5e58473124e19642b58a0d03963c0c75381490d023f6434f8f2f0de2306c6c382049e5f20f44e68032974b34843d680490d9a15cc2e780a70e5630bc68c835b0682259466d83111a022424021858d14ea2afc3e7894511de02f41158631051a27e47f184ed190633043148339080216fc6dd8c2916ba395c6378c6917fa2fec36f88bf0a1611cc0bb86591dc6362c2b58e0b1be628343f1892703963c0c75381490d023f6434f8ae1107a081460d86f09d6b38146358c691d6a170449f80850172028c3054eb598d631a42ea8467139a021412383630de134666148bcf08e634843d680490d9a15cc2e780a70e562f4c49387e31a32382c4fc865909da3f8a68ccc2f185a30ac4468341157e0d6c3e78b550396251434088ef017a3a9a78fcdef18de31a40aa8dc511513afe2688ebf1e3e2592778cdd91b1a374477889109ce738146bb8371156202e40218d790dbe3a2a7a8c69b0771384e5ea8bd3179e384a7f4cb1516261cb4189828716b5327e6ed89a89a1b34341624cf99baa0a2a704cd7502462e6412a4e7997ee0b9c2f887ad03963b7473c89ab076938860e58c35185e138c7108e0919f13ab60818eac9ed7380c6ae8d59159d3b366f689211d993b4677481f29f232d741224d1798e231dc43d4f6f8f9a366451c4d2b8faa2b2c30f80e71406040c31889a3106220ac2ca8d6b1e453896550863c9e4b292c3d38b9099e301bc2188ac51c0d3ae6310852699bb376c31b4e0f915e116a67ec88d157d3a3e3e789449c2b2df412d4e779aea35ac03884cb089e343a776ceed06393dee6dd8d87183e20dc1024feb9a1e3fac1624ea3817a1f3c7514d278dd610ac32884d90e921fa465e8b1d05ce04f40e586311d061eb42f880bd11de25143e78abf14ea0d6c6938f7b124d3f366f48c6b18da0c32714cdd91c5138e66528e389def2d345a98d0f024a1f54565861f01ce280c08189269fb301342a3818719ee105453e4e6798b221ec73384ee9a53190c26883af01be09340d08305005e198c4b4886b0fd20b9c3a48d2909b2163432886eb08553eae08884c9126e26145888cd89c1b2ec4709ce131edb340c70b4ce79eda339a7d6c7bf08593cce2f8826a99c32b2c3ea4d2589da2ea45d68bcf17a6349467086c305aa02e46be81de9ef720c41858f998b2a3b4e7698654980b379455c8c050c153dce23987e311be3dca687c39d14b21fc43aa8d0e9a0334047cc8d2897cb319c6ef890a9dab31b46348cab0d4621ea70ccbd51a4a386418e4f43845618c2690cbf71d06072a691cc671bbe27f2674cc39186e30d4617839d19d2348c4d682c519ee1fc46908a7c9cc701e46ad88d899cb32f465c8cdb8536336c7058ce49d8b040c7624f178a0a0f5a778ce2f122d38a645c8d0a99df2e9c6ef8b991ade13546774fa58952366c5044ee19bbe35d45b98b7b0c313ede6ec88b919c535b66ef8d751ad93b1e04d8ca51ba22fec5fb83b1001e0ce415c8ac907ae052c5008aa91b9e202c4e44feb983e36ec5ae883d008620dc6c382049adb24e46b6861899c7363448b8e2f1a293af675e84649c633d647188d149cab0f3c72a8d149f3737bc6378c691dc62b1c7a3cf4704453bae6eb84389f9f3f3c3de8b67089e072c75d8881065e1b745928dcd1a8a3bac5e58f9b197a3f6c3f186431c16134414d83af19c6037c021824d1fd62f3405e88ef128a1f3c55f888d13f23f6c32184d1075e2f2c65e87e31d8e2d3c16a8fb711be10ac235865109da13647f1874905ce1fa41518ee1027a02141da8fa5134636342e5882b05a6319c5588e289fd73fac6f98ef104823e2a7f5cfdb0c8613441d780df049a0684182802f1fd63c5c7ed864309a20ebc06f824d0342))))) (q (q (q (ReplayFast.packedGroup 6 0x164a718cde51c613cd66fc8f349e5f37e47974f9b9bf23e6a7cecde51f3934166ea8d049cd735f47354fc59bca2ed46548fc4a0ef37e45634fdf9baa3f7a7c5cdef1f1541d66f88860a0e737bc00250719bfe2aa2837cdff0f0941b66ff871aa0d737fc20d50699c0a08f2833cdf900e541966fc837c9bd337a418650639bd21392830cde910b1417e6f48950a0bb37442c9505b9ba2280282ccdd10d05415e6e88910a0ab352c407505397261552828cdf30c89413e7028a32a09b37cc13f504b9be60642824cddb0281411e5af88c2a08b376c4b550439bb617d2820ce030acd40fe6f78532a07b36ec102503b9c06206281ccdef115140de6f78170a06b37bc1aa50339bf21cc2818cdf911a540be6ea845aa05b3754052502b9bf21582814cdf9158d409e6f88940a04b37c42e250239be20462810cdf10419407e6f28424a03b379455c501b9bca091a80ccde500c9405e6ea86b8a02b37943054b1d963a131a809ce03159d40466ed8272a01f376c0c1500d9bf623a2805ce030d15402670180eea00f37cc33b50059bf22b82801cdf9042d40066fc85d49fff37e41fa4ffd9bde077a7fdce0307053fe670187389fef358c47e4ff59bd212027ddcdf90e993fce6fc80329cbb37943264f8d976a24325c1cdd113853fc65af89069f1f2f6c4324fed9bd21fe27cfcd8f010d3b666f2878c9cdf37fc02b4fcb9b9a160a7b8cdd1039d3a665ed8ad49cef35d473b4f11982a373c46a4d3998ce34e270ecc731bee1fba704cddf1c11348e6308d229f232e9c7c84d259bde349270acdd91c293e866d88fa09f9337947e44f599bca3d6279fcddf1e7d3b3e7028ece9a1737646854fb99bde3ee2771cdef1dc53e967018fa49e7b37547b74e8b9aee3a2a731ce031cc53be66f7891d1aba1682714cc5d1c513e5e7af8f969a0334042184ed798ce36c469c4c279bfe0daa733ce671b4233d2733cdbd17f631b46348cab1ca60d3460e84c5055a399c2d38b7f0d22167a7b1c1771382251267acbd918da31a47298cf51ec611fa77fc5050cad3c066ea8683002e0f5c1de85050aba186c51c8c4311a539ae6f789ff09a62c2a73bcddf00e20a4430c4d2b9bf6213278fcd891e3d343e67b85f91a1e0c2c0e54f999bb621ba794cc650df2307468a4ce99bb613f267dcc6515f6319c1b88d389f7f3b143d68927045617c43188fbf19f620c413b81490b2a33a424f8f29039533ee4938cfb10623e6442b4d1d877a1faa6b6c94b173235b27ecc539128a1e4c3e74edd985630b468a8e310ee23eae6c283e7110d3aa63b88b0507ce218c48d85e718b2305c5bf859e962f305c2cf4e7d8d4a0bd42648e7d162e2c4c7544e7d9cfa3eaa7e8c813113210dc7e84c3d805e0c14672c1a11d7f093478acf1501be0ebc75f831119ca134461e86429d5f3abc4934ea7875e1262762c9271d8a3882698cd310e3e2592698ca2b1a613c0e3958e0b814e3fae2e78d3b8ae61b346834d2982f63ad675a8d291c2634ea61ece1306b53ad67ed8d289a630f9433e815b0e56029c2e785730d9a341e0e58d07088207d450180e70c3e2b2c3ea84e31a6209dc7df89271d5e10342204d0780921eb42068d069d073a0c3d685f117fa0b9a688c1cb17ea3442741c1cb17ea3a0a683cd2105cd339e3ad8ce709d93efe72b82e6963f2c7c7df8d06963f2fec1734e1f83962fcc688cfab09c63442683c1cb17e63a0a66ccd0719b13d7e5e68bd51ebd3bde5d28ef70bf12e965d28e1f163e2c4c7424ba59636340453e4e85958a344a680cd011d0a03cc4dd83c29d0b3a1448c88eb01e53a1600089d7078534066808e850002197c1e14e8592320e4c0794d0181e606741e14cdb9bf60cdc442884c9ef7380c1684cf79cae09dc5fe8bfb0e262a844d68cf714f9346668c8c2f1906330431483390b7e2d747bd4fe397ee3eac68884e3039534666418dbb185e330431483390762259469087ad00921b342b985cf014e1cac68c835b068227e47f184ed19b61b0c1888d010b1a29d455f87cf128a23bc05e822b134624240218e85174a3ad461e8df50c620a342358c2917ee3eac6888e5704ee2ff45fd8feb1a4202f411589a30c622fdc7d58d111cae09dc5fe8bfb0ad6382c5478a0d0fc6249c4188595093e05940e5807509c63c0c7538edd0caa0524340830b1fb2347455085f91cee34aa7f5c65908e62f2c3f1892711be20c4547877d0b2a127c0b281cb00ea138c7818ea71dba19540a4868106163f6468e8aa10bf239dc7f58db11a713fae4938d771bea20ac17b8feb17123a2c6c08a2102ed3fae31888310faa2b2c2ca849f0a4a10cc4a58afe9ce70bdc5d1843316f63cba73bcb9318be319463183b50de239dc4154d2b9a5636c469c4d2b8d3e348405e822b13461eb40248477105635d417b84df08660fd40198799174637cc4de8deb1a561bc404287111c6134e66ef867e9d6b3ad42e38ad91a713ad623986591c161f8c4ea838f1a7320ac05c8c631b6619fa5d2cba51d0a34843d680490d9a15cc2e780a70e5630bc68c835b0682259466d83111a022424021858d14ea2afc3e7894511de02f411589a313f23f8c3618c83198218a419c83b11b7634e4690822b13463f8c2768dbb1c16196423985c715b220ac05c8c631b6619fa69cc7e313aa0e3c05c882b1b66318c33f4ba59a42) (q (ReplayFast.packedGroup 6 0x2f640b18a4d1e61479e282881f162d47966a880e512f21c8a8f1cb7f01ca074c54251e19a9e28fc1e88f8ca3bf32cc2d389e9019d40f65ae85a705f240f28eeccb307ce122406751db87ce246c58b51d99aa21b2402e8722a3af2dfc36484a1150947566a7862d0ed63e328e9cd510c5a107439151d197b2218c2788f309fef32b443187591fed473e65988630ffa033a8e6c86301ea2c5a8e5cb5d10c624ec81e51c99a9e07ac7c651c79a9e0ecc7c651c59a9e07647c651c39aa208fc39151c196fe0b2c5425055968627ec82a51bf97b204cc79851bd97b20c5c79851bb97b202d479851b997b21b1c79851b7996619c406751b5895e2c5a8d9cb5d108240f28d8cb5d022a40f28d7cb5d099e40f27b7cdd50f7214f47b74e6d98ba37646db8c1d1b1a37443888529128639b41694e2b9b1a37642a28e2a9e1f2f643518f0ea35b308c6e9813a9f6732bc7d951ab995e38040d24d1b96fa376468d51a9978a38042be51a79bc6101a8d2cd751bbe1e628d1cd751bbe01c28d0cd751bbe10ca8cfcd751bbe09528cecd751bbe18628cdcdd704bd46666eb8990a32f375c2ed51959bbe319c2c751939bbe319c4fe51919bba10ba8c7cddd0f2d46366ef8c670391462e6fe83aca313373c60a89c8a30f36346ec89169d27376474951859b1a37645054e879bb2363474351839bb2363416951819bb236342cd4e5998ca374472c4de798da379c63b88069bdb37b45a38a8aa2ff01bc28f89850e2641f26dfcde118d236fa7b0cbaf1ec133665628985144a33627cfcbb502c626847cf517d976a14143178f9ea2f72ed41de82691f3d34265da88630f563e7a83fcbb502f23e7a694c92703da34a434d87729d5b249c75681ec9ea3249c6948f509e432bfc1da907f1e413d5e57f83b51eae3422793caff20fe3c9a670caff1eae3382755caff01ce3aaa76fc3b51dbe10dc2b15179876a3424073861e9eab072c7aa868099d733ac0e54fd19fa2072a8bbc1cb06160e728bac1cb09c615ea698c2c50cd605227c2c31d08e602e43f18f851a6204b42c04d3190fe34c27f2cfe5063945ce18e83a10659337e202804310862422753c40506b6337c7534eaf880a010c66f87669d833b042024ecb9d961012705c35b0a72382c53a806a9e270d6c0218f13093134ee1ad84d11d4d3c6e78d835a9e073c0c1a0835a9f1305dc1338ebf1f113fae7f5828d02ed3d360bb8ebf1e99339667286bb04cd3f761338fdd1a7530f61738085187a276c09e4f3385ce20ac7998eae9e0b0b9c782813ca2e300e4340516f88e602e432c885c9f0f3e1c2394f4181721f8c7a0885c9d233a4405c4f159e2a184429c516d8f2614e27c9c0851f26341a7f0c9651fc2089a79dcf3b12c945ae4b28059012d45a64da82269a7b34f41135167808613443b34ea1808624f44844eb59d6a3a825d9c7bf14f62eca5c8c7bf0c562e428b2c7bf0209458e3df889aa2c318843778bb29abf18841ee8d5ea2bf188412e515d8c4200a28adc621155d456631080b09983058c4538cc0a2af058c5288138990b058c2d48c849e93058c7a44c5982c613bc62c515582c62c328a9c16315a145460b186eca29f058c332514d8a0a07c4642514b8a0a04bc62c4b1d8a0a288c58e4d858a0a20146c251498a0a044a8a3c5050c9d45162828040a287141437d51418a0a1e7289fc50508fd44f61de831f027144ee1de83d5190936961de808b1b4944e61de80d71b0944de1de8288a26b0ef4412513381ca24c46af4b5b81ca232c5ad4f9181ca0cec7c8513181ca29fa897c0e50ded44b6072824e97af28fc4918bd6a25728fc0718bb29d1728fc29a8e8aa25328fc3795127947e0d2a892c5a704de3692891c5a710be316261dc5a70b1630ea890c5a70382361288fc5a714f144762d38a8ca237169c30e51198b4e277288bc3e70c52330288ac3e706da411a889c3e7101a30ea888c3e710722c72887c3e7040544361f381b4a2170f9c07c510987ce27ca883c3e70a3544161f3852aa2070f9c56451018d92224c5d94ff18d920eac7f850ff8d920a1c5ad50fd8d920e7a87dc6c9102d43e63648542a1ef1b242e150f58c5a0f2c5eb50f38c5a006c6af50f18c5a192c5ad50ef8c5a099474550ed8c5a25fc7c850eb8c5a2082874c62d059d439e31687189cfb29f43788415030d389653e86f11c4a39f2872c86313323302871c863002a3212870c863143a369286fc8630bce316286ec863057a30ea86dc8630dca361286cc8630965435e43181c4a1ab218c3834f8f853e3e3a869c8ab1d1543464cd8e8aa19f05cc74550cd8efa3a2a865c0fb17ad43260f38bd6a18f16945eb50c5893a2eca861c1fb1abd43061a88d5ea0a7232482950bf84c62e4285ec43d172142ee2968b90a173264c7f850b782ae3e4285ac5111f2142ce4448f90a16318247c850af8c463e42856c9b916b542ae0cc8b5aa15315645ad4e9984123a62853c16f198142961a98cc0a14714c466050a1817604e284fc929190942762228da4a137256462c50999556411a84bc1c71875425633d8c3aa12727dc61d509185e62c72847c6791b09423647f8a60a1172ab43e15089840e27e2843c8ef017942164968594a10704941ce508188f6052283fc813069134265658d08a0f7151c83d507d935a41ee2268cd8a0f337443748491002e) (ReplayFast.packedGroup 6 0x33dc96f8e22a5c34b8461a921b1e354b8667b8e231ca23b4c96fcf551692493296ecf951d224b6e5e58e16a5b32d248b852d79682299485752d59732252c8d052d38b8e0e3c968ce171c214b3e5bd8ff2a59b320463e92aaa59731b46348ca510f52fbe0b58eb91ece22548d150519c6e406a739cb5316762e8c6ba8e7316a62d4459d8ba31aea2ddc5bc822d2342094c0b08345225235348eb8b910d7a4142739cb830e5a1e54560912d225202b48d18e731aae49465149250a0a328a47f950f7974630bc76990f70f4a28345c18b2720a23944318822b210e3a3c78d8bab17523fca828ced309aa171c1c792111b7241446e68f51185e34cc2158efd18d2421c7478f1b1a3e1b741978eef1dbe250c0b48bef2039414611586311ca12fbe62f8b819f02460a87bd29b252a47d495c52c599064a6c94a8f0d17462d748fd8d0f16a22d4c962813f12963d9c8d08161068a148444a90f71f5a456c9508b8f17022cdc1298b2b0c022ca41058ff117de08bc18a8fd521de36046bc90509ecf15ac2e3838f1ecd4b2679c8ce70f4a3f8c9508ce0a58f320c79c8ce7151e384c5d18f511da63944318822b210e3a3c78d92bb234648ec6b08d6f1ad6386c76f8cab25814b1654787a517462ff45fb8b5116a64a844a5813f166e468483e8871165242e2961cf3919ce1e947f192a119c14b0670d8eed0f8a370410891d1257f16648044e0da5763adc5068a8f190231f48d084df16f63fcc36f8e0d1a7a3b0295dceb7190231f495d52bda5722a3c5cc8c2f190231f44a58e51234218c411590871d1e3c6c75b92a72577171c1c78e0d1a7a3b0295ccc2f19ce3ce47288eb71d4718c478d8ea304554ade7699176a56b2c9c83e52b398da31a4652889d10f54ac65fe8e5717ee47c673e8b1516322c6c8f852a5931a4a92957d1771ca23b4a956cbb11a7a337a955cbb1255334f476052a7990248b2952cf451b9a3d627a1d0871e863942951cd33085634847f58f63244f489c78d52a197364a7e09f8b82a4674a6c6408c7d24654a7694d8c8122d23a8294dcd2119fa3c0c7479226a247448c5bf85a70d222c5a94ccc6f18d2372481f51dd9aa2477294bd1cb160a415a94ad08919023f82949cca9010645f2811cc6f18d6408a948c5b511ae419a947cc331862436a946cc791d813d7e7af8d030c854a2e7098642a51311448335287958a01bc6809120a50b1b7c2e390cca50736dc8c05281a07a493293fcc2d1856361293ecc7f1a7949ee5a78b551eaa343293ccd611b6236ac93a8d29173249de1fc919ea4eb3ad47285273986a445a938c6d3222934466a88cb3077a0acc0674e1f9fc6387c68890daa4df402474b8c269c9f36d413a8c5d069a307465f8e5719c6345446e8c09160a005c8718e4b1c9e322c8c14e4f9ba231dc6388ca9183a0d347278910a4db3e4c74786eb1e3610ac7df926b9dfa3bba934cfb520e64134253836f21f637b2826cfb520e6129c826526799f2499669a91b0a4c73d54686526198ba09d46db8add1a2a38bc8c14ea58b6a2634172901b1dc6219c7bb4f53a2ea33ac6148d0c9d7f3afc0f7876d1ea5341e68380130b223a9269fcd3f1a0d497e79b8cf8a4bb3c3479d525b9d1e3f7409b8f92a4b336049155257910a090492acf631f25494e34f8ffea4a3475c0498f24a49f307c8e550859c464214769924d18523d52926d1771cf5492e265844f249345c473d52479b6e3a1a922cceb22ea2d246865243a1022b9c8b88b491a61490658a8b19247f2b148bf4f0399fa3c0c747923da10e3efa91dca8f17821b7c2a490cd1ab6468a91cc6731d1548de6c191c4a46b27946764f698ad63da2919cbb1246345a4765522f9c222f4470b522d9a7a459a915d0731f16129c6f652299cea3b0a913d08724394896547856b2262384474880251af2434a813c867204d488e79d91f5a3ea2f545e98bcf211a3c3465b8cbb1f0d48865d48bab20061e04800521f96aa33ac5a78c2922ea343290ec22b1f8218c490dcedb23f548666c39016a42f33dc871520fa41e386a906cb4f1a1a48345aa91711cf633dc7828f550c623b6a905ced31e0a482a90acc21184633e2909cbd3179e48467488f95241f32d470b4bf99d6a39447698b55169e388c8fcd1f91ea938967128bf90de21c4c0c34bf997ea2fe4689520d9ea23f42905c6311ca148266548ea89dd71dc400b91051a6a3bac4578cf8a40f138429e9205a0ae480e69b8cf89f6f361c62e8c1f1a163edc3bd92018c7e472a8ffcc1f1b7630b463e8ca91d52415c68a8c090c7e36148d751fd9b5e461a8fdcb55169e343a8fcd177185239ea8fbcb5916ae3404703c2531c0d47d65e98bcf0ad63d9a8f9d1f316ae2d545a791771eaa30cc6188c291d0a39ec74051f396ae2d3c7118d0d185a30ac7408e849e0337e47804f799bde37547bc4d2d9bca25ec6964e4396ba36ec721507b80de147c4c28a7d0de20aa443c877f20f539ce6ef8df91ce538ce6ef8c671c65381e562806f1c0d338e62e8dd919c53f1e6318df91f8d3d2e5da8ca11e9541f6037851f130a29f420a907ca3e301bc28f89850de2013483d4e0f9baa36ac7074fb798ba36d47db51ef9aea377c1fc86189cbf15146f28e5e9f1b353c3df80111f1947b65bf87bf0d0e2a128f5cd4f0c422bf47c651e99aa218843c487229e63))) (q (q (ReplayFast.packedGroup 6 0x4dfc95882991f262d046528d21272a3adc79c8ce7151e320c9668fe517324c8c9b38eeca72b3ea49ca93991dad4d9e1f7936726253d1e79c8ce725c22d047ed8d33085631bc63493111e8e3d8a9d4c2fd05024b6a9ced39d1fc94e9e45c8d2aa74b3c7c77653a38246385a9d0d2a71d6e3f6c699842b1a423ea4115908704823d8a7a3d02b1e8e3b8a9cfd02b1e62261a9cdc987194637047985395a6d62d749538eb71e72339c7ed8bfd17f636c476b8fc70ed22bec6fa90dd1a6a42bc6218d4b205d4b865a092e0a6ff4ac45cd92b4a583386c65192c0a56b4ad4958536ba54e4b3475b8f5119063ce467b936b26fe4934769939526e249d49cd8f26a73b26dc51792daa737381475b8f3919ce2a3c64192cd1fca2e6499191a11dda048c17e8e16a733396c81853979a6e34529caceb7259a33dc9268ed31e72320c7f28c65272a4b3475b8f5119ee4934793881518ca3ce46738a8f19063f947ed8bfd17f62e649918eed271e186c8498e672146140c19b9030a72b49d49c98e671c362f2c70b88cf2326003c78b8dcd1e514e4e6528c1d102a319475b8fdb19062ff45fd8c6d18d22fdc84990971e2e44fc74a914120b6394c8389189101633029c8cca5183a20546328c83259a3adc79c8fe5272220546328eb71fb62ff45fd8bf7212630ec78b8e952282148c82d9071271a40c29c8ce671c362f2c70b8503119e40c472d9192a71f3c5c6e68f28a71b08748c4538b9c5a464a9c4cd2b184d4e1e9ba82aca70b27fc7c5537d98ca306c6dd8837194a4d749be8e38a7073344818538186c63b729bfd36b183636ec9538c6d18d2319440a8837194a4d7443d937d9b3e448c1564e339c6640aa9bdc81518ca22149bcc3631c614d8e43492a8a6d74a9c9a9930115ce33dc9b592a71b0e4d729b5d24d1cf634c4958936b1ca218c41158f51113a4d8c7935371a6e23f929bbc3ef184e3bec80a53759eca40f49b9cd991a714dc622a855325b54dbe76f8daf17014db6952861b20554dae75b8f3919ce2a3c64192cd1fca2ac446392751dda2e8c99153698a0640c2984d309202d4d9e77d8c26a6c7421c75b8fdb1a6610ac77e930126c604a414c8fc31dde22149b38eb71fb631ac5fe8bfb18d22d7c8498dcd26c94d9e8b881472062186c7a28dcd1eb14d967a2901aa6c72e6c59d90871d6e3f6c699842b1dfa3ce467382d50f4a4b347a89301190631ac6368b8325fe373c598886d22e23f0c0a390611c8210d483290311bea16d444283371ec63bbc77692fd168639aa9b0cd03091643329afceef0cde3b7a9aecc1f106e4acc9add13f235d4d6622a85531a314d5e4db8a2f1a314d566d78d38a6a73b4c44e9280a5ef172c44292f6a50333dc9268d87183e20dc94082ad25954d4679b9182a69f45b436c8e62a69b3944318822b210e3a3c78d8cb9197a4b429a5c5291ee148f69138fc324794d265a7933f9ca218c411590871d1e3c6c65c933ea68f2a3c96b8d5d1ab2468c8d28b8917e24a147b653459af241029a1c09b03260dc496e5341894631846d7871117014cfe65e92d2a5cb4b9498e533d9eea3b62913c6eb085634847ee8fc3244d4cee0b091290d7a40147dd869f0dbe3f525bdc8bf1e72339c5068fff151e320c7f2925316f6385c8d285bb1a06356c94253398422460a993d0051f761a7c99352e19a8e1ffc8575315969e1bac21590871d1e3c6c6388c732629478e2858fb4a66b30bc99a52f99b6a317c5c04b7999064a6c94a8f0d1676343c5bc8f671ce64a8467992d496f32d4c5d18d7516761e945068b8325422de497c8e73200635341c785c71452432c8f190ba97f3348467b8eb51f522fe411590871d1e3c6c61792e0a6374c1498d8e50a66f4c0457390811a6245dc6178c291da645c499acb5526394cce7e184e91ddd4cc60b48b818b963f265c08fc8a65f3e0476c532d9956386a995d2751da54c3684392bb1d6e3f6c699842b1dfa4b347a88f3919ce4b5c2338d471dde3d8c4bd930ca6534a9c95d8eb71e72339c5068c83259a3f949808fbb200a4c94958908122e21a7c993ce170dbe340a992d2bb1d6e3ce46738a8f259a320c7f28ba323422fc470b923b1a054c8e6b78e772346385c0128d02a6432d445a992fca63f30d498ecf1b1ca24c6e7478631210e08aa98ccdf50b6a42bc6a38feaa62f08ac3188e511da54ade8408e51256d4c5659c8deb18de080497490af1c0a351c8338f471dcd4c4e6358c691b9a406a974ca8f17462ce497491a2a62337d42da90af1a8e3d8a987ce490f353d0e91992cd260a3a3c7a152fb9eea4052986cc8325364a547868ed325ea2a3c98691a317262e7476f8db5153e4bea986cc8325364a547868ed325ea356496b530ba05a4c266d19008a60f2d4c5a88bfd17ee08e4197907ca60b384c7ed8f1aa6072e8c70653019ea23f4297fcf2716764a8297ec6010dba094a97dc5cb25ed4be65988bfd17ee2d44116907ca5ef31ac6348b81203d4bd694d929519ce47d479c8e511d6e18c411590871d1e3c6c65c8cbd1ed14bce8438e8f1b6a10ac77e8df309e610047728f2b205a34bc54f92f2a56b2ce45a68b4b17fa2fdc5c18faf25694bce777838922d94bc624592ef9b024332976c4f320714bae5e090cca5d3356485752e7a3462e747288f22a5cb32f465c92e39fca4b6e96d8e1aa437) (ReplayFast.packedGroup 6 0x2d2c9b58eb71e72339c96b8d4504a635646a592e127724e9c63293731b6634e40078f1727914f467768f471a06385c4ea8ff317d6404c6fd93c29dab372476a86a3227e46e29e7cca3279b37048e853739d6e3ce4673816b1fb634cc2158d211fc63ea493a822b210e3d8c6e28f1f1b72055427981351dca455480b900911724ede6fd93879e462e5c68d4fcda7723adc9b593a71fb634cc2158efd1e72339c1e092cd1ea2320c7f28cf7190231f47e6924d1da6394493a863104564e1c2338eef26823b7c7638eed1e8e35c46818e1b1a7a385c76089d5063635ec9db9040a70f3adc9668cf71f9a49347698e510c6208ac84393b924ea4dac9d38c651fb634cc2158c831e723f946739387277233dc7e6924d1da649d49d38c651b6634e40078f1727914e1e7768f471a06386c70b8ca3270e37d42858f631b923cc48dd81351eca4dcc94c4ec798ca36cc69c800f1e2e4f229c3d36b1d6e33dc9268ed31ca218c41158f3919ce28347ed8d3308564edc5f353c99b9a3ca27e6ceb726d637fc9d38c6519064b3479c8ce718363f349e48deb270e306c6148c651b6634e4007913f1d8d4e1e7768f471c36112c9c38e38a7933f349d38c1b1d6e4dac6328f3919ce4b3464193c91f9a4e9c60d8c291bfe31946d98d39001e44fc9d753c99dda3d1c70d8ca3279637d49e4937523761da46cd8d38a7974dac64192cd1d6e3ce47f28ce71e8e340c70b89d5141a3f6c699842b17ce3fcc49f869f1a1e3b4c7288d871dae18c43b4822b1c6a421c9de8f62a75f1be4763ce391d8e4eba9e4cdf50dbe472c70d8da3194647429e3cf1f1ec54f166fa850b2396362c7b14fcd98524ee49d38eb726d63f6c699842b1dfa3ce467392cd19ee388c6908c83190231f47d4927504563b4c7aa93c108ce2bdc2dd8eef278637ec1f78eed1a7a3b046bd91c4a7871be46528c65184e0cac71d8dcd1e514f0675b8fdb1a6610ac9b5908727823ce46738a0d19064b347f293c30df2421c7478c1b18ca4dac75b8fdb1a6610ac77e8f3919ce283464192cd1fca3af49b38f632702400c6fb84c305de45b47e190231f994f0e7768f471a06385c4ea869f1fe54f0660d8df50a1638e49d1cf63055a362c81e4fcd97ce385a811c9532046202c04e8eff1f994d9e6c58a21277e4d9a95ecf3123654efe81e84f29d7b421c747936b1d6e3f6c6998f3919ce28346f990030986017c8b6538198362fdc2e093811ddd4ee69b58c83259a3adc79c8fe519ce2e6495d93ab2772048c6ad8e171a061b7c97553a79d6e4dac7ed8d3308563ce467393a725ae29949708d4b1ab24ee475e92b70c623ad46d8822b210e3d8c9de8c63277d3af69b58eb71e72339c3d293bb26fd4e9e75b92cd274e3b4c72886310456421c9b58fdb1a6610ac77e8f3919ce28343d28f5119063f949808ae718d631b46528ebd194a3adc9668e510c6208ac9b58f3919ce320c60f92bd24ea318c9d18c63183e30a4843936b1d6e3ce467387a51fb634cc2158bf71b6634e4007876915f644fc8a08eff1a6a3c449e093b11f86177c9e18b3b17364eca9e1cdf31852421c747936b1d6e3f6c6998f3919ce283498092b1210245c46c3805f239645b46fa84c320054f066e69218a7473bb47a38e1b08964dd48dd8d9b1b464ed469c4ebd9a624ac459d8b9b139a2e0c6e7886d1f860e0475e8b9b26d6320c9668eb71e723f9467392bb275648ec68193a29d7b49d4631935f1dda3d1c6818e1b1c2e27549db90051bee418475e8ed6a77f3a6c69c53bda6d63adc7ed8d3308563bf479c8ce7141a320c9668fe518de31a478f8eed1e8e340c70d8e171b9240e46f9897b17ce119c77753bb939a4ac29dcd36b1d6e3ce46738a8f17324aec8d153b7a10e3bf4355893f1dde3c3c7b1535f98c636cc69c800f1d2a309c1f7821126bd4ed671f91b2a76721b45c153b1983e32946358c6d18d20e04831887b10164ebe2258d18a75b421c77e816907023bbc7e185c105de400a9d5d36b1d6e3ce46738a8f257646829ccd17121013d1e36f8bc115b23d1a9b3cc6f18d2362c6e29038a57b30a49b58df91d6e3ce46738a8f19064b347f28e1326024af45cc92bb22e2468484081232562385c91d8d02a74f4dac75b8f3919ce1e948bb90812562343c59d89cd25414dae75b8f3919064b34953939d26d54ea69d48fe49e8f35e486653a19e2e428a9c8cdc91e614dae75b8f3919ce4dac9c892e11fb634cc2158fe327423d1c12092a6a7433d8c843822b0c62394467053919e8e4a9c44e8ca526d63adc79c8ce7151e320c9668fe5190231f4970939118ca0cdc4428eed272a4e8476b800f1e2e3a548a38f29274e309a987cc1d113a38e49879064a7233adc79c8ce726d64b8495387a51fb634cc215939104824a9a9c8cf63210e08ac31892b724ae4e4e958829926fd4e565cc93229e8f4a9c44e936b1d6e3f8c7a39087045618c47288ce1259a3adc953936b113a3d1c843822b0c622d045ae8f3919ce2a3c6418fe51fc63b0c690939518ca4e4c9c88e671f52386c5cc8bcb0ce6385c85785031a96356481891ef0a463a347728e0ea72b4a9c44e936b169a2d2c75b8f3919ce1e947f18b411e8e421c1158631256e3944958937f040242bc6a2825304724e5462f8f22a72b3adc953936b113a3d1c843822b0c623ce467387a5256e)) (q (ReplayFast.packedGroup 6 0x33dc9818f3919ce320c7f2936b274e38149eb93d9249a3d449dc8f26a7af4c0c9d38e0526d63adc79c8ce7141a3f6c699842b1a4233dc7d4927504563b4c843924d24363a3c96b8a6525c2352c7dd8ff31ec637cc6fb8315277a45b4200835f1e5634ba9dbd303276e08ac9b5930115ce4f5c4e692b1210234c498692b6a7af4c0c9d38e0526d63adc79c8ce7151e320c9668fe526022b9c9eb8ed324ea4f6469892b117464c8c91d8eed0f8a386a9ebd303276e08ac8438e8f274e38149b58eb71e72339c50687a51fb634cc2158cf71fc645dc926921b21024f5c96b8a6525c24ad495892751a963eec7f98f63173e37dc18a93bd1e4645b41af92f2a6074c0c60d8dbb274e4dac75b8c83259a3ce4673932718ca3bb47a38e1b198e331471c82ad2246367c81e530398524e9c702936b1d6e3ce46738a8f19064b347f2930126063b4c93a93db139a4ac48409171264e3bb47a38d6f1a063a6c8d253dba6063b4c75b9275183e3944318822b210e4e9c702936b1e72339c5068fdb1a6610ac9ed93a31d6e30a49b58df926524b34980932520464e649584e9b89be385a993c7c5108a3462981d36b22ee420495889cd260608ac84392cd1d6e30a467b8e231eaa4e9c7028f3919ce28346418fe5264e307c7ed8d3308564f6c81193a39fe637d428593a32595408e7478df31fb634cc2158c831e723f946738df7062a0bbc34f916d1f86385c8118d031e8e3bb29d3d36b1d6e3d449d38e9b1bd6273423385df27822dec9e193a71ea242047939176a7874ac47938c1d18c63f6c699842b24363b5c0078f171e52416c1b18a4527852dee9d38f511e4e4dac9d38e9b1bd63adc5bd8c1d270e4aec63293c1194a16ec23388bf1e72339c5068fdb1a6610ac64192cd1fca33dc92692d725c24d1c6ae8fff250a37cc70d8ed51ec64de47c94b7ba7824dac74d89cd26022b9c95893b7210234c495b822b261b45dc9868eb4a7833adc9b58ca51e72339c9668c83183e4f046318b7b275e34e46cc8d9b1b663bb47a38e1b08964af25bdd3a726d63a6c4e68f51256242047939176a7834e9c7a88f2726d64e9c74d8deb1d6e307c4e693c121024ac49c392bb18ca30a42338fdb1a6610ac77e92cd19ee388c7f18bf71eaa33847288b7b0c6237cc1158eef06c63b729c3cfe324ea33829e0d3a71ea23c9c8bb4e9ba74e3d447938c83259a3adc79c93a71d363bb49e08fe3270e08ac3188e5119c13a6e74d93cb18c24f049d38f511b6634e43b48e351e4e3adc79c8ce71fb634cc2158cf71fc649349708f1f1ec6421c11586311ca233829e5d3a71ea23c9c9e093a726d6320c9668eb71e723f946738cf71fc64934670927525764f629e0ce9b274e4f02996d32d10f538361778ff2a75f003c89f8c61185230746ff93aea7833d447938c2919ee388c7aa8fe3278208ac3188e5119c13a6e9d38eb71e72339c3d28fdb1a6610ac9668f5119ee3f8c6418ce11e4e39448bb8631210208ac8438e9b1d6e4b347f193a719c23944318822b210e3d44793917721024ac4652936b1fb634cc2158f3919ce33dc7118c8316ba30a460f8f551c1a3ad463193cb1d6e3f8c9d38ce11ca23d44793917721024ac467b8e2318523d547068eb518c6307c318822b210e32949b58fdb1a6610ac77e8f3919ce28345fb8db31a72003c3b4913f1d2a450477f8e35278a3c4475e93b126e63f0c7b182ef275a400c61393c71de94f2e7768f472796386c6fa850b26ea4f4a74dd24d27ae4e1c97092b51d6a3bb47b18b931dae3a6c78f53d3a37637247b14e0da6d63adc79c8ce7174638329eac6a325314e1e75b8f3919064b34673936b1e8e386c8438fdb1a6610ac77e8a0d1fca33dc9268a6525c24e1c7b186ab1e1e3bba9edd36b1bf23adc7ed8d3308563bf49668f39190605a431f818927b630a498193d504563bb477786ab27a64ca499553dba6d63adc7ed8d3308563bf479c8ce7141a320c9668fe526022b9c9db822b1dde4f6c769927525764f6469892b1258e2e8c91d8df32756340c8028bf11c2d4f6e67b9177249a42045a58b4d25fa4ac29ecca0d14ca4d1c7f953d7a6d64aec75b8f3919ce33dc8408e7b2562299497453d59d6e3f6c699842b1dfa4c0c11590871dde30a49b58df91d6e3f6c699842b27a63b4c93a93291be617049ea530398524dac75b8f3919ce33dc7118d210c623ea47288ed322ee3d54840930325614f569b38f62a7a733dc71191771eaa420499092b0a6673bf49999086a76f4dac6908cf70c623ea472892bb1da64edc532924ca76f3adc79c8ce71a4233dc3188fa91ca24adc76992b125d249329e1cfc31f254d0671f8ed69d8f34d490c5373983e31bc6348a2126ea13cc77153c78b824f1a99ccad913aa3db29afcca51b6634e40078fa326be4ce40b48eeea673373433793391dbd4e1e5f38fbb1c2e2b6468153d19b6a4cc27e6ced31a1d4e9e9b58eb71e72339c0b58fdb1a6610ac64192cd1fc64e9c9dc8fcd16962d3496b92e11a9635646a2825327a237ac23393871d8e4dca9c3ceed1e8e386c6519387183a3b547b190871f2608ac9a086311ca24edc9e153879d6e3f6c699842b1dfa3ce4673816b1a423f8c7d49275278608ac6fd8eef0b964e1a9e8cfcd26d63adc79c8ce725ae35646ae8a65274e0f045068c83259a3f949e88fcd169a) (ReplayFast.packedGroup 6 0x1dc45828e491a2e444a9c6d171210239ec5a0937f2632446c70288c7145e46848d181231ade385c748531998e23c6c98c511b983a3194652889d17ee4acc98782ad0fea38ec88d8ee920b64e348384fcd9f9a4ee470293a718522fe467b8e2316f24ae49198f431e723b4c6738f55151e4b5474d52b9a74e2d7499b89cd256230bc45f8e0518524a6c94a8cf71c46320c78685bb25724e9c2dd8c8325364a5478688bf1c0a4c9c74d8b9926cd4ae62b591f525723b4c99392c51eaa3a4474d92a325aa24fc6be8521225244c487786bd24a6432a5bccfcd277238149d38b5d266e30a45fc8cf71c462de45e68bd124663d0c79c8ed30eb6339c9938f55151e283490892c31ade4ac48d29381259d2de67e693b91c0a30a461793a717f24a6c94a8cf71c46320c7868b7926ae2f5c9d393b91f9a2de460d8e05185e28349928b9327021be49628fbb254637cc2e09360a64b283454793a717f24ee47e68b7919064a6c94a8f0d1c0a468c8d08d5b1ade4d5c9c08ff317e23db49084bd78ad647d495c8e911da635bc9c092c51eaa4a8c49f8d7d1f764cec35e91a3234a2e2426f8e8b17ad4d869bc93d09edb2f049425357a64e4ee25bccb791f9b4ee49d38fcd17f14d9e54791a32342356c6b78123219a4842964c41f1f353f367028c29185e4e9c67b8e2319063f34964936726ae08042dd929d1e724c6c6738fe51da64c9c9628a8f1eaa3bb49518d6f1afa469486684df1ed94d9e9648fcd26ce3ce49ab929ca5933f3470293a716ba4cdc6148c2f19ee388c64192c925624d5c94e8f392636339c7f28ed3264e4b145478f551dda4a8c9918d6f1afa2e248d284df26c2385a7e6d29b190231f45d88d3d26ae337a964cb3b274e2d749ab929d26364b247e653b9985e4e9c9dc8bd51e363a3c843822b0c62320469e8f4324662ec45ae933717f24a6c63e932519be343c4e684670bbe4ac49e88e73244d343e9dc8bb1190234f494d8c7d274e2fe49198f43185e2f5478d8e8f210e08ac318932519be30a467b8e231da63d5479c8ce716ba4cdc9618d0f25614b0e59d92c2a64b3ce46738ed3264a37ac7698b5d25014c969d38b5d266e4c943d28b3b17464f6c5c15325a6fa4ac2994c8b91f6d4e8e4ff8ef8a68f31ac634898d25e7221480d53b9985e4e9c9dc8f3925e64a745bc934708ce177c9e88e73244d4d1e94d929527724bcc79c929d16f2320c78693a717f21be46328ca5185230bc9d3929b252a33dc7118fe31b0e4d6c6fa844b14424a8c687856b23ea4ae47b38e111da62f046c08f5521de14849a38ce09d373d446148cf71c463f8c6708f27265b4cd47aa4e738df231946528c1f1b0e0d8c9ad8d15089607cc68c8ee921ef202c83852c59b1628849ad5381985e4e9c6fa850b26b6362c9514d0f985e4e9c6c3935b14424a8c37c8c6516ba1bac2158efd141a343c54793a70df231946528fe3266a4d1c6704d0f9a1e3b4c72886310456421c7478f1b244237cc9c0535b983e4d6c71c5347983e36ec9a38fe296f34e9c5ae933717f24ac44e68b3b19064a6c94a8f0d274e2d7499b8c2919ee388c6ea8b7917464e9c5ae93370f4a28345c192c523f648846f990f6a58b4e9c6178f1b1d1e421c115863127b639447694b79a3ea4ae47b38ed31eaa2de49628e72a7b730a467b8e231fc63d54728813f19c14bce6c3935ca7a31bac2158efd1a423bbc90e926ca6432f04912530d9dbe4bde54f92f6a7734e9c6148bf919ee388c7f18c8319ce38649728a8f1da63d549dc930d241e4b54670530da61a4d9a9dccc83274e339c5fc8c6d18d24ee49908c1b241e4f449798d8727b640f477682ad1e8e4cb29dcd30d27714d9e57b8201185233dc7118c831c324e9c9728ed31eaa339c5478b5d266e3f8c958829917464d9c8ce894b19c14d9e6ea8c1f185e4e9c6418e191e36339c16a8d5b1ab235bc9348eed254634fc9b352f399ce30bc641844b1442386c9518bc125e54f6e6c38ce719064e9c6178c6d18d240f415684f310f63c7c5ca8cab2546386c979cd8125094f4660d8c2919ee388c6418e19274e4b947698f5519ce283461787370a52489c93682ef1fe640142858df30d564a8c9b38eeca41f3f941c785c7241d4c866148cf71c46320c70c93a725ca3b4c7aa8b5d266e3f8c95893211b9a4c1c9368f2318be4f42986cce7151e320c70c93a725ca3f8c63286f9194a338460d8c2919ee388c7698f551b764d1c7f15299973a35ac73b53479732252c8ce8d6b1e464f666c688b91d5234529dccc2919ee388c6418e19274e4b947698f5516ba4cdc9588b3b2642361c964926d253a2634442936b906e307c72153b79fca064c04d92daa74f3adc79c8c83259a4e9c9db936b25364a547868ce703264f5c9a153bd9fca1ab432392daa7af3d1c70d53038326026c68c53b7a76e4c0c9b58f5119ee4f5c6f588bf08ce4ef49dc85bb27b230749d38e0526d63adc79c8ce7078228345478fdb1a6610ac64192cd1fca31ac63492d725c24d1c6ae8d4b1ab23ffc86691a51be6340c70d8e17198e1f145f68e391dda404c0648dfb1eea350480a929924a94f66793924ca77b4dac9eb8467117e37ac9db93031d6e3f6c699842b1dfa3ce46738d2119ee3ea493a822b1da6421c777924d25ae4b846a58f6312f64ef41b1895d1e8a3d629ebceb7259a)))) (q (q (ReplayFast.packedGroup 6 0x34866908ce11fc54c8e2b591f525ea3d9c769924d2436299461a93231bd6119c9e88ce11682320c94d92951e1a4e9c6378c6920c6148489890ed1aba352c6a3938f254638446e4897b262638dc81c532394ca320c94d92951e1a4bd47b391f50ad63f8c9918c3514ca2d049d38c6f18d21484894913121da1af46ae8d4b1a8e3fcc7dd92a31bee0c546f98e0b06be4e3c6978e110d62372471a9038a6473384831cb411732468c8d08d5b1ab2048c7c890b11faa4e3e5e090d2a7774eec9dc533f9a423f3467b924d1ea23c9a690ca8f17ae320c94d92951e1a3f349d38bf91fc63b0c5cc8d21169e4b5c9708cef1a9635648d18e7723de4d242e392111da6486c61a8db91e364a8c7478f1f02aa421c279822b1dca18c481788af1d1934869d382d5151e2f5c641929b252a3c347e686eb26022b9c6908cf718d631b49268d311da64cfc61a938f1bd6273445f85df2562489c6328a4515ee307482d931f0ee22c1478b8bad243a3904724908720c6418471c8e8f19a60c94851916d0d464a8c4e88ef8a71f4e9c67b8fcd249a3b4c641929b252a3c345eb8a8f267e3a2c7a88c3526022b9c6988bf9173228343d28c6b18d24be49588c65271e4c045738fcd1a621e949d38bf91732320c94d92951e1a2f5c547933f186a3d4467b924d1da63a2c97c86f925614e3e652931f17562ea49108ff31be623147029213271e2574991937727a14c8e2e08f1f25454c3e7948ed1184d4c967cc8d9119f14be667b924d274e2cec5c18b3110da17cc6e692fd244e094c9e8832f00ee4be476f4e8b96ae4c7a99fccf71f9a49347698e7b274e2fe4375842b1dfa4c049069171267e4b525ebcc8325364a547868bd725ea3f8c6708c8325364a547868bd719ce3ce494e8d0f1f9a4bd4769921b186a33dc9268b4123ea15ac74593a7264a31941008af71cce3da47088503261e16d49518d471b023e4403f859724554c969d38bf917ae339c79c929d19ee3f34641929b252a3c3497a8ed3249a486c9928d0f186a45dc8408e8b1bd64ac49c9812927a2489c0a388852062186c7a2931297af2f5c5478e8b19064a6c94a8f0d274e2fe45cc93231da64c6c94e92b9169e2d0498f931504024c64857911b1ab24c5a98acc8325364a5478693a725724b845a48bf90f4a1bac215930122e24204958939326294c8e9d38bf9151e1e947458deb1f9a33dc64191fb22ee493490d908125c230d49ab92a31e364c8c958939302524f449138f9b253a3ce47f28d3f272a4c4c776938d06792f5e5eb92fea62f38148d15315a4ae4c5498b52b99da60b547e6930115ce33dc73d8d3125724ac49678ed3274e2fe45478fcd0dd610ac77e9301241a45c496a8e05223631c488952b9a74e2fe45cc8a8f1bd60a6409493d1257230d49138f51028e4f6c8d18e05110a40c430d8f451b9a4d1a95cd30115ce3f346988cf71cf64e9c5fc8b99151e45c47a8894b233a4c1c6b092b91dbd4f6e6b08d6b1dbe4ae662f92f6a71b38d478f4f9b986a4e9c97092a3083e051c7cd8df525d238148188fbd262548e63398b411ab6356491c90b2a6af30d49ab4e53869a30d46418c6f18da31a47718f9b12ba3504281913f1ca6429a745cc8325364a547868fcd274e2fe467b8fe31d164e3495c8bd69d17339c97a8f391da64a74926921b19c2320c94d92951e1a343c61a8b4125ea3b4c8bb908123ea15ac9d393252772319440a8ca51cce3da470885030ce62f0498785b52546351c6c090b31f223a2c03f8597004a48ac74889ff27a214341f790311c8a309a739c7ff1a8e43b2687ca2f136e3da2992cb99186a320c94d92951e1a4bd42b58fe30e5a1e545609129194a22749928d6f1ad63a4479188c718be2d049d38fe31ac235646b78d6b21da3a4479186730ffe0cdc1088e11254637249375325986a2d0494d929523ea15ac6418f0d274e468c73b8eb11faa140c339802521da3a446a38337254616d47cd4bd79ea230d49d393811e4e4d5e8fd931ca70333847f152b9a71a320c94d92951e1a4e9c95c932326364a7416a92cea5734e9c5fc8b991f9a4e3461a8ea30f4a31ac6368b7925623b4c59d8b832636373c436929d244e235c0a39061052a3dd499392b8a59f307461a93a726f64f449678f1b1d1e421c11586311ca14b3e5e78bd325822f4c5e78ba9175a20546328c35274e399c7088e170a064c3c2da92a313fe3be46f99031271e186a960ca2f136e4b42979cc6b18d24bca972ce1925c94c8e9d38bf9173230d45478fcd19ee320c769924d16824b849519323186a4e9c97092a3183a16d495982ad1c7637347945323a53a3ce47f293231dda4b0433990af1a96055478f8dcd1b724d9a960cf3919062a3c7f293231dda3f8c6818e17253239dc7918d611ab242bc6fa815525814d9e9b39016a58738bc8c353679dca13ca993cb5726394ae66e68b8316624e9c97e934727a13a8e9808ae71a624adc5a78ea296f333dc8bb924d21024dfa9c6cc8325364a547868fcd274e486c7a88ed326364a749c68f26a7734ac45d192b4a2274e9c78d8e8f210e08ac3188e50a5ff3f347a88f2724354e367e693a70dd610ac77e920d151e1e945fc930119ee2e6444e938d194a4e9c5fc8b991f9a3d4490d8a8f0f4a4c045738bfd17f631a45a492ff129634c4958919d183a35ac76f88b91e52) (q (ReplayFast.packedGroup 6 0x4de6466800f1fbe4de47cd83631f9a36c4641929b252a3c3497a8a0d18c24e9c375842b1dae38149a18f471ca24d343189253045637cc49f90871eb23d8c9b08494a6f345c48498e7b1f7e4b8478f53619dca3f7a88dd3af22363e6a9d7cf9b1f9a318498193af1dad4c766178b5926394d6e9d393d118363f349818e5598c23b5c1b18e54a6ff320c94d92951e1a4dfc97a8ed326b6486a96cc6df1af22b64877535b9f9a36c47cd8c8325364a5478693af27313fc65218ff0a6ff3e6c9bf800f1e2e3734794537f9f3630749bf935b25b228347e68c6119064a6c94a8f0d274e4c0467b93611f3630749bf93a726b6486c76986eb08563bf490692d9141a3f347cd8c6119064a6c94a8f0d274e3b5c70293431e8e4d3434f8c6f200a4f446f99378a6c345c473d8a651dae38149a18fbb1be61aac9b0537f8df23e6a78fcf63210d31b66368c69089632ac43d535b9f36306c7e68c6118ce4c0c9d78ca50df2464c69c8d971b32448c9ad832b089641c466a8d18a7ab35c43f08d1b090e094a96ccf9b274e4b6490d8ed326364a7488dd3a70dd610ac77e920d24363b4c7e68ab1223631c478d8e8f210e08ac3188e509d47472c58252d99f9a3e6c6309303275e3b5a5c0c0bf0f6605647fa4f9ba74e4cdc7cd8b81139a4ac299bd081266e4b648bb8b4f263e3b4a5c0d3a7170230d46148ea325623e6c641929b252a3c347e68cf716764f543d28ac1225a15ac97a8ed3249a299473990ed254635746a58db11e3e13cc7b29398a7ab4e9c5c093d526ae3a2c61a8c291ea23c9c9d38ea325622e6c9bf92f8a7ab2e046148fe31da62de46704f1f9e3e4f547488e1115b24e3a9cccc631a723cfc0c98f6897034e9c96c8c8325364a547868cf71c462e049d392d925622cec641929b252a3c349cc93a725b2489c9585399a4364e647a88f2697034bd4769921b1eaa4ac47e693a718d631a46318ca526062e049e881692776309c4b88f751b9a3b629acd1cb0ef54d269a49014a1ef318c6d785cb26ee34e25c0cb5316a24bf274dd3a725423a6a91ec6eb085648f2593c1690b96309a913d22716761e949d38b271d35489e3d28b3b274e33dc7118f5525423a6a593cfcd18c64e9c76993271ea230bc5cd8b831b9a2cc4593886d25fa094c9138db127a20cbc5c08edea7334e9c96c92b1260233dc90d8ed325ea1e949cc92a124914eee7f185cb260e3c8a637c6ab13aa40125c0c07717014c9e61793269f374e9c7cd8c6f186a30a475192b127764e9c6378c3518523a8c9588f9b1f9a2ac487b53bba53a3ce47e68c83276e43da637cc6f253a3ce46738f9b1f9a320c9db93ba98df320c94d92951e1a3f3463792f51da6486c9ac92b298df3e6c7e68ab127753e6e7cd8c8325364a547868fcd18de4c547cd4c6f99ce3ce494e8c6f08aa154c7b44f9ba74e4b649588cf71c462cec7cd8fcd15624a127cdd29d1e724c6c6738ed30f4a486c7aa92a11d3543de6f58c29186a3f349d38cf719060a6409493d1244e43dc0a38c351f9a318c7cd92b8a1ef4a7479c931b19ce3b4c6318ca5249a4b849518ed71e1e003c3b48e9521ee43929c8c4c5237d3e6e6528c83001e1da47b28e950a4641c4832880b098a439295cced71f994b269d38cf723f6493498c92e125924a8a637d3a7186a30a475192b119ee4bd4769924d167231bc63492b915823e6c73992a304823b8c09a8e350f3640ac81989af0a064e447b452b998524bd47698fe316f2338298ad3a7186a30a475192b10f4a3d4498a93571d164ae495a92f91e4d4c5661487a51fc63b4c5bc8ce0a5733d445cd8f26a6ef3e9c6134e3796b24c7a989d2b116962d3497e530da3960cf29ddcdeb274e4b649588fcd0dd610ac77e930119ee388c9dd8fcd18c64e9c96c92b11ea24cc490d8ed326364a74575930d27a14eee8b88f551da64c6c94e92b3241a39ec59c931905324f446d888851f8d4cc67e68c63274e3f8c99a829927a237349838f231b5e4cc29dad3b51dad4a16641929b252a3c34959921b1da64bd49598f5124361e9479393a725b24ac49808cf7273239ec8b88b3b25414ace7e68c6326eb307c41b9375055a4aca96cd30121024b6499b53499e8a003a986d3071b624c329ccd30116924e649bf4d219a823c7a977cce725de386a99fc3371d213e6e9d38df50b6a43b46a392a2a7030cac61353b991723bc2677cc7118e641925ebce69184d3f367e693a717f24a6c67b8fe3190231f45eb8bb1179a2f449198f431a7a3f6c79c93051da61d6c6738e8f249a486c547908725c208ac951863119de2f5c9198f3919ce1e947e68f431da6486c67b924d274e3f6c7518bf927724e9c5eb9233260a3a3c843822b0c623f6c79c8ce719ee3f347a18ed3249a4b84951921b17f24e047cd8df50482394a7cdcb9916822a3c7f18ec318de31a48578d4b1ab209048f78e8d1c1e067c71a85b51dc54ee69dc92b11bd60a6409493d11f36489a677ccdf25ae352c6ac8ce11fc63b0c5cc8cef23de48447468db91e3e055445784f326473b948174bd79f9a4e9c5fc929b252a33dc7f18c831e1a2f5c9918a0d151e1e945eb8c8325364a547868fcd274e2fe4980933f169e2d2496b8a651ea235746ac8d2126924c7c8d191a5243645c45c48b93173a42049428edf27764d346da88b917e24cc47f9846727a1) (ReplayFast.packedGroup 6 0x40ba91ecb491f8241ea9c9cc1f089632ac5bccc592365473e6a891cea6a732b4659909c964f32945934e43983e20dc4c68e42a45348a467d53a39cfe33ea9adce23245245d29b7c9ab1a1541ee73f8cea9feb39d48bc52ef958a41f268ccd890482405a995c1ad1d614dd66b291eea78b42248538c7f1fc14d7e81883292065337e750864322d231e466f533599ce0b543ad8f831f6a3e2c6be8f95196e3bb2940cbc317924302983c1ad1c2d33ee8ba8d0ca77336d49dc4e67a33a3a6e3c0919ea4834904740535d8f723dbc69b9056a6073f0477b8e251c4639d476191749c4b49047124b6f9cfe487a956cfc11ce94a6e94d8c8118fa4ab2980cf9b260233dc7118b6f266e4ac49818b6f266e4d749585303a6063e6c265883d17f24a749828e8f210e08ac3188e511da6486c6c38db11d354c0e8b88f551da64c6c94e85490f7a2fe473d8db11b0e3d4460f8ed3264e4c746528c63260634e43b491cb0c7e399c9e890f719f63b7a74dcc1f1f36132c5fc93371fc6329463193031a721da48e5863f1d364f4498390f71e454d767cd930119ee388c44e935d113a3e6c5a484cb25022fe47698c63266a3a6c9e8535da2e23d549ae8e7b089e2fe45588c631dae003c7a2935f1cce3b4a9afd3d11b9a4bca5b7cf9b260233dc7118eb7259a3f6c79c8d331ea210ac5b7935f278a2dba9afd2a70a9220f43de91711eaa39ec7698e5124ea18c41158d87183e3bf46738c83276e318c76b87692396112c70d8f4726be3bb2721cdf9110a361c72153c59f364c0467b8e23278a320c9668eb71e724e747ed8bfd17f6318c9ba9341212d4f169e2889d1f362d24265932b25014f168b88f551da649d42278e7b26bb361c9ae537598c64dd25b7cf9b26022b9c958908122ee45c47698b5116922d4c5b98b6f1a62361c9e292b121024c045739171169234c46c3935ca78b4a9c17b92751b623adc96692b1210245dc7698e510c6208ac8438c1f1fb634cc2158efd1e72339c16a881b1f364c045738c8317fa2fdc9db8ca518c634e400787691d2a472c9e2863f0896288461390711a32386c7b18dfd10162f047a38d811f864bbc77685df1fea3fb447983ef10123ed47778d49133e41ea67dc23919f54cd699b8f9b09964cd47a88bf924363734983936ea7ab172c54f8fc89a431b2c9544cfb865e094a733ccf71cce39ec5a58b4d25f9399e98e932725f94e9e4348fcd977e471274dcb5316a24bf2959c333215d48ce2919064a58b0edc7264f9b9fc63e6c7a18ce1258a3c8c5cb92331e72339c67b8ed3256630a492692e1169a2d2c74d86f9183a3f34631816b0eb64e9c9828bd1179a399c7e68db11f3648cc7ed93a71e72339c67b8f431da64acc614924d25c24a8c74d8d2119f5399e90893d51ccd4b1674d8c1d194a3f346318c671b1a3aa445c8f28a5673a6c37c93a71f3648cc79c8ce705aa3d0c7698fdb190234f45d88bc71f9a4a6c63e921b26064acc962935b19be4a8c28585c127453a6e7f18f9b1e8633849198f3919ce1e947698fdb190234f45d893a7266e4a6c67b8c7d25623a6c59d9353185249345bc9393139a04a49e88cdf247a051c9644e9b99ee3e6c7a18ed3274e4cdc9588b3b1d3630a4926816926264f4274dcf9b24663ce467387a51e863b4c9d3933719ee388c90d8f5526623a6a9a9cb3b1f3648cc79c8ce70f4a3d0c7698c811a7a2ec494d8cf71c4631f490d8f5516ba4a849a989cd19bd3e6e7cd8c1d19064e9c88d937f186a3f34630931926fe3d449d392f926ae3f347cd8f2727923f347cd911b183a32946308c6727b14f2676f8b9725364a546418f0d25ea05ac71b8e8b18c24f549a18ed7001e3c5c9e45319a7a20d8c72a8d150326026c9d052f9a5f23e6c60e931919ee4dfc6148ed3249a30d49d391fb1e36446c7e68c611fc64b5c9708d4b1b624e947918e6719ee4dfc6148ed3249a2d2c5a6931925ae35141298fe319c235646a5816b172e346c6229230a5f33e6c7e68c8325364a547868db12732003c78b8dcd1e51399e72993d0a74b32045fb93a4a6334e9c98c931b253a3f34558937f1f3631847338ca5223630d46418c8118fa3b5c00787691eca3c5c74a914721ca148c7948c270a0622e466d9030a6333e6c9d3931927a24be49d3931927a24dfc61a8ed323f63c6c67b8c29249a446c7e68f9b18c24b8460e8e52a5f3339c79c929d183a4dea9a6d14b23cf2dfc8f34e5386c634fc7185319a6fe3f347cd8c6119064a6c94a8f0d2632339c79c929d1562399c7b488cf2326003c78b8dcd1e514c669bf8c35274e33dc6148ed3249a4b84951911b1f9a3e6c6308fe319022fdc6d88d892632338460e8b97274a3c8a98cd37f186a4e9c67b8c291da6493497092a31b122d048fd8f9b188a4a7498c82411ca54e9645c8ce31dd63452622cf9b183a3f346d88cf726fe30a4769924d18c23f8c6418f39194a4edc6228d391e461da471a93a4a6f322e48c1511b8df23e6a9d7cbbf246d31167e68db126fe3e6c6308c671b1a22e47549057187e311467c8eb31f4148c694d8c8118fa1b2c91853a5969a2d2c9bf8c35274e320c673816b25c24f549d292a2a6ff4e9c9bf93af24363b4c98d911b253a119c9e88c8325364a5445f8f0d25ea1bac2158efd241a33dc9808deb1f9a3e6c5fe8bfb1b620d8c9bc8f171e51))) (q (q (ReplayFast.packedGroup 6 0x1ee460e8e85185233ec6a28ba7256a0b546a6905726ba07cc6f98e3f27c24a0468186731f6e36546cb8ca51d513ede9038d891fd6004c7c553b9a2f236346da8c5d2772481c82b88dd1b3a1dc49048feea7f3384c7ed8f1b1d1e421c7618c2919f62c7c9fc8e84a7fb384c7ed8f1b1d1e421c58f8e8327ce3f0473a8ec322ea388c9208d131dee32ec91e8d0d1b76361c60f93fd1fea36346da89ab1f6e384c7ed8f1b1d1e421c7e08e751d56384c7ed8f1b1d1e421c7e093fd1fea317c5cd8e131fb63c6c7479087163e3a0c9f38fc11cea3b0c8ba8e232482344c9fe8ff5135636d46c6923d1a1a307c6c38dbb19d64ad454793eb00a24d34466800f19f248d43858f3327fe3ab27dbce2518ba3edc9f588dd23fe0144891909ea80304a427d8b82a7ff132c9ba53fd9c263f6c78d8e8f210e4f9c7e08e751d8645d491e8d0d163e3a0c71192411a263bdc9fe8e751d86384c7ed8f1b1d1e421c58f8e8322ea388c920832f1d094ff671287b927f63aac74790871f822c7c7418e751d8645d471192411d0a48f45918f331d1e421c58f8e831cea3b0c8ba8e2324823a146a692b5172e35d479c8ceb1ad62a3c4a5919d05ee467c6868d13183e0b5465d8dd51c264a046818be1004a2f7477686f91b724fd45108feb0026121c93453fb9b0e318470592349d9b36ac76652359b623cfa705cc1f001e1da478b91cb27e318fc68a53e79c263f6c78d8e8f210e3f0473a93e71d554fe67098fdb1e363a3c8438ebaa7ef37cc3718fb51afa4b729f3ce131fb63c6c74790871d063f0473a8ec322ea388c9208ef727ce30a467d93f71c4a31949f38e131fb63c6c74790871f8239d476191751c463bdc7419241163e344c29e8c2919f64fdc71284e10f72307482b80171a6a4fe47098fdb1e363a3c8438b1f1d063f0473a8ec322ea388c9208d1327ce3bdc29e8c2919f64fdc71284e10f72307482b80171a6a4d746f98e851a8a4fc46ca8d97194a3aa29f8d3f119f14fe68bc8d8d1b6a33e46ce8ca51d514fc66c48feb1e721ffc2438013266a1b8c93653e19f82359c6b58ead1e66194c7d053f79c263f6c78d8e8f210e2c7c75d8e84a7cf384c7ed8f1b1d1e421c58f8e831f8239d476191751c4649046898ef7247a34349f38e250f724fdc7098fdb1e363a3c8438fc11cea3b0c8ba8e231dee4f9c7128c65172e384c7ed8f1b1d1e421c7e08e751d8645d491e8d0d1c463bdc9f38e2527c2361c67592b5151e4fc47098fdb1e363a3c8438b1f1d0639d476191751c4649046898c1f1b0e3a149f1848724d94fc6799894b1ad646748cf8b6d1c0a36849f88e131fb63c6c7479087163e3a0c73a8ec322ea388c9208c1f1b0e3a149fc8e131fb63c6c7479087163e3a0c73a8ec322ea388c9208d130f724ad437e937f002e34d467c901715361c2c3718e0b1d5a4b743fb9234a7f3121c93653f79fea36346da8c5d27d948be5e6922ea7eb1ee46c391af23963c5c0cf905d27e7301c67c53f19b724b740d693ef804a4b42798ca211d8d368660f8cab08964e4c8d98da11e614f9e7098fdb1e363a3c8438fc127ce3fd462f8e131fb63c6c7479087163e3a0c7e08e751d8645d471192411a264f9c7fa89ab1b6a363491e8d0d27db307c6c38dbb27264fac0289123214a4d349a953eb9b0e46cc8e58f7f033e4fa673c8c0d19f12de660f8d870c7e26bc8d791e716f14e4e60f8dbb08964e4c8f391aea7cf39d47618e131fb63c6c7479087163e3a0c8ba8e2324820cbc74253e59442055476353e39b621ee49ec937f0ee2005c8838d3523223b363858cf8a07f132c950510b960a38d43b8910b207e3b3481b53e18eb63ce29efcdaf1d0d4f765828ea91b3e472a7d3cfa720e14eae41e87bd24913bd66b38ef4a58f17f461353d397a62f3c9604b799b76361c60f8b78a78f13149e6536b9b0e4daa7d3cfa723293bd64f28e14a75b44c4056537384f20bdc93153b18996113c9314ebd9fbe3d8a967c83d0f7a43c27f0ccbd19723dce5e68bd11ee642245d88fe11e764b3a788c83d0f7a498a8a0c78b1b7d4f2e65e8cb91ed23b7667e8ea1197e4c1479d8f0d1d372ec466f51ef87f23a6c8f752bda0e6358c6c18ecb19521a5c016907e9e832f548fa8f41188a45ca76acf7720694aee6f98e8f08560e242e0916d1ec64e1e54d8d8920593e166be8f84a787307c41b8ec79b0e3b1c8d84b7b8dd610ac77e93c11e3630dc61c8e852482408c7828630a483490458d8e80a78347cc7698e511e0a18c2811ce23268e2d3c5a48e511e363b4c61a8f549e8315ac5e98bcf1e8232d48b75347a68e3c6c5aa8e511da647e29a3cc2f1db64932889d3db24f630cc6189112a7b730b46159113a482344a967cc791d953e762a28f9d1cbe485a97fd2311ec54e3689680aca3f347e4711539596de3c6c73f8e20a62f148c81552c3983a14a438892c31ee14eee6d793baa56b339c79c52b995ba3a1c74f907ea50b2f0c5e48d5ea7774eec8fe5315a30e4eee1939180a44f14a46d7871119c53a9620f8ea4a463307c6c58a212395311663f8fe121114f269e49056a74b30741a68d14a7b330749bf93c99e2e36c40078be4a5f338440128e90a633141c243907ca6ff14a468a511b92f60b94602533199521a5c7cf53138b9a303c80c52c99316059c87c90eb201e354c7da4c019802) (ReplayFast.packedGroup 6 0x36343b880172412392c7f788dd230d41de83b8fc2a84b373c1848fc30bbe0bbc70689f50dbe3fb40ac8f86a40348047e09406a8473a84a01925ca403501458f8e8327c249046898fc116de4804a028c65280a3f045b78b1f1d064f849208d131f7e3c6c91494171fea2c8c5928d8718361ee49f68f331ad614a484d80171a6a3b3475683f91fd14806936941f18ba121c7fa5421871e171c7c34e0d8bbe3832a0fcfc12452306c3dc941f1b0e306c3dc94212402365c5bc54218c7e4a5aa0fd09b283b48a46c38b05239636ec02884871fea363475451539b0e1ee46d891531b62361c60d87b9240218fc94b5153a136005c69a8e4b19f2303471484871fe948066c38c1b0f72301c67c9201033d45466048c0b180e14a46c38c1b1b761ee467c93f5119a067c1bd836708963d148a7915122a63b6480d918f0a262ad47c29043239e438465690e49f0b323c8d54fe99b0e2c148e58df5002e3dd469a8dbb00a20d9c5108feb2592365c75452c993ca2e5c6c38cf92432374c6078df31db237ec9648ef4a7db361c3dc8db10a52426c3b8801703e6441c69a8e3f1d9a46445f25417983636ec3dc8d8d18ba36d45bc93f526fe50660288ea8a4cb361c826883724c9503e6d7940ea80731fc77952279836489a84dcc1d1a294c560d38da9262946d66d78d8d18c247f46718e4b135e46d484d4e7f9ada39fc675522798c218ec6d7922726fe069c3b881f3220e38fc5b0d19117c95016a028b61280a2d345a486eb08563bf46758f050c62500c8438e8f20463944a0c8e24a80748f4a024b61a47a421c5bd8e8e99df2ac444e8ceea8330cbc7e78db51e4533be6778e5b1dad4d869b084f2a0ef04dc830504d830a221479e5405a80a421c7478b7b280a421c74786eb08563bf45898f050c62408c712904d20ee1b7484386eb08563bf478286311ca2483490f8eef28320cbc79186eb08563a3c67e922316263bf4782863120464f6c5cd8b23164a36d40c28d87185636ec5b08b3f272a4ff460f91ff28063a84a0b8db51b1a361c74786eb08563bf478286311626408c9ed8dbb16c2316c9c993b90b963a1aa0bcfa90a922e0c6e7886d1f8604dca0b922b1ec541de3188e5119c2487a826cb13280a421c74786eb08563bf478286312046389478d8c2f1c4234347288ed31eaa373419786dd164a2c8c7918eef19c236d47478f1b0dd610ac77e8f050c6239447698c39204630dc9208d13197e30bc5898e25167e4e545cd904d1b6a3a3c78d8cfd1fc21bac2158efd1e0a18c47288ed31872408c61b92411a2632fc6398c71185e2c4c71293950e5a1e54894907716263a3c375842b1dfa3c1431890231c4a36d461c8c372482344c65f8c5b27da3fa4a088f63001e027430d8f85107a34e455893ca9f0b3a3c67e8fe1197e32e463a8c7318e21bac7c29027279541de7d493b125aa381462f94110c363edc9e58885150e419a826d04d1b6a30e4375842b1dfa3c143189023186e49046898cbf18e631c45898e25167e316c7f494112542186c41e93cb110a263483b504d9f524ec495094011bd627347e193cb026e221462f85cb2099505e90f8ec3175e2ea45d694171be6507491054179b6a0614a0b852126ea3a3438581a7205a44444df541d9df2506e7f38850a82f439c875854d20e64af45df8d531ac6505c0168ecaa8332c4c8438e8f0dd610ac77e8f050c62408c9ed8eef030a361c6158dbb19fa3944911921f17522eb456090eb065e3c8ca0c80131a9241cc77c8d531ac6360c6f98ecb005a505c95e54199dfa3bbc843922b1ec5505e6da8d8d1d3e3b948929185205a22c48ef522b9b6a06147ef9231033d4136a0a8e9f1d0d3ede1c785c71fa9409e4c6888520513e1689680ad0a163e1487d916d1536409a87dc4c313a2400a7f4cdb118e237ac4e68fe927953df68438f631dfa3df47774fe9910a3f1a9f6cc5b135636d465f9411119a3f7aa02cfc1280e2c7c74193e124823a145898e25163e3a0c9f092411d0a3f049148d871b763efc5b78f1b1e06344c9fe8c1f280a36c47df8b1f1d0649047428d13065e3fd46c689ab18b64fb2a02cf33065e3fd46da89ab0dba2c8c936940524522c945b7872d0f2a2b04036912922b63fa487590fb1736361c6dd8dd509964ffc9ba92d51ab635bc7568fb71bea28847f5904d1f0648ac1c790f49f6f069c3858e051b6a317c7db5405a3fe500ca028b3f254233ac73a8ec2a82b125480c8e5f005a427aa09c9cd170550467d18e2b1d0e00b48a64f85a25a02b456090eb1be61b8c7da8be71f163e12a07cbe5281b003c57d8fa31c563a1c016913aa8174c4c79e53bf983e361c51093bf1ce150260b0834523ae2e42a03ce751d553cc660f8f30a80b132c6758e751d85500e4e68c5f1b1a4f9c7158ef29f6f363498a83bf1d3e4ee4723910719563edc8dd51ff910a4f0a9ffcb9b12964fae265919c9f6f463c6c98f989e633fac69f8f30a7c33f049ad53b99c963e8c9a990a6a7f33f049ad53e78ef6392c7d1935321ca32ac86f91b596fe46d29fed3fd1c263f6c78d8e8f210e4f9c7e08e751d8645d47118ef71d0649049fc8e25163e344c27087b9183a32ec9dc93fd1c263f6c78d8e8f210e4f9c7e08e751d8645d47118ef71d0649049fc8e2518ca3a3c8438b1f1d063f0473a8ec322ea388c9208d1309c2)) (q (ReplayFast.packedGroup 6 0x3ea46b594031b0e30bc2948c1d0f722fd46d58ecd119a3c5c84d905d18964542a01ce8d07f247bc8cf8e051c86500c6328deea84f483478d8c7118e631d465c8e21284e39449f18ed31e463ea48d593731dba3df429487b90026409c96e86e31de60c643309019092a38ec7944f7d9ec63df49b08d8905ca25746cd910b227e426c6288d16a3572e5c375842b1dfa483478d8e211d8631d46388a8f26ea48ac74693931b564b849b0508b9dde422c9068f1b1c4239442438f22a11718c46178f1b243e39442438f22a04f337c5df831b246d3e1677287c8a4572e5c6b5894b233940f679893951f822c4c375842b1dfa3c1431890231c4a40f4375842b1dfa3c143188f3120462c4c71293951f8250b467e8b3f28420b5454787a527fa0614915920d1e3631c46398c75197232fc7108e511da60cbc7918db526c2004c6a48fcf1a1a3d547c28de51baa27341008f83204e422a7c2d2a127623ea462d9411281e233415283430e76464438581a7262a3b3479e8e9f1b222ad4371832b208a05a47c291ab194a45ba81ec6dd1ddd4e4e6868edb1ea945be64a8e6ea04f3e0c6da818518b65044a0788cd0686186c8c890270e16508c9fb8f3ca6c337948438f6326c23df2845cfa927fe356c6b792689cff3b94816522b830a4e547e0908719fa1bac2158efd1e0a18c416a8c2f1b76361c60f8f1b175a2ea45e78bd317aa487c7288e17065e3c8c6c68db524563d8c0098d491cfe41cc6a988cd033e3b946b18d7d1d8e3d1495e90e10c7e0d9c225908b196630148b9894322dd354e5d48bad1be625ec9d0cef91ec539fe61792191e3637cc5d68ba91df1496e9508b831eaa3ebc686541f835e3b628a9c4950c76128c2e5941502ea3b62913c6071b8a40d2798ce8f210e3f04a038f311d1e421c91e8fc116de2c7c74193f92482344c9149421244e454c799941f1aea35346b58b232501489e74790871f8248f45b78f03163e3a0c9fc92411a2648a4589942127fa389491386dd1e66496c9364f319d1e421c7e094071e623a3c8438e7f163e3a0c91e93f92482344c7e0922916de50849fe91531e66507c83d8b9916de48a48a987b9183637446c38f031d1e421c7df8e83162a2c4c547816b1ad62c8c243926d233a467c70287811c86500ca118def1896314459293a11b3636e46d58ead13ca3bd46a98b6d2726013a6a9ce050dfa33b46a984e7207a46ec96e53a18a521ee460d93f522a2112c9d0905ca83f3fd462e9417283e49b29c9d0f10bf537be60d937f1b424e8283dc94b20f5354e6fa8f0305aa1bf4676900f09ce2f8c6a992691c2e3fac748810d2845454e630915327da49b2798ce8f210e3f04a038e8f210e48f49fc8b131c4a3f049148b6f1e062c7c74192411a2650849fe92271e66496c36e926ca4b7361c54787a5030a0cbc7fa8db523fe496c2658ceb1cea3b0a92dcdb5030a37945cd8b3f26ea4ecc756925b0e163b340d388cd1f462c747158dcf1706273477953b3973604a49d95227a4522dbc9138db11b0e36ec74790871f7e3a0c6f281851e6237bc1978ff51b1a316c9c993b91a16460c98a8c0d128600b467c819f06f6473c7fb8f48a44f1b749364e7f9d1e421c7e094071d1e421c9fc8fc128422c4c4408e25151e39fc91e8fc116de03349368b1f1d064fe49208d132452489c5318ff49cff39fc7995421a8421bac2158efd16263c143189201236a50147f08e8f210e48f2a02d40524022d2467586eb08563bf478286311ca233828dad23d210e3a3c811942ca8432dec7479087163e3a0c9f08e4fa4823a129e5cdd91ad64b9aa02cbf524022d246758b4f0dd610ac77e8f050c62501491e8e51210e3a3c8118f1b248231c46398c1d2796393c1a694271e46121c93653cba80a2cfc375842b1dfa3c149008d45169233ac7618e75247a421c7478b4f1e3632fc781908922d645cc65c86311ca23b4c5ae93cb14ca508465f87b927c649b48da84871e4546d66308c67236950867d49373284243b42909062a4031bac2158efd1e0a18c490090871d1e3f8487e9425243e39446705425a402421c7478fe121fa1bac2158efd1e0a18c478d8e211ca233827f0ccfd17aa3f8478d50fda80a2c4c90090871d1e1bac2158efd1e0a18c4811942d0f7233f484490fd179e2f4c8fa920d22d6311460d8d8722e63e1c22591af1e2e3ca287ed201210e3a3c375842b1dfa3c143189023162650b45fa9241280a3c6c6388c731c42394487e8c1d069a393c7919427090e49b287ed201210e3a3c78d8c2f1a1a1bac2158efd1e0a18c47288ed31eaa32fc67e908922d645cc65c8e2118ee31d46398c71280a2c4c811942d0f724e549e590fd2402421c7478f1b0dd610ac77e8f050c6239447108cbf280a2c4c811942d0f72319c6309425280a48048438e8f0dd610ac77e8f050c622c4c811942d27c6121c9365425a36a3c8a87ecfa926e6508496a8161225243f435e8c1d0df2509482e8771160a005c7208e351a6a50bc8438de51efa142c7069076a85f49b4233848726763c8c6da92baa84f1ee444290290c36148c78b8ee520ba301c82651b5983a46d29f1cc1d18c2319c3dc93e326fe367c6528ea8a36b46d4a138c0920ad4f7660d8dbb27ba426aa16c6eb08563bf49ed920d1e3630dc61c942ba482344aa14d0cb0dbe4e3aa13cdaf18ce) (ReplayFast.packedGroup 6 0x3fd25bcce2519c232f478d86311ca23b4c60d8dcd1b762d645a793472226487c9ca86eb08564fec7d48b7916462c946e69087243e3b0c5d48efd090e3bbc7988f6318ca14a46b58c1b1b0e36ec9bf8b05002e472c69a8f7506ce01447668ea91d1a365c1fc92c896f33c8c6c68c5d1b6a2de468a941927e947be6b291eea7c32c147944d27a11a349c7479087163e3a0c9f08b5f255a3a149208fc1158a3bdc8428b4b19fe41f2956d08d1d1e421c7e08b6f163e3a0c9fc92411a262c4c9f092ad1c4a13846e69217281a121c9368c1d0a524174903cca518ca307476e8ea91b2a367490352178f72138465d8d8d18ba36d460e8ef120ae481c46e8b051b3a482490b52ad9d1e421c9f08c291d7633ec9568ec29fd336bca064ff5994a05a42e58c5f1d0e3a7c1958b27199639ba84ccd352131503673a9178a7c33a3c8438fc1280e37349f08e8f210e48f47e0922927f22c4ca068e2518362c7c74192411a263fd49f0908d1d1e421c7e08dcd27f22c4ca068e25247a48a49fd8f3320f62c8c5928b6f163e3a0c9208d13090e35ac9368c650a52361c60d937f1fd2005c7ee8eac9feb3fd46c68c5d282e2de468a941d1f253f7669a8ecca4b3122c92c529798361ee494b4b7b96e23372a06d08d1d1e421c9f08fc116de1b749368e8f210e3f041978ff51b9a3a3c8438fc1163e3a0c9fc92411a2650347998b7b280e3a3c8438fc1247a48a458f8e8327f24904689940d1e66307c5d18dbb167e3f7474790871f8241ec58f8e8327f24904689879522524dd48d08ead034e317c7028d0b1d3e0cac5934fdda76650b47ee4b7b899633ac73a8ec2a85b15946c68ca50b96317c4059123065639baa06cdb51976316ca069234a11b4234a16908716f63a3aa16d42d186230cc8468e8524823f049ad508da85a30c46198c350dd610ac77e8b131e0a18c484690871d1e408c78d9241175a2ea490f8d131ca24ff471284e1183a422416a8dcd164a4e845928dcd183a13842948d5318894e8677784871e4631746da935d240e37cc6c493a0988b417469b8f6ea113307427086311ca2487c5ea8bd3179e421c7478cfd21123bf48fa8c4522d645cc7c38dcd163a31948134b1d9dde121c7918d8d18ba3df482b4ea1995636f460e8d8d18ba3aa47b853fda85a1bac2158efd1e0a18c461a908d210e3a3c78d8e51243e33847618c331862408c9208d1317522eb49ca8cfd167e4ff45cd8dcd065e1b745928b231e463bbc6da853d1d421e9454782d51aa63cf4466819f1dca3e8c7a290d91c6a38ac58e853d1e7a23347d18db518b6172c7434b1d9f522c747478cfd1d4a3d8c8b492bc963b3bcc4e6854917064ecc9ba8dcf1f863a3409b81a716393a86a168c3318621bac2158efd1e0a18c484690871d1e408c9208d13186a3c6c728853d0dba3bbc90f832f1e462c946e68ce119fa42249ca8b3f23ea31148b58ea1285a1bac2158efd1e0a42348438c33186218c474790232482344c61a8f1b1ca2487c1978f230dba3bbc67e8bcf17a636d487b4ea19f524f1475089cd0a92488c9d98fc3026e159491093ed1e7948866f98d53283648829e2d04d131a22149e252239d1e33f49118baf17522eac560912d21ce43ac056854d1aa648847f98bbf118a05a47658fc51e813b2679e8ec92051442e6d18cf8a7db3b94a0a5361913a309a846d08d183a50b47e08e75186630c49fc92411a2613849b0908d285a3f049f68c3318624fe49208d13272a3a3c5b793fd22164234a168fc1186630c49fc92411a262dbc243926d18c23074270863b2355442e799910b0a7a30746a284e11e06379431d852920ba005c69a8f6f209a37cc69f80130ffe508c16a92e11f6a09e46c18cdea8471ffc009863b183a14a4270905d002e34d47b78df30a7a41346a28b3f1a9a508c6329026a84735ac5d38f031ed2508c13c90b721da3e447f392850a423e2c94c90caa217121c7c95361a2f2363462e827520ae36d49038d9d194a3aa2813c63b183a14a4270905d1dba3df66de8cab1d513b766cb8d9f240d46ae6d892071b3e3294a0153e381d6413469b909a9bdf1d1c80451518122299485b4ea19e763a829f6d42d1f8230a467d8e751d85500e60e8c671d52415a74dcd951d0d42368468ebb2605508e74d9422a11b50b47e08c2919f639d476153c5919a067c7a28f9ca1ef316c65281690b9643dc74381931c963e1c84693c4a84f2a8c76c520398ce3b5c0078f65269a148c20b9064a85b50b49f0cb7b1d1e421c58f8e831d0a4f8492053e7977e42ea906c9af2117062486f503d97324dd29eccc6127b1503e62d940e9e6348c40cf8185277e366c7ef542da85a3cc4375842b1dfa3c14318903d1c423944670503d9e36487c7288ce0a85b1bac2158efd1e0a18c47989023162650b481e908b241a32fc6da8c5d1b1a1ee460e8f29002e392c71488dd181a44ec9048d9d1a6a33e2906cdb518ba36343dc86eb08563bf478d920d1b76306c6c393e716f23034901909aa7cf36349f3936ea7df4b746b791a31cee4fbaa10cadd13b2438a845cf310dd610ac77e8f050c624e547e0908b27fa5084375842b1dfa3c14798903d162618c4811942d0f724e547e0908719fa2a3c6f28c1d0a52509c5898631204650b43dc939519fa30bc6c38f1b243e39447618f23172e500c63093eca807)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39443188f051a7e37cc65f908d257a3c347b983c105aa32f465c91e3252a3f446528fdb1ca218c47828df3197e423495e8f0d1fa630d46178e0321aa309c702934324ea492474e81551e99478e96e90f71d963d346be91e31ab241047948fd7063622e476f4ecb9bc234fc7ed908d0c86020c0ba8ec11d9630f274ecfd11ee6283465e8cb9186a30bc28592f125c2384473d8e1724a645c2919c6f9211a3f6c321923322ce2b1472886311e0a34fc6f98f7305aa3a749978ec124c205547a6526187a635242858d831f694cbe94a8f51211a3f4c7ed8e510c623c14321923322ce3a7486a8ca5183a2b146328d3f1be632fc95e8f0d1ee6283416a8cbd197230d46178d8f1b864cbc34b8083187a3d342338d490a16121c6e693851c22385c5f38f2924c2482476f8c6726e649d2997d32f204d3a7694a8ac5197e3f6c84692bd1e1a3f4c7b982d5197a32e496e8e651e9a3a7463c91689d3b4a5465e8cb9197e3f6c84692bd1e1a4b746528ac51fa63dcc3218ec11af60f4c7e69169284637ec172863b0632409c74e8ed8a1ab3f6c86a5233a52a31947ed8e510c623c1469f8cbf211a4af47868cbd197230746529233066e34fa919d2dd235648cc5828e051562392493a90271ade37849428efd1be63dcc1e08cbd1972155c20f8f151e9a35f49788ff91c221b6470b5285a8463f5a86ac47522d148ce6398c71246646aa69fc6f9252a34fc65f8fdb211a4af47868fd31ee63efc65e8cb91fae45a45df90d51bf61f9423a928525b943568468fdb1fa645a47eb8c6521aa325c60e8d171d7e18ec80c84951c7646aa75fcc39186e436c19e8dcd2031345e6528bb51a7e30e461b8d171a7e2ed465293b90bfa3efc5628ebf183a31945828599033e36e48b78da30f7240b46038f709a2f44e47d580c906b2345a86acfdb211a3f5c86a908d1fb63f4c8b48c6527da329473750d5994a2ed46328d3f1cde17f486a8e491b7e409a942cd7b238a439c58092849d7f3afca1153b9a1aa392468bcdbf204d4fb661c8c37065625c48908f7527d9432e6398c7108ea231c833861b04ae3a547ad906d192a3e92942cf4d1ddd337e6da91829ccb352400991e2a1ef3dcc65e8cb913aa3d1c96851e39afa24fc8f153ed8c763d0618c90189a7f34fc7a08c1d27da43dc63b8c7518e21be465294231bc23b8c732887aa8474a5465e8cb9197e3f6c84692bd1e1a4b746bd8f73284637ec7e65423a52a329437c8c65197a32e465f8fdb211a4af478692dd1af630747e991691ee63884a118c651af63f6c8468fd322d23dcc710832b1d3e3b2c7e68c3d063618c47288f2311ba09d474954239cde32647e68869063630f43188e511e4609d47498e4b002e46aa69fcfdb211a3f4c8b48c7518e2371469f895d026a3a548aa8db922dd34fe6c49034a357416c5ff8d14991f3dec64790089e834a547ed908d27da43dc65f92bd1e1a32f465c8c7518e230e461b8d131b0a49044ae8ea51dc63b4c6f08e510c6230f476592dd1b8a362481a516f88ea319437c8ca522de40ea765cf731af621a47e650e7839a3f32a0dcd7b274d4fb67ed8fd7211948862b88db92011488e3dc909aa04f31dc6388c1d10f543de2948c7518e230e461b90f70c760b9481350f79b0a25741728ee2a57b2ec47eb4ea59c4630d461792de9ee733f494a8cbf197a32e47b48f731e19409e8468fd31fb6414418c9168a0a331d463890511dc52c765cb831b1de93e1e6d987211a7145ce6519070a2d7370c3c592931a831de48045135a26a35047bb8ee29c4b2e947124d539c4650b47619174a56f4adc95853a19a763ce43214b1ba2ce31fc69e523da47a3f04914517f963e3a0c68992411f824d6a5b7cc5b1b5e472c3b48f3e9e772ec494d937521194a5667e9295211a3cec7e9521d986a3f4461792429e072b9c7e8cf511fa133f667e8e8f210e3c0c90e8b6e96332c6458a8ac5163645fa844cb1f1d06393a9fecd090b314cbe8bd80c8a7770c642a293bb035e4cba92ecbb124b9452e6c78ca92295408e5a68b532417482c8fc542d9cea3c147d44d0ba03e267480c500f90aa403a9baceaf22ce507663c8d3ca82f362487052339c7648ca936cdab1d5930fe61f8f3c99ff140c9af50859b3a33e29cdce0526564e6c815524985ee09e492452f197824bc2995c56b25f23a4465a932aa55b0d8c60d8d8725593bde60d8dbb26fe2c148e5805121bd4ab607588851a2a34dc80b54199d2235f470892f909164e3a9cacd81271d2de660e937ea4ef359493b5393967627343de8b82a68f2a8c86f52699f0649a2693c8451ed1396e6b78e77234600947ea4ff18d3e3fc2832ce5b20c93916722902aa11b423465e8d271e362d64375842b1dfa2d3c7828631268e3944769911327262de4712921f272a485c79153959a4e4234375842b1dfa32f478d93c1169e3c14318934716b22de471293931ca23b4c88993951f8237342438eef09c2481c964cc1d0a5241725bcd08d197a349c78d8b590dd610ac77e93c1169e3c1431893471ca23b4c88993951f82487c19786dd1e463bbc6da8ff4a727423465e8d271e362d64375842b1dfa4f045a78f050c624d1c72893951f82487c5aa939316f2349c375842b1dfa423465e8f1b27823c143188b4f16b24d1c7288ed322264e547e0921f065e1b747918eef1b6a) (q (ReplayFast.packedGroup 6 0x30e476f8ea5163230dc7408e851a7e38947658c35185e36e47e78d0d1eaa3efc7ed864318e230d461793b1107a49d47e391669f7f3efc7a89295211a3f4c65e8cb9197e3f6c95e8f0d244e4b748b790d51a7e3b7c7528e251d96190c8b48def1e813efe7a88c391dbe3a9458c8c371d023a1459b8f730f4a38849508f20a35b1b7461e4def939a231c8b352859ea230e48b78edf1d4a2c6461b8e811d0a38847918e510c6234fc71286dd02d230f2997cc391d4a2c6461b8e811d0a3dcc16a8e64a0a336c47e352279ea230e48b78edf1d4a2c6461b8e811d0a34fc7128e211e463944318922702d23d447ed908d1fa645a461c916f1dbe3a9458c8c371d02344c18c8e851c423c8c72886311e0a3b2c7b982d50c8631cc63887e5030a40647a2861b20a20b947a68e652052459a828cf5118723b7c7528b19186e3a04689831920323d1430d8e851ee60b547ed864318e631c48288f4d1cca40a48b352278dba30f274ecba327dd45be94a8ecb197e3f6c84692bd1e1a32f465c8c39186e45bc7658e9d164a489a74ececb186e30e474292411d4a3b4c72886311a7e4ee474e8c3718723a149208ac51b72423469f93b9265e4a146f790db0b32067c3f3908f1fa632fc61a90d520123e946d18dc3190a13ac8d68dcd20593a763378c3ca2df4b748b78ac51d0a3614920895d1d4a3b4c72886311e0a3f5c6bd831b1ee631d46388fcd1bc22c0474e516f964a3f6c846916f1fad3afe6bd831b07a647128b7cd7b063645ba74ecee31e99489e69f8fdb211a3f4c9138e9d1d4a3b4c7288631090e45a43308c3ca44f3f6c8468fd71fb642347e991691a7e31d463892271fa23afc7028d3f1fb642347b98a8f0c8630d46178371118e459c1bf832f0e6a38947528ed31f7e49d2913c4871d3a3a947698e510c623c1461e916f1b063d346c4922712ba3d1458a921d187230dc6e6832f1cfa344c18c82e5203d4fb65cb8ef4a2df3f347b94ebf9a7e3afc1978e24a7fb4ff48044ebf9d4a3b4c72886311d7e121c61e4ebfa11a3f4c7ed90d51e8245a268bcdc3194249ba7a0c169194a30e461b8f4120de325464b8fa50ef23d146c2818520313d0661c8c37065625c48908f75030a3d02942cfd11d4a3b4c5cf8fdb1ee62a3c3218c35185e38141b888c724ea459c7dfd24923454cbe61b8c391d0a49047528ed31ace35ac6949275186e30e456290db0b32423c8468fd3197e43549974def987230dc86d8599211e32fc9198c851b8637ba919c85b0cc23e92997c37120123e946e1885b19093b2e94a8cbd197232fc7ed908d257a3c3476592dd1a7e4cbc74e8ea51da6394431892332772121c7df532fa52a3d4465e8cb9197e3f6c84692bd1e1a3b2c96e8d3f1c4230e461b8f231dbe3944752863116323a047128e850dba1b8c61e52339a7e3a747528ed31ca248cc3184e9d987230dc58c8e811c4a0cbc7424fbf8dc630f29dcd21d187230dc56290f7a3e23a12919c66f0dc630f2765d2951ea237cc69f8cbf1fb6423495e8f0d1ee60f04321921d187230dc7658f511be634fc8468f7305aa3f6c32192331ca218c478290f71ae23b7c7528e252846459c7328f4d12f61b7461e50f79ea23f6c6f992331ca218c484690f7252a3f6c6f98cbf211a4af478693b91fad43de76f90f71af63f5a87bd2951fb63c1477e8df3197e423495e8f0d1ee60f0416a8643197a32e48f191671cca3d1c87b8f4d1c223fe470b86d9032e3c52765cac51d0a49048f88ea51da63b7c7288d710c623c143378c3d110a25ec8b38f4d1afa3b2c7df90409d9732f465c89d515b24b427dfc31b1fad508e44286dd1879496e5cd8b371ee61e9461a8c2f24b536fe3de92b2a3c734fc7528e250dba221461e5233a52a32fc7ed908d257a3c347108f2327723f5a69fd295197e3f6c84692bd1e1a388465e8cb9187230dc69f8df324663b4c7528b191d023a148f192dd1b7e3f6c8468c3924663b4c7528b19186e3a0468990271f7e508a6dfcf231fae4ee66b88f73078232f465c8d7b063641047fd8be31c2e38445ef8b2523893efe251827518ca337c72580172135508e7ed908d204e508aa0bcdcb282d409e7e982a122d1508e6528fdb211a48cc7698c391d4a2c6461b8e811a2609d46328fd30c86508c7ed908d1fa631e48b454239d8245a446e8e930ef639248f18c3924663b4c7528b19186e3a0468986f92846378481351e39fb642347eb908d246634fc8f18fdb211a3f4c8b48bb5187248cc7698ea5163230dc7408d131a7e388437c8fbf0d964ee47914fbfa11a48cc7698fbf1a7d4ee6652847518ca09d446e86e31d261dec0aa93b89f7f3efc6df8c391d4a2c6461b8e811d0a37cc7b982d51fb6190c19b815522ce49847a64dbf8dc63bba8f1cfdb1fa645a46328c391da63a9458c8c371d02344c71091e318723a9458c8c371d023a147b98fbf177e0f4c24381550dc63bbc91b8f4ca3c73c8c13a8db711ba461c72580170df2319484d5233a52a39443188d3f197e3f6c84692bd1e1a190c65e8cb9187230dc919913901921be4652902723c6459c6df878b1d964b726dfd08d1fb6307437c8c37187248cc89c80c9194a409c7d5835921b62c1469f8fd718ca2ed46df819b1a29478e94a8f51186e3f6c61c92332272032437c8ca5204e378468992411d4a436c2fe8b0518ca) (ReplayFast.packedGroup 6 0x3b0475fcbbf1d7d3b166338c65190630746528f291d5207cc6cb8e3f1a723cfc0c98cc09a3f4cdc9e884870a0e347c69d8f1b1da63a3c843822b0c62394261fcee5187d3c0e7f18f231dbe4a5493a4f519b82445a94acf9b187233da697cd79178200948665363990231f49b14f2d9e5a34ba67ecc831fca4e8470d8bcb1c2e4e0c6528c26a70725c474a8f5b0c364e0c7d253a19b82328c93752e3990231f418d92a89a43320463e8d209a7730dc7408252a837506c5d88d3b24fa4b8c9d05249a8364e827e8cfd12491490e7e892429de73bcc67e4f13a8362d5417b8f12a547506c951528ba8361bac789928b22cd3a9ea0d8ea6a3eb47d494a4c3ba83630ea849d41b212545c67e891709dbf3d4476f5095a8364252660d41b1981428ea0d90a2a14f506c85350a5a836429288bd41b222d4396a0d90e4a12f506c84b4d319e0634c286ed41b21b934fea0d8d3a9e433d447904f279ea23c9a786cf0d25293c6ea0d8f1a9a67506c6994e8199ee2d2c5a891f8986f33dc5a68b5323f13a967a88cf71f363f8c6418f231dbe4d5c7a19275273a4a9c61cc27905ee47e2617c27923f138f60c98f6898e34a549a18f0ca45f4edc0c9809b245d30d65e68bd124214cb65a18b4521814d5e7a88cf71c463f8c7918edf26ae4cb490d53af96024ebaa0dcdcd283630d49808c71183a38e471e8f28a837506c3188e511da630d46178c391d4a2c6461b8e811d0a34fc7128ec518ea3ea49d88e2122de496c670516fa52a45bc65f8fdb211a4af47868cb9186a506c3188e511da630bc69f8ea51c4a3b1463a8fa9276232f47b98a8f17464fbc6db86431bd627348b38c5f204e508c65288c712e2309a63ad16f18b6506c3188e511da63a9469f8e251fb642343218c751e2233bc8b34c7598ea37ac69f941b0c6239447698ea51c4a30e458c8c371d023a14710925b19c131d68b7941b0c6239447698ea518b634fc7128fdb211a190c63a924b1e2233bc8b3524b9872506c3188e511da63a9458c8c371d023a1469f8e251c42496c6704c75a2de36bc62d8d3f283618c47288ed31d4a38948468fdb0c86409ca118ca512e2309c55889cd22cd3f5e34b8d08a837506c7ed8fd7187a45bc8468fd3035e45a2a0dd16f1b9a506c94a8fdb1fae30f465e8cb9197e423495e8f0d18ea4b74371924b1a7e4ee474f84951872487461b8b151cfa344c7e98ee31fb60c648b4541b98be337a63ad24b1fae34fc9dc8fdb211a3dcc16a8f0518ea3d3474f8495187a30e490e8c37162a39f46898fd30c8639948b388851dc60c648b44ee39fae30f46e6901f08a2406263ac77b1c6a3f5c61e8c7518e225ec1728ee29faf3f6c8468fd7252a32f465c8cbf1fb6423495e8f0d28364b748b78d3f24964ee46da8dcd1872487461b8b151cfa344c7828fd322d2276446e91850ef638d474e8f4d1b064a547ed8f051a7e492c7b993b9197a32e465f908d257a3c34a0d92dd22de3f4c8b489d91b9a36d461c921d186e2c5473e8d1311ba46143bd8e351d3a3d3416a864321ce1adc62f926122ce0cdc44e90ca9d3b31d46388d891b8a055481a541b9a7e492c9dc8b251ee6506c7ed8fd721194a4e6e592929a833e8c6a052b99b6e370c95c524ba52a3f44925908d1fb6190c74e9167235a3b4c782916f197e4af47868f7305aa30e461b8c35185e317c8138f9d1c0a4a1481493ab0a922c6474092751a263a149a18e8713563e8c4668e651e9a3f7c36e8c3ca0533f6c846916f235a3b4c3218e9d22ce492c7ce8e05250a508c14a9029204e317c7828f730f4a31dc6398c39186e2cec4e693b323c62e0c6728c3d1b9e373403b9061230604dc86d877aa50b3dcc5478d611b5e49d42a491a2a0533d4479391ac9f3b4a548b78c5f249642347ed86431d3a459c8d68ed3197e4af47868f73151e32f465c8f9d24ea4b4c2a491a31ac2508c4b890289f3b45bc62f8daf284625c48f18b2718794cbe652906aa053478c5938c3ca4973d448d68b9b1e4d3a768d68ed322de3f6c8468e9d24962e4c5d19275204e329444e8daf184e508c4b8524ba52a3a7492591ad1da645bc65f8fdb211a4af47868f73151e32f465c902922de317c74e8daf284625c48f18b27187940a693a93ef1b6e508c12b902918e631c4543850d20cd40a68f18c3ca6c332949b051e39fb642348b7902718be30e461b86dd158a373486d91e2a8473f6c846916f204e317c61c8c371c963a1c89c51e38ef6460a74ed295249646b47698cbf1fb6423495e8f0d1ee62a3c65e8cb91562231c74e9274a4973f448d68ed322de30e461b8c35185e492c6398c7123c6508c7ed908d22de409c62f8c39186e3e8c6c28db51d0d508e30d94232051492e5628e8521b649043b4924b24ea316c5589354a3c7263436e8c3c9e2330d46178f10a35b4a5461c8ea5163230dc7408e851fb63c1465f908d257a3c343218cbd197246b48f191670dba30f4371897b25ba4cbc7a651ad9fb642348b7902718be30e47528b19186e3a0468991ad18723a9458c8c371d023a147ce81690dba30f27cece9f092a1dec65f916f18723a9458c8c371d023a146898f9d0dba30f28d6cdb51d0d45be7a88c3922de3b7c7528b19186e3a047428e211e4639443188d3f1c4a46b47a89295250a32f465c8cbf1fb6423495e8f0d244e4b74710916f1e46))) (q (q (ReplayFast.packedGroup 6 0x10ac77e8c8118fa3ad46b793571dde4d8c8208d7b1a7734f476053579c4236d462e84a327a938de9808e21117238846db930118ba08448c18e4b002e3ca298ecb53169a4c7471b8e389c273acc8174e219c42384c75b933725624d5c9808bfd17ee08e41978d3b1da638dc745907c9c2738849808c2919ee384c98292951c424adc9538f9b26024dec769927526124b3476f8c63276e3b5c57d8d3308563bf47188e510c6208ac7778ef51e4d4c1699b9357260a4c7c9588e8f1da6421c9268ebb047234ea77ad2cd256a05ac79c8c831dea34a47528df30dc64ce477653b79e72320c9db52b7a59a3ce4641939d256e38847f18f59256e4c2495a8d330856320463e91fb1ca218c4115908726da107c7b193af1a7a3b029b6d2b71c424db27accf231dbe349493a8885150e318c76b800f1e8a37347ac536da602320c4c6936d254a131430d8cff214547ee7108ed322ee42048fd92b0a56f38c47108d3308563bf47f18eef045618c495b8e511da647ec79153099c623884699842b1dfa3f8c9849319261238847f18f1b210e08ac31892b71ca23b4c791832f1a754c66777822b0c624adc7288ed31e460cbc69d4f1b9c2638846418e8f1e364b3498c8e571ca2347c953937b1f363b7c75a92e318e14c669848e211fc64c647098e8f1e364b346fd8f391c42320c6358c691ea2384c7478f1b259a37ec79c8e21190631ac6348db11a4236c46fd888526913486953937b1dbe4b8c77686e318c634e40078f451b9a407a7a8ceb51a4a3b7c9718eed1b721b8c7cd92a7150e405467e80db11163144774915520de3e948048ccf1ea14c6695b8e511da63c8c1978d3a9a3f4b3479c8c832739395e9668f391c42320c769937b273a4a9a7cdd30118523e6c5fe8e5717ee152413c8d1ea61337ec79c8e311c424c04699842b1dfa3f8c6418c6b18d24c247918edf26ae3d0c728937b1a4a4a9c3188eb5045636c49b88eef110a373480f84951dca3d9479e8c4123194d266358c6918c62a1c9a48d38a61337ec79c8e311c4234cc2158efd190631ac5fe8c691cae2fdc6e6823923e24adc99b8631259a4b8c1158eed1dde4b6c6dc86e3203e125406d8ee522aa4c2268fcd3123e138c66f28e311a3e4d5a718ce311fc62ff45fb8ed31e4645dc61b8e8121024c62718ce21252a38c46908edf254538c671093011c6249d46318db11d6e4ad40b58f3919064b347868c8117ee48bc76b800f15f638fc74a9143228e347469a89871b9a466c9928ca51c424c046408c7d113a309c66d8c42a64b4a9c9bd8edf1e4e3bd469488af0ca64c9294ace211fc64a548bb908125622e6c5cf8f20a52b3b7c5cb8f269c633adc95a816b1c42349476f8d211c6134969808c291f3633dc8bb924d2102113c95852a3a2ee30dc740908125fa4ac2718d30118522ff472b8bf71ad62e7468d866f090e47c47188d3098874d7c6218f3c9c632d2c5a68252a3f708e41978d3a9d4b34d4752537ba60230a47cd8cf722ee4934840937a9d4b22bc752537b8f7a4ac299ccc831e724b347f292b50782320463e8d712672410469e8d7b1d813a966e68f3c9c431be47108ea526ae37349bd8d1f173a35ac8fd8c65173a35ac6418c6b18d23d0c7458e371e1a4bd40b58c1d1e5238c400b8df30dc625ec7ba92a31db237ec68d931f04a62c8c69251fb9da647ec94a8f1b183a3e6c6148cf7249a2d9c5b18de518ca31ac63492f31a2a38c4729929d002e37cc37192b51e723dd40b593351db237ec68d8b251a754dee60e8e211d4a4d5c6e68d1f18ca345400b8f75160a39246358c6926f638c476c86e312f637ec9518b9d1ad63e6c67b8c831902486c7698f4326363c3477992f50f023f440b582d525e24c749938c6d1a363e547328252a437320c94a921b253a4a6c63692b51e72386c776802525e14bce979888520f230fc24a4e39a2e239ea752ceb71e724ad49668dcd19063a949ce92db254e3bb460e8f29160a392471c8cc727ad3a967108ea51ad63adc95a8a8f1e724b346e68c83226e4e2469592cd1d6e3ce464193891796386c6e08cf49a574a9c90792951c123c9a89bcea518ca320c9668eb71e723f9495a8e211b9a320463e8eed25c630746528f29160a005c0f98e49226e3ba471c8c271bea34ac7188df31a5e2e746b583c1151e06b48cf8bed1cc534be70b8d2f1a054e265ce8d6b16fa320c9668eb71e723f9495a8d751c2e340c9878dfb27122f7c5ee8f02a7134b3475b8c831e723f9470b8d03256a320463e8c1d1e522c147248e391bea2f048668d7f1a7a3b02781cf0326fb2ccc59790ba9e073adc95a8b7d265a05ac68d8c8118fa094c59291c51a7a3b02987cc65194a4c3a752ceb71e7238846ef8dcd1dbe3a9478192a726fa31946e68c8118fa30746528f2926f6005c0f991371dd24e229becc651ba20cdc6dc8f2926fa3c5c90d861b1e02311c9af4e219b9a3f8c7108dcd19ee320c9658dcd1d894b2e5fc8eb5259a3adc79c8e5126b63b4c7d49177186e3a0411592cb22de3b4c7f18c7519c145be776908118ca34cc2158efd17fa2fdc6528f2903e63ba461383ef26323bba710cf231d8a49d2965ceb71e724ad49668c83273a4a9c96d8eed1e8e386c60e8f29198e2c1472492caa5b73f9442287c525b531d65cb8eb7256a05ac6408c7d1ae24b8c68d8d3d1a76) (ReplayFast.packedGroup 6 0x1314786933f27354cf663f8f38a7bb0c6460f87e5194a05a46328d1527ba005c1b3933ca54f1f942a288dd18be2c9c699ce691d254dee5e78f4719ce492297ecba9175e15329e8d41b27ab2f3c5e992d0966737cc49f8c0505ca3d32740cba516322e7c18d8d711a360cbc977525d9946064c6318c269c93003c6d98c631a71435e86b8e49183221ea7e9cfd318fe45a492e8bb11dda484c9244f3f8ffe351c7da52b19e423c8c6929274a2d3423463f8c791d823a9c70c916c9bcf0e0406e906ea2fb23b434b917c9c732d3c5aa8e3899b33894920832f04723362678cbfd1ca23b4c96f8b19174a3894197823919e14cee5aa933a9c672d747195259979a2f3c92c53bb91ba316c9dd53e38f724f8a9b5cdf926d548266c792089dbb1ee46258edca4772e8c2e3923aa74f35ec0e693a6968b2ce46df51ef973247ba8a8cb411a8645429bccdb518ba4de2977cd0125dd444e5ac9112a3cb2f248f251df9aa2477a8dbcd51236d47365bf91cca3d32d148f451d39792474a8e1cbc9238547665a291d8a39f30948e74d11984a344260ccc191bcd37b65d68bc71bd93ce67e98f3922d145b679c86429fd745b47f5540398c2500a696cdd51a594e0e17e9382a7431f149d04d178ae2345a7d3cc631f4d4c4e1f893129de33174778530f8df24c3aa0bcd8f282d48866e19220a52f361c94b5265983e4992961cc5d2585500659d9400a7eb306c9fa535d89c24d729e4cc6127914dfe60e937e9e9737947a54dbf9a8e36fa5fccc611a714ace6a392b2a7b30d8c9ec53b396764eca593cc5f164d48e65e09238a5d3113c9745277973249da9cac48b272948be917875aa6ab316c9aa4e73968239ca9e7c7c5279d47f662d91fca47f2e9491f53db974a4f6a67bcca517fa1b8c4228cbb27c2333c7f78dc32442166434b8d08999f211411b81d520de333c7d253e1908a29c42f0906f1d2e3e928b8d08122e234c25fdd38320d93bae3de90aea5bf4b7c71152a9984630947cc524f9b0e112c927541d9a7e50747534c7ba11a31ec63f92a8a4fb34fc321927d1c363ce295ad08d0ad64ad470886431e1a31ec7604bf78ad647d47cb4c819c4233ec7288f229c432d247288f2319d531f660a8f3d1846301c63e4c8388563d8a63ecbfd21b53f4e7e9908d97fa42326cec5cb186d34966b781ad1c11401e36990071e7945c6614917097fb2ff46928d9d1b2a31f46418c1d1c4232045fb88b91e523bac6714bfd9a4a36ec6418e2117fa2fec86e88b927c134966528c83183a388462e8d8d11723aa4794538589164e1263ec6f9190738846c68c8318fa3b4c6928db519ee2fe46338c5b256206244d79123269a003c9aa8f3f03264292958ce2118fa3b4c6928cf717f2316c8bb908125623a0459993d525fa4f4267bcc7d1da645dc84092b119ee34949bd8e8126b62ccc7108d3308563bf4953889d2406317c9ea8fa904564bf47774c7d9c423634699842b1dfa320c6408c7d1e863c3462f8ca525ea4bdc7798f9b24ea319c9808eb71e723944917863126aa08ac0078e95269a2c9c0c48eef184e37ec10893571dd94c069808c29266e3a2c95892e502d22cba972d33725624c046148e8b1c42317c9ea8b2e9de7320477952f7913a388462f930118522ccc6da92f7240649d49728f391d6e4cdc74593d125fa4ac2901ce211b6a22746528c5f260236346408ab126aa480c0078503028e31248a4918b1f4d4b967108db525ee3d0c64192e5273a33f49b1835f0bee0dcc7968e8e99fb320c9ce8e211b6a33f2747c5f706e640c29b1cd3308563bf47a18eb71ca218c41158eef1e72320c77693631ade421c7478f0d25ea0f048b68023269e4d14681534f99063d0c78692f5078234cc2158efd1d6e3ce47288fe51dda18c470b822b035a421c7778e8f26c64d3a9a2c02526893bce77992a7263533f6108833719f9476e5bf91da9d1733dc5a58b511d0239ec8b88e8b1da54c766b7919e986f2a7c66f4b2f96664bf49e84b3399ee320c6408c7d16662cbc5a68c371da63d0c78692f5263a38dc6148d3120fa4ac475a8d7517464f9c69e8ec09d6b30dc76992751c4236bc62d8c371da63d0c67b931d1d6e3ad45a68e37185234c483e92b11e72320c78692f511422cc45998ca5245e4d540078fa31d2a41c47938dfd17362b5c6eb8dcd230d4d5e9ab8d3aa7cf353c9f353d59c4236d49ea4eb5986e3b4c67b931d1d6a30dc7698f4319ee4c7475b8ca51c42317c6418f391e1a41f47cd9275245e4d540078c671b1a06249a64eb5913a4a9a83ec6f91a6610ac61b8ed31ca218c41158efd20fa3bbc710871118ba388475a85cb1f913ad66da8e20a0fb30dc7698f4319ee4c7475b8e2119063ce483e8eed04224b6c45c930e9c6f33dc5a98b4d260245c473d8e371d6a306c7108c5d1b6a22e49cb92189d6b1be49804e37a6023884699842b1dfa30dc7698cf71ca218c41158e371dde1c4475a8b4d16a645c473d8c1b18ba4dfc0f98ee9164d38de67b8c371da64c7475b8f431e72320c71b8eed26c63c3497a8c8118fa4d5c69e8ec0a0fb30dc7698c831e863c3497a8cf7263a4d8c6408c7d26ae34f476053579af6439a75acc371da63d0c67b931d1d6e3ce46418f0d245e381461b8ed31e8633dc98e8eb71e72320c71b8eed1be64c04728863104563c3497a83c11a66)) (q (ReplayFast.packedGroup 6 0x35648678b8f216d37c667384751e713c960b58ce7194a3ce45fbc2fd0bc229c486989711eb60cdc7d253959e46495662f8e86a1a722748374bdd9ab62f748cf4b8b97962e640b58ce7260247d44c58fd5267a3ae444a856b225e059c6ba932b1d2249dc6b78d791cb647648cf8b711d322d8c5b390f31716434a74ccbfd02d6339c8fa924908563bf478286311ca23b4c7a1898b25ea43fa5e5d08d1baa05ac673930123ea262c7ea933d24064924215916d1e863ae42b5912f1aea47045e08bcb210e3a645e5908702d6339c98091f513163f549ca92549d334cac74894191ade35e47b18e99271e459c6fa883f01262fdc792855b23924312792d08d02d6339c8fa92490856421c7b1916d22ce2fdc7928efd22c6263c02d8eef209626341728df10d8a44d480989711bf645f47608ca91b963e7c34a81351e1145f66fd816b19ce4c0499e8eb91a9e42fc5c98ca51a1e309a5fbcf2502d6339c8fa924908563bf4980933d22c6263c8978eb920823ce48628dfb10d2353c77790bf02d20b946528d0f1726309c4b88f75226a13dc80a4f2582d6339c8fa924908563bf49809163131e44bc6f9841f20823bbc43490c4a72b42340b58ce722da47d4924842b26024cf4897833702aa459c7b18f67272949565fe816b19ce47d4924842b1dfa3c143188e5124aa388c6709174a4ab2ff40b58ce723ea49242158efd1e0a18c47289255167e33845fd525582d6339c98091f513163f545e08eb91e8647040b38d7524aa2e4c7928d4d19c22fea92acbfd24aa05ac6738db904224c0499e8eb1108a32948fa898b1faa2f0475c8f43238232ec6ba8ce117f6353485f8ba31c4a1be49bc8d171872438c3bd5255a56a3d5a5fdcac51c9e4f6c9224bcb97fa3f04a03520b97fa05ac7a18ce723ea49242158efd22c624e451390ab24162c6297acb5125e93a665e0816b19ce4c0499e912f1ece1b7c86951d3913a32946738f39187311d49f052b5a11a05ac673916d23ea4c0499e8eb9112a44bc4c58b9d1ad64ad479c90c5187242248e991671d324a648d18eb11faa4cac5de8d7f08ea05ac67391f5249210ac77e912f1de63bbc36581cd23913a665fe908d02d6339c8b691d322ce4ad461c8e4f158a4f6c79c930123ea49242158efd1e0a18c47288ed3267a3ae444a856b2762389474c8b65179642345fe92b5158a30e49ed816b19ce4c048fa924908563bf478286311ca23b4c7278e9916ce4ec4712916d23a6459c89790c51e724cf42b59163196a38445de8d7f219e3814995833718ca205423a8bfa97973ac47b48bcb1a4a3a446dc833718ca205423a93a097972e745be816b1e863ae40b38d7523822f2c7924e99a11a2ff461c816b1e86339c95a8e4f260247d4924842b1dfa3c143188e511da62b149ed93b11c4a45b48e9916716323ce46b58b9d267a3ae444a898b21fe2dc48cf8e05265636e419b8c65102a11d49d08f6917f729c45fd51d397fa4ad461c8e4f158a4f6c0b58ce7260247d4924842b1dfa3c143188e511da635ac5ce933d26e62fba61ccbfd211a05ac673930123ea49242158efd1e0a18c47288ed31ad62e748b6933d18722ff4711816b19ce4c0489790c51e7247d4924842b1dfa3c143188e511da64ad45628d6b173a4cf48b1898f1d7222542b591d316923d5494785991d322f6c7b4916b26563a448cf8d7b06362fb48094e9997fa05ac67392b5158a388c98091f5249210ac77e8f050c62394476991d316923d54947879b225e431499e916313163ac47ea8503177a35fc74c8b67219e38149af932a9d3305ac6738f391ad62e74980933d1d7222548d1919d1c0a4cac6ee8a710bc23a6261cd16718722fba8b5c2811b8236e419b8c8ea6bf0cdc9af4d8199ce31e479c51d397fa05ac6738e2322ea47d4924842b1dfa3ae444a924d23f23c143188e5123a62ff40b58ce7256a2b1493f88cd1ad62e74980933d1d7222545b8919f265636e419b8dcd2431474e9158ce09e872ff467391f5249210ac77e90231749393e6198c311c9d488619b9220a5eb47e458c4bcba11a05ac6738bbf22da3b0463c8f38a56b05ac6739301256a42345fe8bcb02d6339c8fa856b24064cf47588487249245b42158efd25ea459c6878f4325f20cdc79c8a710bc211d47d28ef30ef23bbc74a93f91f364f84628906c9e8742340b58ce7267a2f2c901856b1c223ac48b692f522ce343c8fa92490856121c58a8b131ad62e745be8eb9112a458c0b38d75233e49dc7a1894b23a63b048558d4521e635e46c08e910ae236e444e916b19ee495295ad08d17fa121c58a8b131ad62e745be816b19ce3ae444a91f522c6262c6ba91c1167e42fc5ca8bc1177e4ad47ea8bf7196e39dc215916d1e1a3bf47608dc722fa42346b58b9d1d72225473b816b09be0bdc8cf9167265622742628337273545f68558279089e459c6e68d0f098a46ec8dc8e3b22fa3ca477793f91c494c068468bb1251b45b49468f389f373bf47778e83102a3362779ca8719ed4bde6a290f2a5eb2c545898d6b173a05ac8fa916317de0bdc13c90aa9e8735fc5de8b15162635ac5ce8eb9112a05ac8fa9163233e43444a5867321554cf699e8f0ca40732d465b8eb11e192f2e846816b0ad63ae444a8d2517a2339c5e5933d1e1a262c8fa8d6b1c1238447db916d22ce4cfe44e856b196e) (ReplayFast.packedGroup 6 0x50747834e9994c64bba89dcce723ea49229c5c8cf2325312679191751c4644bc9ed8cfaa2f722141b180eb18c2395476b917b18261da457d90dd1a6a308c79e4c4796962d449054f079e0e18c28bdcc6122f640c46238c49271641628bdc61b0f363c5c9ab4f0d8eb64c0478650b797fa50b29abcbfd251e18ec270905d189e426a916d22d21193a9e5e78be11d4d4aae955908c9ed72ff47824e19a5be38925e7c75b179e2f4c70c8cb719764b425f0c75b1a7a34fc70c8cb719764f4272dcc3118563b6e76d92de9d732ff47e0935b2111449e5e88bdb256b339c7b4933c97172ff444e8ca5196e26dc26291b91d2a45347dbcc27191a45ca897cf231c4245d46198c311c4650aa954cbfd0ef60efc86f8e47182e4aa486d520ba3f24f6c6868f55238330cc618942aa4c72b148fc8e4f27b6498a85fd1c1217d3f56846816b19ce4c0499e8fd517b63da48fa916d1316482c8978fb726562fbc8b3512f97fa4234905912f02d6339c980933d1faa2f6c7b48b8b195647d4924842b1dfa3c1431892b522da449c25f8eb9112a15ac0b3898b1aea396c846920b225e3f540b58ce722da3ae444a912717c2459c7b58d611ab24d5c5fe816b19ce4c0499e8bdb1ed21f146e08cab196e2e4c85b84510c7e4f3c8de85fd0b3245ec835900b192a44ea85bcb93170e05ac6739301267a2f6c7b487c51b823ae44288c27274217f46f991d11bea494c85b8e98a6af468426f8e9916824d5a7b5d08d02d6339c8b68be122ce4c0499e8fd517b63da43e28dc1241644bc6558eb910a222548d191a51726137c5f88e9914ca36e47ff8ff31be637ac9374e5b9d2235bc72d8f6b234a2e145c38b931746137c2ec8bf11d32476497b885122a2299485b8fff1a8a156c6e681bea5ef459c26289b7113a309c2fe939f23a22b146b192f69ed74234905912f02d6339c980933d1faa2f6c7b48cab22da458c4c78eb9112a47d4893898b1ade396c8d28b871726137c5f68e9920263dac6b190b31bea29948b389b7113a4744963539f9ca217f46708e1ea6af29948594be182d6339c980933d1faa2f6c7b48bef24172ff4846912f171605ac6739301267a3f548fa924908563bf478286311ca24ad48b69163131e3ae444a856b1bf637c49958e911ade46945f690131af63b041ca8f56a25f42340b58ce726024cf47ea8bdb1ed232ac8b69163131e3ae444a856b225e059c4c58d7524162f848b384c526ae37ec4db8df1113a4cac7488d6f273e2fb452e919f23b243145c48b851af6472487983d316022d8c82a5357a11a05ac673916d17c2459c980933d1faa2f6c7b489b7211a2ff45c5816b19ce4c0499e92b523ea49242158efd1e0a18c47288fd517b63da48b68be122ce13146559357211a3adc5b18b8b16822d2c0b5856b19ce4c0499e8fd517b63da48b68be122ce2fbc7488d6f2656131475c8f432382458c4c781671aea358c6e38ec11a9e2efc87991c314ba404c7fc889d22fa37cc7225357a3a217f444e8f25184d4e7e8098e631ac637cc9cf4f2598be3d5a75bd08d17fa05ac2b58ce726024cf48fa924908563bf47ea8bdb1ed245b45f0916717de3a446b7932b098a32ac8b1898f1d72225474c8b5f16e2467c5c989b7113a309c2fe8e9523a2186c6b18dc720563b046f98885249e410491e88691ddd2f8617b82791d312fbe6dc8dc119560a0426293cd0b320cdc8044b8ba11a05ac673856b26024cf47ea8eb9112a349474891f51b722e2c6f8916d13163edc8b38e0517b63da46e08bef211a05ac6739301267a3f545ed8f691716328c8b6898b23ea3edc8b38e050ad63ae444a8d251d2237042cc84c523a12fbe19b900897af2f5c7434b8b82d615ac6739301267a3f5475c88951a4a3a440918b991c1246846b08b8b211a2e647ea81231d7222548d08e091ac205ac6739301267a2f6c7b4856b1a4a3a448b682f722ce131495f4b8b9be22ff4846816b19ce4c0499e8fd517b63da48b68e9904f2459c140844f1b8247d4924842b1dfa3c143188e511da64ad46a08bfd186230cc19b90090ef2001c6c28ee50a7a373479e4d4196ba388496f8e25066e35049bc4bcb97fa361c93f8c0124314afe1408dc11be24f3c19b92be9fab2ff4846816b19ce4c048fa924908563bf47828631256a45b499e8eb9112a262c7588fd517962e2c6dc8bef1bea2f8493b88451be23adc846816b1be2339c8b680d11e4a459a75bce9925aa0bdc2659167066e3e7c7128f0919f64f6c60d87b91d8d3c267288ec31e463a349bc812b1f461de47d24f9f97fa39447698e23249a45d47618f231d1a04ac7d28779000e49fc77289ab24312fbe5fe908d17de3a645af816b19ce4c048fa924908563bf47828631256a2e2c6dc933d1d6245b46f88f9f05ee333c8b34f9f97de3a645fe908d02d6339c8b6898b260247d475c889517964b547db9167171637c499e8eb116be4ad4924842b1dfa3c143188db9199d345e8ba8e231c49333e5fe8337108a32ec652889d18724dac6678c811fde317c68b4befa11a2e2c5e58b9902d6339c98091f513163f5499e8eb122da3ae48b18bef211a05ac673930117164cf4758916d04f2459c17e8f390bc211d45388f9f211a05ac6739301267a3ac45c5916d04f2459c17e89711eb60cdc7d24f9f994a434a5f7cdf11e4a459c7b38bef1ab6)))) (q (q (ReplayFast.packedGroup 6 0x418a76ad0d91c6a3b526aac89d26d5355e67385910ad64c0499e92a3240638446bc8bc1276e3e345c251df8ad6339c980933d2546480c7088d7917824edc56c86df219e3e345c252a3a76e4a8c3d08d4317093ede5628c48a547339c8b69301267a4a8c7db91df1bfe4d249db8f430d56119c4ea8c691cc6355c6aa8d7117d62fa436c8b85177e07348ea91eb06f2136c52787571cba400459691a7012627d485f8fed0ba2414a951d1671a1e3edc8ef8ce7224e4edc980933d113a4a8c6348d611ae6318c9cc800f1d2a49748b98c8d1e7135ce9db91df18d235c47db9127227610ac77e8eb5285a35cc8bc52a3a24e131444e8cab1be6134c89d842b19ce4c0499e902b0a461e6c7b292e323a23d8c6cd908727323cca7dbd1df19ce449c65593b71c0645b4980933d265635bc8098c6917da37cc3558b851e72459c5df81cd23aa343c44e84c50a42467c5c9902b0c363a547db51df9af62e128dec39518be309a9a4d12719462e1489393b7177e4d248de91dea69307346bd93b7177e47542908d250f42339c79c91271b7a3ad49a491bd18d14d2699b8c63227610ac77e8f050c6239446b08d711ad231241508b1b1d863a342b48f61a30238f63bd83bf1d3e0cac84551df99ce4c0490193b723be2b142438e3d1ec24edc3d08d4317093d866b98c691af62e126b9cc5f158a164465193b719ce4c049018dbd227610ac77e8f0522da4cf46ad8d611ae635a45c28bbf23aa47ac79c84db0b5e2a9c28a82a11b9a3a1c3bd83bf1f463a7c466832b2116381499b8d0f1cc63ccca168fa922ce1b648438ec31d5a119c7ec8f610e16065c79e508b8542317c6c68c2723b6422a6a1cbbf1a8538f66739301227610ac77e8f050c62394490193b7158a121c791917923be50b4673930118c632d499e8e3d22ea388c76b800f1e2e34865628b151b9a3cb47948e24a3bf380c6739301267a3494995931e9ea336bc62f8ca3072a371c743877b23a20d9c6844eb5a27610ac77e942d1aa63ad2634d04117c63fea635cd1b25dd39ae6a48e6aa37b46f46739301267a45b435591671a1e008c2698df31946480c89d842b1dfa31ac6348f511d8650b469285211a862e12634d13b08563bf463491751c462fec8ef8d250a42350c5c251dfa85a121c8bc51bd99ce45b435591670046134c6f98c5f1b1a339c980933d1a1e328c6da91bd210e4b9498b923d1b0e368298bc9ab0a7a3cf4772889d098a4c5a8decdbd227610ac7b18fd91b9224cc9718d89237646f40cf8da5184a477c023902e9ea344ec8ba8e2317f63d448438fc1090e50327a8cdab08563d8c7ec92e31b12011c0cf902e98d344ec2158efd1e0a18c47288ec31e4650b47468fd527d931ae6739301267a45b435591671a1e134c6518c631b6244ec2158d390ed24b8c7b190871f823ae4243940ca5c7372449991d09a8735ec0e691d4a0973e8c8fe4e57974e395c67393010db22e146bd91d5208238c45808d432095347e6bd83d323a9395e6a78b849e373eec8028a650d3e3d4a98cd13b08563bf46d98db719ff50b48bc4fe399ce3f8a58dcc5b1dae003c3b48fa31d0e387a7b0d1751c462fec89d842b210e3d847b1508d96364232811cbfd204548f65fe923ca2ff2ff48bf5375a6ea42326a9cbfd1aa550b65fe942ca8432ff4a10515397fa454a9fccbfd27f1503e5fe940ea8232ff4a0853c197fa4f02a0acbfd28294c0e5fe9302a51f2ff4947528797fa4a1a93fcbfd24fd3abe757908ca2732ff489c4fab97fa3eaa8b3d16721193c165fe8f04a13f2ff484f4fef97fa3fba871cbfd21c545365fe914c990b2ff4642508f97fa423a760cec1211936165fe8d84987b2ff461e50db97fa436a7e0cbfd1f813cce5fe8f329ec32c9459f8b110a1615347b088351fe6400472285c11f953ad676191c11d694a9665591d0a6db39d47618f52a3f7473c8704f598f7238927f1c6611e714ce667387e51e713a9649f8ff8a63f22548af8d6f208235ec5c252979c464a5c71253599b0e4d649b74ef5942e3422718d0f3202629748ec4d2799ce4c04693933ca76f21a45c2535d983a4d72966c53d20994c269d08f68a56f3b0c94ad1c124893a266c78e88a60b0c6c5c25397a11a339c8b69301267a15ac6e38dc11d820c6c7484fd79952370c7eb4fc999ce276479c4e898ed23a2459ccc21184a4382896cbfd1c6e2e6489d842b1dfa3c143188e511da644b48988b8325aa2ce49054d3b97fa44ec2158efd1e0a18c47288ed322ee42047a1832f04724bba74ccbfd227610ac77e8f050c623944769917721023d0c4b98e9896632c94977512197fa448275ad175248a41f671193da9c6f2ff489d842b1dfa3c143188e511da6132c98dc44f2415340e1508f38a68b3ce49a7c5e11ed13cb65fe913b08563bf478286311ca23b4c8bb90811e86180436e92ee9d1f2ff489d842b1dfa3c143188e511da645dc8408e251c32396c9b1cc3319fb47c46894b2f85ee4b52972cbfd163e3a0c9fc942aa24330b461591209d172ff46198c312241349e3e28d26a66f339c980933d013638f2722c7bd107a3d4a8becc1d1d5246aa75bc31b18f54b1e6a2827925ad454613a920789c2481c72c541da5ee5072946d28d21194bde8468bcf251945865c2928122c242fa5c2d08d19ce36048b68ec09e0f2ff45ea8bb11ca2) (q (ReplayFast.packedGroup 6 0x33629cdcd211ad64e6c91c85211732339c980916d267a4c748cf8f6722ce50a45af93ff066e36e444e8ca5227610ac77e8f050c6239447698e3718ca355470c542999ce45b4980933d1ece459c89d842b1dfa3c143188e511da6498c8fc8f532416121c7618bf51cea3a347e08dad1dde2a1c2868ca51c6e319466c50ad99ce4c0489d842b1dfa3c143188e511da648e497a8521173235d499e8f4323ea15ac748932b263a35bc69292771296480c93190ad1c2235348f48d791646357a71bcce726024cf49d08c2727063da2690d39b227610ac77e8f050c62394476992390a4234846b692631ea6482c7618f23019a39d47468da918be3a1c7e08e9f1dde0cac5934d2199ce4c0489d842b1dfa3c143188e511da648e499e8d211c6e048c4a58eb124c63d4c90586dd1d863c8c73a8db51f823fd47774e3799ce45b471b942922ce48e42908b99227610ac77e8f050c623944769919d263a35847cf8f5324163c8c62f8e871f463ce43bc934e9f3f0cdc6739301267a2d7c7cf913b08563bf47828631199d3e7e7b48dc1194640249e385989a43339c8b68e372852459c9cd92390a422e64690894b233a4c746b083371a422d7c6739301227610ac77e8f050c623944769933d2612389470c8f9f1ed20bc495f5309866e339c980933d18ca20548d393089a4344ec2158efd1e0a18c47288ed323f2482c71287b9261d50a66739301227610ac77e8f050c623944769923925ea14845cc933d1e8647d47b38b2f234646845ad8d5b024650a271bd39b247214846739301227610ac77e8f050c623944769916d267a38dc6909239273638dc67385fb0a422e646fc804f12964c7479c8ce726024cf484c91d319463da2690d1671ece2cbc8fc920b1c4a1ee4987531d99ce4c0499e856b1d224cac98e4e3799ce44ec2158efd1e0a18c47288ed322da38dc265854923f23d4c8b38ec31e4639d47468db518be3a1c7e0870b1f46392c4668017209a3484777539b994a339c8b6852123de459c980933d24ee4cac81e83f9227610ac77e8f050c623944769923925ea17ec45a939b13ca34ec74c804f16da33b45f18f391d6229c486989711eb64d3a9cdcce722da14848f7916726024cf493b932b1aca40f491c85fb227610ac77e8f050c6239446ea8db91e72474c9ff8e371ea63c8c9cd934ea133339c89d842b1dfa3c143188e511b7245b48b38ed3009e2d7c19b934f234e1de40038e191dca2f2a9cdcc5f1f623a1a8e9cce7227610ac77e8f050c6239446dc916d22ce3b4c0278b5f066e4d3c3bc80071f463a5477290d3179632646408e291c3148e62908ce72472474c81e8f3919ce4c0499e932b22da3d9c8b38e052736113c84c8b5d23d54e6e7b4889d098a0cdc9cd51d399ce4c0499e9239265637c48b68f6722ce2e648e98ce726024cf491c932b22da3d9c8b38521173235ac98b8ce726024cf4995916d1ece459c7018e05267e113c5ae91eaa67f4cfc7b453179cee3ac46738337113a329461c8f38a3a7474c2278db9262e3da479c8ca517ed474e6739301267a4cac8b68f6722ce38148e98f391ac237c46739301227610ac77e8f050c624cf48978c5118be2fdc8bc8f69098a3a346e093cd10b61664805512f9ac244ec2158efd1e0a18c47288337269e1de40038fa322323b948978dcd19bd44be710912f22f214f4746902f10b601ec6c89044a3a7339c980933d265645b47b391670a4239dc758833723a542666f88ce726024cf46dc93171ed232945fb534f866e339c980933d22d64d3c7d2508b99ce4c0489d842b1dfa3c143188e51267a2b146248f39211637c46528bf6a1173da46de8ca322d61de42cc81d51d2a422a8f5cdf1227610ac77e8ef3234e3a3c9818ac5090e3bba8d3c3371be2339c6328815270641b45388f38a4732d745a58521173235d46739301227610ac77e8f050c623944769916d267a15ac93b8beb22ce48e42278b6716c6469c8cf8e091bba480c7588e1123d6469c5b18b67169635d46739301267a15ac84c8e911af24e3c8f291331a9e2e128f5d2451c3247ac5a58d79271e47948998d4f170947ae74882fd066e47ac89d842b1dfa3c143188dd91f923c228f5ce2116fa40c46bf8b84a0634e3c8f29132a133140c227913b08563bf4782863121323b0c74690311b5a3f2409582fd23d60cdc7d25099a2ea388c19b8e25238214f484c503185fa140c2278b5d227610ac77e8f050c62394409590311d863c8c73a8fc1227610ac77e8337115e411c7478ac5090e3bbc7f192cd17d23e92818d1751c460cdc4578e2521324702823d0991d164a3c291819f208e40c41a38f3ca08f1c74823509989c242647b751a7889e2d745a4913b08563bf4782863119ce4c0499e856b1ac235bc6b58e91234e15ac6739301267a35bc7488d6b1ac2113c98b51a79ed2469c8ba8ceb1c46140c19b8e25238213847b792170a7a26fc8bc911515863a328d3c2fd227610ac77e8f050c6239447698ec31e463a347e4812b234e1de47d191eb26f238628d3c3371f4947ae5618c3118661de40038d852232069c205904297d33b9400353178502370489d842b1dfa3c143188e511da637c46a08c3318620cdc8048779000e361477293171ede3c8c68b52399732339c980933d0ad6468c8d092390246480c7084beb99ce4c048fa8a6504f2) (ReplayFast.packedGroup 6 0x3944769917721024bbc1908ac505ee22548af81610ad63a446c493210dbe22fc87a933b26923fc2990cce726024cf477d8f6725ea4c7485691f52642339c75c9087227610ac77d9301267a3d9c97a931d22623d0c85691f5184a43c4a0c8f631b123bf478286311ca23b4c8bb908125de0c8456282f7015a22548af81610ad63a449a48ff124a54d466739301267a47d4990d203264243d27f8ce311fe23bbc6f98c491ba64ce454f8c5f1b6a4d44816541985ee02b42b58ce726024cf47488f670a16506449f9253240530966739301267a3bec7b392f5263a22548af913102c215ac74890ad227610ac77e8f050c6239448fa8b5d1682299413c8e7321da35746a58d45271e2b1475c8e1121ea421c6de8ca3269238c47b18eef189237244bd9339153e363462f8db523061dec7d1928f21c2233461291b7205a4374458817f18264aa277dd2f519ce4c0499e8efb1a42422c6a28df119ce45b48b39239168242b49a7908b215a339c8b691671a420cdc6dc908719e635146f8923916822d7489d842b1dfa3c143188e511da6402400385991f3e43b422793831de638629a7d3f91b724d3c98485991c4a3e7c22790ec9df74cac77d4f9f99ce4c0499e856b1bea19cc9e78e109de73b94745853d1b9a3cf2845cce722da459c6f8923925ea2b14845934f1a76001c7458ef2a25b4b8c2cc4d2199ce45b48b390ad25ea4c0499e8f4323ea43c45af8d211c0a4cac779912d1e864bd485691f521e237c41978db91f3d44b684592f51a7534867a192f5215a47d48788ce722da459c77d8d271be23484896832f1b723e7a896cf4325ea42b48fa90f116be3bca679d0e921d644ec2158ce726024cf42b58dc51b823d8c70892258026352492c53839be2349c6739301267a319440a93a11e723da4538938320d93bce6f88d27227610ac77e8f050c6239447698db9066e4d3c3bc80071dca2f2c9848e189a43339c6f88d271e864bd485691f521e22d7c980913b08563bf478286311ca23b4c8bb9081158a3ae497790871b72348467393011be24cf47798d271946489426293cca44b349c6e0850d1be216646dc90089de73bcc7b44d219dde34849018ca31b824894679832116be44ec2158efd1e0a18c47288ed31bd61e7c40a8fc31c32267c89683fb170133ce6798e1918ca0cdc9d04d219b72339c75c9087215a4c0499e856b1ed238445e08d21066e22747ea4cf392962e6459d8299099640fc67991a09fab37c46938ce720121de474a906d14e23ce2912d27f05e246e297ad13b08563bf478286311ca23b4c5a592f49df73bec5df8b849df74c741a291310ad6339c980933d1d2245b48b390ad23ea3bec912889522be05847188d812692449c5af8ce722da459c8568f391d8235ec7ea8ac507a647546fd8ca31b7a339c980933d1a1e44ec2158efd1e0a18c47de8ce726024cf4687913b08563bf462f88dd1a663bbc71e8e789f7b3204a0682f11f823bbc4428185150e0c648158fbd20313f566738f3919464c0499e8d0f227610ac77e8f050c6239449728c491dde317c1508a87184e0cac74f8c36a44b480c75890f5244a50646bc8fd51aae2cfc6fa8b5f068a3eb489d842b1b1644ec2158efd210e3bbc7b1841f215a2a1c99c8ce726024cf46878b851e720f4c53891d506363554836831912e23a547ba861b2032419c6018cd12279362e97293f9247a362c673930116be48f499e8d0f1c85362e7c98f631b1622741008c1f207e38946328ea323553f566b78b991faa44ec2158efd1e0a18c47288ed322ee42047a18ac51d724bbc5b590ad276e350c5c24b6b9dde2dac62f8ce726024cf46879339164e0cac74f8c3696d7312468d831b17093bee98e856b19ce4c0499e8e9122da459c85690e921d63d0c8fa90f11df6449c9a48b6b1c424d2444a915f22b605846b790ad170a0c6c6bd8e57202538867108d631b8e3b04a148b41068a45948948b111a8a42cc513844f1f9550a6562942916023cfc6a38e369c43449c9a484c51c413bee6739301267a47d490190f50ce64892836d06d18a241ba72fcb271df6397a6aad33919ce4c0499e8d0f227610ac77e8f050c6239446248c5f164e0cac74f8c369c6335bc8568b991faa35d46739301227610ac77e8f050c623944769917721023d0c5be8b85063635ec68d8e31272f2c8c9774d3398be2a1c2a28d33184d38de2b68ded20e540ce6518ce726024cf468791bd206538866518ce726024cf468791bb23a23b942fe8e211c6e40ce62f8b8a9c4344ec2158efd1e0a18c47288c491c4245e473a8fc1259a3bba5b5cb6b1af62e125b5cce726024cf46879127194637d43ff934928522b146a68b6b024622548af913102c235bc8568d751abe38c48ec8dfb14ba3fe46f9903319ce4c0499e8d0f227610ac9cb8dc91ec63ce48438f931f824a9ca065033a3a21e6c2fe90d31bfa3e3c6fb90329c6f22748de542999ce4c0499e8d0f227610ac77e92e5210e3bbc7878f62a63b15ac6739301267a3a446b790ad17323d0c8fa931d1a4a468c4a590f521e22f046bc8b6721dd4e6e26292a49a4344ec2158ce726024cf42b58d631b8a37047b18e11091643ba91ccce726024cf417e82811ed14d3e673934f1e7142b68568d271be244ec2158efd1e0a18c47288ed3247234849cd894b23f2482c5fa8dcd261e))) (q (q (ReplayFast.packedGroup 6 0x346c9778b23164a3e348e190c298d74c146b892f5227610ac77e8f050c623944769917721023d0c6a1848702ce31aa8e3c189184d4d266739301227610ac77e92032692471c9828fe91dde339c79c91c7260a3fa48438f8f158237ec6518dbd17d644ec2158efd260245b499e8f9b227610ac8e3930519ce45b479c8f8f158237ec65193011dfa3c143188e51267a4cdc893933718c6471c6fd8daf1c7a37348c151279e4645d47118dcd1b62449c9cc9167001e22149114f9b9d6a50b46a98ec322f2363462f854511ba3a4c71e8d0f22ce4a7c7cd917d1c4938f66518dbd1c793fa65f58fc11e663fa47b0538d91ba3a4a7c7d1c7260a37ec673930124064d2465b8beb227610ac77e916d21d63e3c8b389d5271a3d848438eef259e339c8b691c7271a4c049019349227610ac77e93051ec23bbc99b90871f1e459c8758dfb1e0a18c472891c91ec63994562903318914b3e75a942d1aa62b148bc8e6518be3a1ca0885451ec63a7c4668f390632454c71292cf1be61d049c38fd8a71b339c980920322da3e3c8b390eb238e4c146fd9349227610ac77e8f050c6239449c693371b5e45e46248e75158a3f0473290871dde47247b1538da38e4c145f5913b08563bf4a168db522f14b3e5f5913b08563bf4a168ec325ea3d0c8fa92cf139a4a7c9c68f1a9f1f471c9828beb227610ac77e8f8f1b6250b46da91789f1f339c980933d1a1e471c9828dfb24064d24651913b08563bf47b08eef150e2f5c92e832b1eca3e3a8e3d1c7177e2e128e3cce72602480c9a4913b08563bf48e3933723b23ae48438eef267237f47b191c99b92328c0b486a3239137f66fe8ce722da35f46c08ec1160247528eccdfd1a3e2e128e4d25d1d2a46e28e3cdfd17d63ad45628d1f17094ece63293e29bfb2fac89d842b1dfa3c140b38dfd1b6250b47d48dab1b6a3ab49f691789bfb339c98092030f4245b46fe91671582059c9a492f5227610ac77e8f050c623944769917721023d0c9d98b7d172e35c49f68d1b170a3ce49778dcd16462c946bd91c7239231a48ec8df3127e44cc5d39151266e2fe47618e751f82421c7778f0f1ec52fe66739301267a33ec90c8eb3273145465f5913b08563bf47828eb51f52354c7998bf5245233649ee8eeea7672fac89d842b1dfa3d848438eef27664cdc6638eb5285a354c76191791f364a7c712915127ea49129d9d33917d644ec2158efd1e0a18c472893b31c46354c8ba90331e454ece99c8f61210e328c5f5913b08563bf4893942d17ae3b0c9d9529f97d63ad45628b3f227610ac77e942d1d862e6c4e68e45253e2e0c7d78f529f3744ec21593b2a24f339c99c8f61210e4c0489d842b1dfa3c143188e51267a40cc7919399001e3a5492e93b3894601dc7128fc31c8a4eca819cc63186e3a7c1958b26963739d4a068ec316353d866738ca31b7a2fac7e092e51e66318c99b8f609bfb339c6518dbd17d64c0499e8d0f1bfa3f049728f3318c640cc7b08dfd2066339c98093f9267a343c901934917d64bd489d842b224e3e6c69d8bf89ec3503479c88dd05423d82819cbeb1b623cca6fec16719ce4c04901934917d644ec2158efd1e0a3bbc6fe903327da36c47d4926c9bfb339c9809203269244ec2158efd1dde2a1c99c933d1a1e328c8938bd724ba0cac7b28f8ea067366c6738a8726024cf46878ca317d644ec2158efd1b6250b48bc90330bfa13148e84f8f99ce4c049cc933c97af2fac89d842b1dfa3ad4a16917918be2f5a893cce726724c0499e8d0f0f42328c9018beb227610ac77e8d71170a3ce46e68d7b18d237cc911800f1c5a3ad46a98bf5261e3362716cce726024e6499e5223950e3a547a290d3192e40625fcd2e51e664fe47128c6117f238b491150f59f824b94a068c5b1d0e3e8c0079354a1db44ec2158efd1e0a18c4a068c811f8248c478f50ef9af243ba898c1a723094f1e62893c6a53f391494f50ad9dde45e477dcfc11ce92dce7dd8b7320014c766308d38a6774024664903a97d72fac99d931d1a4e37c46739301267a3bec7b390ad25ea44ec2158f4323ea15ac89890ed22624cec6739301267a3bec7b390ad23ea43d477d82f712962d7c056933b263a349c6f88ce726024cf47b3913b08563bf478286311ca23b4c89392530d3e328c6f98ff31e5e37ac7c78efb1bd64c748938bdb1a4e37c46fc8ce7227610ac6fe906d1e7217f44b88237279e3dd47ad8e41221a3e942758c9b1c3a133422583671bd248f480a93329f1f3e3c7008fa50ef2166474a93cf184e31942258e18a1eb43d49c78d7f170943b68788b4104f243b47398d5d1a8a4e3c75c8db91c22421c6e08f6302aa40242cc86a3279d2fae6739301267a3bec7b390ad25ea3d0c8fa8b2f17d643c299dd31d1a4e37c46739301267a3bec7b390ad25ea3d0c8fa856b1bea1b7c45f8a651c2243c46e093cf165e0bdc99d85991be636e4804531d99ce4c0499e8efb1ece42b497a8f4323ea15ac748931d02c20d1444a8fad22ca457c61290f128322c4459f8dd526421b7c45f90f51aae40fc7188fcaa6433bec6739301267a3d9c2b58e9125ea4c746ea8b11226202b444a915f068a45940b090ad26a24d24718869f1e5e3f2aa0ccce71d72421c89d842b1df64c0499e8f6725ea4c748988f43215a47d461290f128323d8c77e8f050c62) (ReplayFast.packedGroup 6 0x45246328cd8a293339c8a48a711e7145269cc8e952186349c6f88ca520d52f5e8618ce718c64e6474a8d271be24c0499e8bd71ed23ce45388ca520d52f5e8618db317ae45249cc4bd798c64e6474a90c31a4e37c46528c26a733339c8619301267a003c3bc93451b664e629a2d31921862fac89d842b1dfa3ad47998ac51b724d1437184871ddd4c6667390c31be22fac980913b08563bf478286311ca24cf498c8bd725ca388c6a9917518c63c8c867800f27314b968618beb19ce349c89d842b1dfa4b9492e942d24aa45e471e8f38a5cb430c5f5931919ce349c6f89301267a3da4972856b19ce4c0499e8e1121862fac89d842b22da43a40b490c317d64c646938df125ea44ec2158efd16363f0477786f91e5a3892874ceb51e662b14843833702aa459c7b190e915824a7c37c8e24a5cb4d143bc80071f463a547b2925518c64b948ca4bd7a186349c6f88bd71f463a5492a8c63194a309a5ebd0c317d64c646938df117ae339c980933d001e430c5f5931927312f5e6528bd6a19f44ec2158efd1e0a18c472d8e511da63e8c743927f1b0a30cc96f514998c6430c6518d271be23a548a4906b2693370465a863f07024f3c8c58599192a402a972ccd5265d49568618beb263237c489d842b1dfa3ad4a16925522f149768618db31a4e37c46e0925d19ce3ce48618ca318c6349c6f88c9520d63a54724525da0161de42cc8e95279e18fc92e534599ce430c6938df126024cf48048fa51b824d12861cbeb21864b947e08f33266e50348758daf16354b9684392e5158a15ac6739301267a3a449a48e111af22f0489d842b1dfa45b486790872186339c980933d0ad63a449a48f6917d644ec2158efd1e0a18c47288d0f1c5a3c8c8bc905125ca2b14009856b19ce4c0499e8e91269238442458e2d1a1e35e45e08f6917d644ec2158efd1e0a18c4728916d1e4645e48ba942d1c46318c76b800f1d2a4da46738a711e714da69b48c791d8248948368dfb267247847778a111cd54da66738f38a0a345d4a168f631c46318c12092251dae414471f810d130e4da464050cfa2ce1b7c56c90cf21a23f9c7328f6325b2355c0b48eeea5b3430c9728ce726024cf42b58e9126923da45f5913b08563bf478286311ca24b648ba8ec31e4650b462f90eb1b6a4cdc7438fa31d3e003c195919519aa41b296cd2d91582388c92c8c6518c64a7c71252599c46430c96c8ac125ca2fac89d842b1dfa496499b942d253e45e44d58e2521d6337c725801721354966711856b19ce4c0499e8e9125ca2b149a48e110dbe2f046bc8ad921a23f9c73290cf21864b645608f6917d644ec2158efd24b236c46338d89158a2fd4673916d1dae003c3b48afb07623a5469a8d1f19ce45b466b8cd31f4e41b46508dfb1d820f4c7c64d1f9a3e3b04650941720e2477466a8ecd0e162ffc88a91bd21d94966a16929f22f226ac71290eb1b6a337c5eb8e4b18ae005c8d54d1f99ce0f4c79c8f8d14e237ec83650c3a5b2059c2b58ce726024cf474890c31709489697a913b08563bf49124e2d99ce4c0499e856b1d224d247b48db51c5a29c479c4e2d99ce43ac62f9301267a343c9728beb25ea44ec2158efd1d0e3e8c74f800f065638b48368d53244b2a1c40a8eef1e5a3892875cce71a0543a687490eb24494b669728ac50ad6339c980933d1d224d247088bc125b24c1468f8b84a5b3339c8b6856b26024cf474893491c224b648b392e5158a2fac97a913b08563bf478286311e8647d492c8d491a8a43c45af8ebd210e3d8c12090f519ce45b42b59301267a3a449a48e1125b2459c9728ac524b2352489d842b1e864bd48fa8d4521e22d7c75e90871ec609045fa8bf318be26ac6da8e5f276e350c760839519be1dec7d190d91c6a4374466810d1ef143d68bc8c81285a36c4716800f15f634d45e54ebd99ce4c0499e8d0f17d63f04799940d1b62340c58d525999ce45b42b59301267a3a449a48e1125b2459c87490eb25ca2b1489d842b1b9a2c9492c8e5f276e350c36e8ec11d7a36c47168afb1a6a43d468c8f1e9d7b339c6509301267a343c5f5913b08563bf4a168d5322f238946da8395102a2f5a87acce726024cf46878fc121ea0e54a064e5f99ce4c0499e916d0ad63a449a48e1125b2459c68792e5158a2f045f5913b08563bf492b8e5f227610ac92b8ce726024cf46878beb1e963f047998db1281a0e5458d4e5f9e723b0468f8dfb1cbe339c980933d1a1e44ec2158efd1b6238b487a8afb210e3bbc69a8ebc9cbf50b479991791dde2a1c72f4f4b9dfa421c7778f63150e3d2a96ccbc125b14b962b58ce726024cf4748934917d63ad49728ce726024cf47b48daf266e318c6738f3914e20a84652906b06563a7c6e69182a5cb4b94843913b0856339c8b68efd1e0a18c49808e5118923604760856b267a4d247088d79260a2f04861816723aa2c047b18f4325ea3b4c8bb90811a3e4bbc0dd8de1131643e48b18b9718d63bbc99c8f691e7229c46b88b7d17d63ad499b8d7723ea37344b98b291a7625ec74790f120aa43cc8e18ddb10aa33b470087f71fb213dc80f849501b644748cc91569d1f2f04673916d16ba19cc74790ef22f62b648b350c3a60a35c45cb8b7d0ad6339c980933d269238446bc8bc11aee4bd489d842b1dfa3c143188e511da645dc8408f4327da)) (q (ReplayFast.packedGroup 6 0x2edc9e6900920764cec8728cc5198e3bd476a93c789d64aaa9e6c7470cc24aaa8fdd1c10a7a47ea628d1c10a7a393c6288afb1a6a47ea628d2d10a7a36e49209087176250742158bb71e1a2f445e6918d1a72233c6288e171c22373479e819f279a4f1c3518e88a3f7373479e4e89a6ea4fa47b150b7a6ba36e45d8941d08563bf47828631248a32047618c87216e4b447448bf317ea43743b4931d19b13a269ae8bb1283a10ac77e8f050c6232049228ec31d12364c7124c8796fa2ec45c28d751ad64a026c9ccd904720cbc6804b7b97622e1437e8bc9178a2db45bd4e89a5a236e49208bb1283a10ac77e8f050c622edc6308d3915f63d9468e8d351eb63a245be8ba516323c1c769917721022ec4a0e842b1dfa2e1437e8bc9178a359c9408ba72416364c6ee8b7527b2404477788fb090e4bba6c9cd67174a2c647838ed322ee42045d8941d08563bf45c286fd17922f1464f8cdd11f6374c9778f3d090e0d8c7774e899d1a41447448dc11b2627148524e8995f63d6c9688c67191e4aac6438e88a78b14a472a4d939b26370c3d192ab192633a2828cbb720123e946e0812b21494d76a018d8d1b7249048438bb717625074215935d20a248fc9e2935d20a22fec91f8e4f280636e49208f071da62ec4a0e842b1dfa47ec9ae905117f63b0c72794031b7249047838ed3176250742158efd170a0b5497087ff1f0627fc7778a9f199e3e8c4668779202e368c874900926ea4b449b9942c999f2ec4a0e842b1dfa4de461b8e2518b6113ca1651fba4c647eca018db92482421c5d8941d08563bf45c282d50f4a2f1c5e1850b1ffa3e0c2e089d11bc23bbc7ec8a9f199e3a7c58d84951b86407c27b92aa999f4de461b8e25172608b4a1051fb9e7647eca018dd91b722ec4a0e842b1dfa3c143188bd1179a2edc7868dc11c22333c70b51fba1d24de471291fb1d86500c6dc8bb1283a10ac77e8f050c623c1c5c286fd17922a7c61b8fc5230a316c7468dd7285a33846b2800d201d47ee3008eeea78b3d8c6e28d89278a1dec7d18779201240ec99d90e51b7a331c8fd830f1da94f16a018bb1283a10ac77e93791c4a18047778c5f186d508659d883d28252c6e5db877b1f463a7c3bc8495201240ec99d901f193643949558cc520fd41469ae8ac5280636e49209087176e3c1c769917721022ec4a0e842b170a388c96f924d22ea3eac7458ec3077e07549bc90f720a237146e08dc31ec642949558b450bc22c6c79d5051976250742158efd176e2e14804933b25a24294a168281089e41429aed241210e3c1c7698bb1283a10ac6e6935d249a38b4a108f62a6bb49046e694031b722ec4a0e842b1dfa3c143188f071da64d7476193c5176250742159241210e4fa47b18dcd28414f1679d93c5253e43a49bc8cdf1c4a316ca168ce1276240f436e8e8d1f8a3bba828d2d726e938b65d88b8505aa2f1c5e180130ffe41ca94fcdb9176e3c345e88bcd1b4637046e190171c224aac1bd8e1722aa3cb62f08b1b85fa3e927e2d403230a15a44c68fc5255543a65db877b1f461de4683d00926760a04872540393b22b7495554219b1237146dc8bb7202e23340cf837b1f4650848aa918520764a4c64e92aaa7d32ec45c282d5178e2f0c009850b20e549765d8941d08563bf47828631176e2e1454788cd033e3e8ca109183230a316c0d3942d23de3a329aecbb1170a33ec92291c1278a4dd496b87bd1c4a31749ae53c5a38226ac29e9241176250742158efd176e3cf4466819f1f4650849e293791dde1b747125241976e2ec45c28b1f1d063f049ad908924823534689925d27d23ccc6ba92811ad63594a068ead1356069c38594031f824d6c8448b1f1d06490468993e91e6635345d88b851aea4a046b28ead1ad650340d38e751d86507421582d5178e2f0c6f983370dc605549ba8d07258e393467d8f6326524c0c7c954039e7a23340cf8fa328424612981c6dd1c494fa69688fc126b642246a6925d163e3a0c9208d131cea3b0c9f48ceb1ea64c0c3dc8c6109c234e40078f1720ae315c6299402a6073f3c98152d1976e3c345e88bcd0d5a191c968525f8e1626ac0d3925f23f94fa67e08e751d862c7c741935b2482344c5a48cfb27e63f049ad90891c4a4fa462d832f28194fa67e0935b1cea3b0c5a48cfb1b0e2c7c74192411a2634e40078afb1f4634d46e68cd927d14fce3dc8d871836318469c800f15f63c5c69a93f320ad49765d88b851ac236cc9408d751e6549565e88bcd176e3c3492a8dc11b8638449558e170bc249747d25255a01249766f99087176250742158efd170a0b545e383370dc605549ba8eef1ec627fc2858ef8a19f15c423a92aa9adb430c5478d6ca29326dc8a44fab986630c47d55319986630c46c24c17982e304c86f509397e62fd48494eb5a61e38925f5cc7f25cb50747b4cbe11e7145266e384c523a13a9e89d941d17624e9c7e98ea71a7a4cf49098d3e96232c448ba8e2317f543de5628c33186243da9a2cd3f1f2e3d7c70b4bd78cc21d1c7538f38a7333944861816b1d863c8c9f68e8ca07b430c547903ca7d7359410d93eaa187339c980933d218637c469393991d2a2f5c9a2859922923da465193cf25ca2f5c5f5913b08563bf475a8bf51aa64c646328cd8a5cb18fc6135149a63244ec2158efd17d62f5c6a98eb517ea) (ReplayFast.packedGroup 6 0x46745b48bb71e1a433c61a84d51e7638147078bfb1d862b1492e8bb1283a10ac77e8f050c622dd410d894b1d1a329444e8b2d25a24e7a596cdab176e3c348678c351ade2ec45c28a8f1dc2135479d8e051c1e42248438bfb16323ddc92e8f07283a10ac77e868d02d62f145e38f23190e346c5968d4b1bf61f8478c8c271dde3f641958885008e3b946e6902c96d3498c5b4908916323ddc9688bb71e1a433c61a84d51e7638146a38e9f06562274a014d47976250742158efd186e4de477786011c492da67918c871a362da46a38efb1bf61f841208eef150e500c2fe89711d2a38d430d8f75176250742158efd1dde421c5c2931105ca3b9c83391350fbe40529b5cf0717622e140b58dfb25a2346c7915403994a309a9cfd39f184d383e6ba8bb71e1a433c61a8d6f17622e146a68b23250148ae0418d08a5a30a841ca92aaa4bb2edc78690cf186a2ec45c2925d1aea35bc968925d18be2edc78690cf186a35bc5c98f071da645dc8408bb1283a10ac77e8f050c622e143468a8f178a2f1c7118e5b22ea321c7918b432456352c71191751d862edc78690cf186a35bc5c98f071da62ec4a0e842b1dfa3c143188b85151e2d245b18efb1a8a3d548d18ac509aa2ca479d819f0482383ca018ce0a45747e49268b711dc230b470284d51e763194670889d24564ffc5b68e7d26d63a146f983730482352478e8feaa5a34b449738d4d278d4b9e58c8c5f176250742158efd1e0a18c47838ac51eee312463282391c494b465db8f0d219e30d46b78bb11e0e3b4c5c28a8f25a22edc78690cf186a35bc6ba8bb1170a35345919280a5a32fec9318c6519c24ffc7125403a07a3a3292ecbb1283a10ac77e942d1aa649747618bfb1a9a2edc78690cf186a2ec45c28d7128063b0c5a4907d17ea319466c5403a5263d4a92ecc5f22f14a4e5d393c79a8a4a02595c9ab11ba46125b8cb71234549066dc81552011433e8678b23248141f68ba907d19f5433e9208d5916863ddc8678bb1283a10ac77e8f050c622c447618b2b1d192ca65d8941d08563bf478286311cb63c1c769928f21b630b496f4b2b97622e1437e8bc9178a2ca45954f779e0e3b4c8bb9081176250742158efd1eed433e86793c7252649747838ed324823bec9058b53168645dc8408bb1283a10ac8bf90871ec635249778b111dfa3c143189403189235645c28a8f1c0a4b448088b9d16e24b9a9e3d3c71f0636b48048fa51b864fa27bbd2ef204648fa5b8cb71233d500e7c18dad176e500c7bb877b206a41427bbd40324ba49045a18f071da645dc8408bb1283a10ac77e8f050c624de49498efb1eee49749e38dad248235645a18f071da645dc8408bb1283a10ac5c28a8f1df6482c5a9917f210e3d8c6a492ef24aa2c449688ce127fe40427bbd20b1c4a2d7c96f8e5b1eed40d63e2884521c93dde616933b9cfa344a949d3c71f0636b49208d4b176e37149499009267640ec170895d21460c3c7bb8cc7206949769208b2315894efe5d8941d08563bf4a168d531d86389467d87b91836288476350d99c6a436476a8f770a6e40e29e3c0071dca3e0c6d692411a96373480b52939b8a3e0c6d6903b25264fa642d92aa9f0749040aa8efb17620cdc9ba805f02aa37cc9208b431e0e3b4c8bb9081283a10ac5c2868d178a2f1c7c18fd91ec635249f492629f0749048438fc126b62c8c8444efb96863c1c769917721022ec4a0e842b169a35146a392ef1ec62c448438efb1d854bfe22592a4a79b45d47119295a7b64a52808cbb1283a10ac77e8f051f52354c9ed9228a58b2ec45c282d5178e2f0c9624b2b965640429aecf071da645dc84090f71c3141467d18e9f20a1490692090871e0e3b4c8bb9081176250742158efd170a1a3416a8bc5178e2f0c9ae8df300be0cdc37181551fb24dd47778f631ffa393419983b7158a498c62393e996a6130c97783cd1e394a7e6c387b9202d4d769ae8dcd1b0e36e480b924126ba4a7c9ed8ac51b9a36e48438bb1283a10ac77e8b8505aa067c9f493cd1dde1b742c88e2518363b1c6fa8f8325fd4fa61bd9155033e2334920935d253e4f6c5628dcd1b0e36e48438bb1283a10ac9e1937527d23d8c6e28a2125263b549e3903aa53f4d746c38c2b185a36e494f8ac521b6067c6e69016a0a31de4828529f9c4645d4761935d1b0e36e47838bb1253e388c8ba935d1bb2321c9689241176250742158efd090e3bbc9209087176250742158e4326ea4fa47b18dc5277d4a7e79194031b9a405c466819f06f649fc8aa929f19c249749ba535d9b722ec4a0e842b1dfa3c143188f071da62e149ae90b71c464b7c9269175174e3b0c7918c8716fa4b449408d671d1a22bc329918d15f634d46e68f3ca16f42dc5d8935d18a2321c67d9241210e50742158ef51c5a393a77acef51ec5321e7838bb1283a10ac77e8ec31e46321ca16529f9b722edc94f8d069deb42dc9208db923f637344df819f1c6a43647728c511c9e35348e0853d26ba2ec4a0e842b1dfa3c143188bb71e0e2e146e28d891dea3bbc36e8b21090e3894791940d22f2138467d8fa9174e4a046b28e8d1d1232449558c8b206e40e49388bb1170a37d449990af04f24dd2938cf77214a2b0c9384c91992632448884e899b8a0dec8aa819f176e402481d933b061e43946638ed49deb37141bd9155033e))))) (q (q (q (ReplayFast.packedGroup 6 0x500c5888f0d219e30d47838d7126d62e5c6704f37a5a23c8a955d375255645ec19552ab976e2c447618e751f824c04707922f18c62ec4a0e842b1dfa3c1c9558eef1e6e3c8c96886f928054aae9808bb71c1e48bc63184a328061f9447692aaa2f72edc9808e0f245e318c7b28ed6a3f72c7c67e9301176e383c9178c631e0e2ec4a0e842b1dfa3b5c00787691f46387c8fd9301176e383c9178c631dae003c74a8b1f19fa2ec4a0e842b1dfa3c143188f07102a45eca018eef25a2121c62451fba6ea47ec9808bb71c1e48bc6318ed7001e3c5c1b1937ea3f73bbc79b8f2325a24de279bcbb71e1a433c61a8d7117622e141e08bc517861f843558ffa9f433e848ba542b869a345267eccfd281e3c1c7698c2d1866386267ecbb1283a10ac77e8f050c62503c7128e5b1e0e3b4c8bb908119f93e869498d711e45504e59d9412a81f3734a078bb71e0e2ec4a0e842b1dfa3c143188ed3188e3e847bb823918922c447618e751f821804777942b1d3e0cac7078c5b1e6e4c049178169280550ae7078c5b1e6e337a741c56d1fb12c7e58f8e8327f250aa7d0d40f1e0e45fc7078bb1283a10ac77e8f050c62373436e832f1dde312462d8f3719be3a7c1958e0f26022edc917816928054a4e6a68bb125262e12a07cac5065e1b74a078e0f176e3c348678c35176250742158efd1e0a18c47838ed3170a0f045e28bc31b623f3c9268cfb1d863c8c73a8c5b1f823bbca0888cd001e424c7d0865323f634e47468df31c0a35a47fc540f958a383c5db8f0d219e30d45d88b850dfa2f245e28db11b0e37345918b250dba0cbca078e0f1b622edc78690cf186a2ec45c282d5178e2f0c726893f1be64f0c79d540fa81e2b1436e8bb1283a10ac77e8f6316de3f047988eee96df2b141978d871c1e36c4a06925f16dd503e8438f931f82503462d925f281e50447568ddd119a35a466e8dd319f12dbe62d8c1f1b0e36c46148a2124622dbc448876916c1383e5d8941d08563bf4707942d1aa63b0c5fd8b23176250742158efd176e3c347078d53285a3b0c5fd8f33210e3c147d4925d219e30d4a058d611ae235a48bc8ead20222d2467591c10a7a26ac0d3936f1f4623347168f631b1233e2808cbb1283a10ac77e8f051c1e3ea45db8f0d219e30d4a05942d1d8645d46868d611b0e35a475690110e1635c48bc89ab034e49749b78fa3119a33e2a05cbb71e1a433c61a8bc517622e141e08bc3281637ec7fd9013118a3cec702941d08563bf4707942d1d8645d46a98bfb1a9a4a045d38d0d1e664b145db8f0d219e30d45e28bb1170a0f045e18ffb1be6383c808941d08563bf46a9942d1d862fec7999087090e134c36e93bea58b390c7774f37835e00b4955540b976250742158efd1c1e50b476191751aa62fec6a68b8525022e9c68690111e664974a058eef1e6e383c7998bb1283a10ac77e940b1dde2edc786942d1d86354c5fd8d4d170a4a045d38f53210e433c61a83c10d1a2f145e38bc31be63fec9628f630482065c9ba8fd9098600ac83a4f379b9a121c36e91791c4a36d466f8f37253d502e5d8941d08563bf4707942d1d86354c5fd8d4d170a4a04799908705aa2f1c5e1940b1be625ec7b18b251c99502e5d381691c1e40440c28bb1283a10ac77e942d1d8645d46868d8717ea354c92e940b030a2edc6da8c3728223a7c4669415181e40b2a05d17919b2426c00b8d351eea502c90c53979d3e30da9dfd1791ec636d49df4e0f9c1e388c8ba8f07272e2e6467053979c1e388c8ba8bb71e1a433c61a8d6f272e4b449b58c8716862c8c7bb53979c1e388c8ba8bb1283a10ac77e8bb71e1a408c8678c351ade49747838ed322ee42045c283c102d62f145e1939724ba383c6178f3b26b63f047119175176e3c348678c351ade3c1c5d8941d08563bf45c283c1178a2f0c9b9925d1c1e30bc79d935b1f822edc78690cf186a35bc5d8941d08562e145478de5110a2a1c5b48b291a964d6c7e090871c4645d47618bb71e1a433c61a8d6f176250742158efd1e0a18c47838ed3170a1a345478bc5178e2d8c8fc8b711dc22dec5b68e05052e3c7474694031fb236ac023932306552ca68d18e05280617f44b88b291eea2b140c290191a920c647a592aaa6e73bbc3f0855b1e463fe46da8e0526e62274a015397a0264e5c7028c2f1e7636d49b9889d28054e5e7918c871a362d0c9cb5373865617f474f8e8716512da67078e2322ea2edc78690cf186a35bc6ba925d17622e149408c871a9a30dc5628b290ef530be9ad8fc1210e388c8ba8bb71e1a433c61a8d6f1e0e3b4c5d8941d08563bf45c283c1151e2f145e184d520263fe46fd8df30d5624fc7778f63185e2e747918c37153e05a41728e4e985f468c5b88c2e9c9f3a7c24a901c9c1f3c1c7078bfb1c9e2e646704e4f9c1e2b149ed8e4f17a22f345db8f0d1e0e3b4c5b493731e764b045db8f0d219e30d46b78b191c1e3ddc5fd936b158a4f6c8448e4f1e0e3b4c9d8935d102a3b0c92e8bb71e1a433c61a8bb1283a10ac77e8f050c623c1c7698b8502d6500c1958ee51d3e4de47918c871a36352c5b187e124c63bbc5bd888506c63a346d5901696d32edc78690cf186a35bc5d88b85151e468c5db8f0d219e30d426a8f3b1c0a383c8448bfb16323ddc6b7925d176250742158efd1e0e3b4c5c28a8f02d6) (q (ReplayFast.packedGroup 6 0x121c8bc8e751f82421c6e68df3196e32ec983908d189a4b746dc8fb717d610ac6568cb11ec64aec6c48d15033d397665b8cbb260e423462692dd1fd62b142c88db91f6e119c95a8a0d01e22fac2158e5d1b9a121c6f191791cea3f048438f631b1205549b38caf19622a6c8108f8520594d9e7ec8c7b177e47146bf8e111c2e04248008df526cd3c1e7b18d891a2f36e46578cad1962055481d85991a2b38d47dc83672071313665b8cbb256a4e9c63d4feb84223faa9b3cd8926ce3ee27f5d307211a317c4d58db5158a3edc2338cb719764ad45068beb085632bc65691831f461de481d900b1be6017c0aa8e051fd63d8c8438fc11cea3b0c1b88f33258e3d4c26182f720093ede983908d196e32ec95a82d50b823edc9308c7a9f6f3edc983908d196e32ec62692dd1b722b146e68c7b17d610ac77e89ff0b8232dc65d92b505aa142c78286311ca23b4c62692dd08ce28346578cad275e360c6fd8f3f2416317c68a8b7297d32fa479e4fb7a60e423463d8beb08563bf42e08cb719764ad416a8f050c6239449d792610d963eda68acd1523054c0e93191f9260534567d18e050ef2402a626ccb719764ad49d38c7aa60f32dc65d92b5260e0cdc96e93a718f54c1e65b8cbb256a4c1c96e93a718f5315665b8cbb25ba4ad454792f926353a165628e2521ee396c70c91f1185a3a1298dcd6f17464bac5b8931aa60f4c1c5628beb08563bf46dc8c5518ca36e49838ac5189a1de40038ee51b9a314a62acc550ef2001c93f9319250e3c143188e511da6180470c4c55995e32b481d80a31ef5314e6298c21202d31366dc8caf195a231c7bd4c539e2e36146a0cc13182a415a983cbeb08563bf465b8cbb1e0a18c49838d41090e373436e8c531b32361c6268cb719764ad49d38c7a989b4b744638e5119f63c8c769924d1c4a31746578cad1ef61de478b93a498a732dc65d92b50dba37342438d41260e2fac2158efd1e0a18c47288a8f18a637346a08caf195a36e480b837b22aa40ec0518f7a98a7314c6d88dab1b6a45e4a168e8d25f249dc7ab4c539ca23b4c6598cad202e23340cf8f1718a643846268c551b76493471288151a29314e6c68c4b18a63c8ca158d169a8332dc65d92b5066e4b749d38c7aa3832fac2158efd1aa6389471991c0a60f1b746e68487260e350465b8cbb256a4b749d38c7a9a8336e45ae8beb08563bf478286311ca23b4c6578cad118e3dec83e8c810422350283ec0071dca1de498c853d1e794c1e65b8cbb256a0cdc96e93a718f54be665b8cbb25ba4c1c97c4e338a7a138479e88cd1e2e0d3460e905c9c9b3a34a16844f20793cee4ea8ad91e754f5678286311ca23b0c9cc8f231cea0f649ea4f3b9c2e3842952c3672549488619b8db9119a0dec8aa9221191e45325e1d0c3151e3f947768d251c2d2f1e7828630970b388c9ed86f927e92ec665a8cbb1c3530d665286f9184d4f567778fc0a67b4f5499e53d1a7a24cf2901ccfd24054b6e67e92daa5f34be499e4c7199fa31c29e9d3d326794fde9fb933ca41f33f490752dda5ba4cf2687cd0f26794ea667e93a8a77b33f49de537199fa4dc27b3cf6726794b4e969933ca6874d0c99e539d99fa4e7270dccfd1c353e567ca933c9c23384499e50c599fa43125d9ccfd1765440667e9100a25733f489550c999fa43227f2ccfd1fc93ac6758933ca3d333f48f450c799fa431a908d21126793a46748933c9ddb33f47765213a4264cf29afc5030c364d7a867cdc1195613148dc4ea59afa3a92975cd6f1746468a929c69f24a622fc8024d798ce635e49754e2f8e22172c7498e2f1e5141969c5850320c9383e60f90dea60317049c24f59a3f23d627e9d33d24263f4c69e8d3ea4d318ec630937e99074a2c9348c82a4fb33f493e4f0da67a2cfc6a68b13151e15ac7088bc128114cf667e875b26792ede84690e4a56b33f495a540f98c24dfa67eccfd281d4b460c28ecc99fb33f4968800f24fe2b143b48bb71e1a3b0c73a8fc1210e4c04707922f18c6433c61a8bb1283a10ac5c282d5178e2f0c60f92311ec639940098d4920e63cec7268df5113a37cc71952d19d862ec4a0e842b1dfa3c143188bb71e1a383c9688da71d1a433c61a907d1ae24c049178c631e0e2e1437e8bc9178a464c6ee8c9f13ca3382968d301176e383c9178c631a7141f69808bb71c1e48bc6318f07281e3c8c6d7907d25a2383c6d78cfd18c63e8c743927ea0fb003c69c540f99fa383ca0791751c4638945ae907d26022edc9178db127e533f65db940f1e1a433c61a8bb1283a10ac77e8f050c6233f48fd92d11f4238945e88d7119021ee49034bd1a3f637ec67e8ac5162a2c4c5fa8bf326022edc7078dff245e318c6ef8f0d219e30d45e88bcd17622e141e08bc517aa2f0c94990131ff62314827828521fe2d7c9a090969f4347ec9688cfd158a2edc78690cf186a3c1c7698e231f4249328fdccfd158a4c045db8e0f245e318ca078f0d219e30d47838ed323f633f49808bb71c1e48bc6318f7719fa4c045db8e0f245e318c2708c1d0df2416c76894029eef424c74a86f9280547ee7128e23249a45d49498d611ae23c8c7438e2726a933f67838ed31762311c67e91fb1eee4aac5db8f071da6311c8fd8f77162233f49808e0f245e318c40a917b0656500c79b8e0f18c64c045db922f0656) (ReplayFast.packedGroup 6 0x4ad454792f9089e4baa6cccd7b27663fec92b8fb922ea388c5f5842b1dfa3c143188e511da645dc8408cb719764ad40b581851b324adc8438d19196e32ec9d792b49a333d8c68c8cff1d024704798924499ff2fac2158efd19fe06146568db50b96317c8c190d90ef54ade92b8ffb1b3235ec7dc8cb719764ad41e092b71c26410429e8e051c86491268ccdb118c62ac476b8eb31a314ece7018cb719764ad41e08d6f25f241026cccfb922ea388c5fd8d991b0e491467d853d27663f3c7124ffb9af64c1c5f5842b1dfa32dc65d92b507823e4c7778ffb1f724c1c5f5842b1dfa3bbc58f8d7b24ae2a6c7098d991b0e491481287c91dca3ec27fdcfd91ff63ee48ba8e2317f635ec65b8cbb256a1b6470b8e11177a2c948e24ffb9ff64adc6c493af1ec5384e7018cb719764ad41e092b72082381497c8f331b62318c7098ed6a4af3ee48ba8e2317f64c1c5f5842b1dfa32dc65d92b5110a495c1b98f931dde35f47ec8e630db231ec70b81ef1f6e3842731cb1f1f82380c65b8cbb256a0f047318ffb1c0a4be46b08d691ae24adc7998ead281a135c6318ed7034e003c7d19186a63b36c498e4fb19f7245d47118bfb18523dbc67d8fcf1c493ee65f5842b1dfa3c143188e511f72338298ac31b18f53ee67618fb917d610ac77e8f050c624c5474693071cea3f047778c5f1f6238cca168c67196e32ec96e8a9f1b6a363463f81690b9632948c190330ef60efc74f8ab1239a437c8878495065642345518e6f231639827dcd30717d610ac77e8ec31cea3f047778f050c62394465d8cb7195e32b47918dcd1f7239d47e092871bae4c1c5f5842b1dfa3bbc88e849527b2447424a8dab260e2fac2158efd1dde3c143188e511da631fc38686532336194c3868c1125d9466e8cd9143220a23343b88cf9281e30846c392df19b14f669ec8beb08563bf478286311b26396c6d58cb3195e381c61988af20920a947238d85137e352a703cbeb08563bf478286311b26396c8118e231ca23b4c8bb908125be3d546168b511c0e39f4689870b19d1375e9438dd71b562e5c9838beb08563bf473a8fc11dde32dc65d92b502d632bc6568c7f285a35ac70a8dfb1d6e4b74371903b0ef2001c8a18ee523361c2c79e4fb9a7323a346fd8eb725ba36e4371903b0ef2001c7ad8f171dca3ee484a80071dca1de478b8599196e32ec95a8a8f23de42340758c7d18ca416284ad42d243231846298d4117ea3dbc84a4fb9800e3b943bc8beb08563bf4782863120fa2f2c678518b9db204dc8c54e33996e32ec95a8a8f25f249da98ad30717d610ac77e8e751f823bbc98a8c5f1f614c569838beb08563bf473a8fc11dde2a7c6da8cb719764b7462f93151c664c1c5f5842b1dfa39d47e08eef153e3ee49838beb08563bf473a8fc11dde4c548c78885255a2a7c6da8f050c6239447698fa3119a003c82291ff1c323154a168be50e1a3cf2822cfa3001e0efc723877b260e2fac2158efd1cea3f047779315231e4ab46da8f050c6239447698cb3195e411461190db185a386462a942d15623b5a7dcc5cb19bd38ce8468e619b1a2fac2158efd196e32ec95a8a8f196632b47a38e111c2e3494a168c670b9632948c1877b21c2305c61090daa62b36d40d393151cc2345a8c7ca9f1b6a30cc61888af1a0a23347d193151b094ab69838beb08563bf473a8fc11dde2a7c6da8f050c6232dc65d92b5151e31747d892dd255a319c9838beb08563bf473a8fc11dde317454f8d8d26fe30746528ea8a55b50b45cc8d6f25f234945b892771c2e3a3470892ad196e32ec95a8a8f1a4a385c7a38e10a55b423444292ad231e38cc4578d051f5626fa8c7cbeb08563bf478286311ca23b4c65b8cbb256a3d546bc8d0c9f632a7c6da8caf195a1b8c4a1903b1f62460a674cc1125d9381e19782391c0d364e6c98e24a5db2b145fa8bf3260e2fac2158efd1dde421c65b8cbb256a0b546a5819f1a6a43749188d87183e46c47b18df50c7e0d9c6a4801327ee406a6a5cac51b564c1c5f5842b1dfa3bbc8438c7f1e723f7c9688f3d209a3d8c6a58df30dc64234009850b266944766d58cb3195e31fc88c8ee5223a466c5f98bf50e1641243298c3b1b0e3b32943cb971cea3f0465b8cbb256a05ac9438dab260e2fac2158efd1cea3f047778caf195a1b8c9768dab196632bc3bc80070b323c5c88c911f19d2345c822931924fe308c86d918f1f7231846a04fb997d610ac77e8f050c62394476992df19b1463e98c8cbb231d4bb67bd80a320754a1e96e8d7118f60c6c68d8d7b06364c1c5f5842b1dfa3bbc8438cb719764ad46568cb1275e3afc7e68f63250e37846c4897b25d9345e6598caf0e164112626cc1f236140966578cb106be17dc8124fb7977a471292fcd7b18f54ade7e092b71ac235bc6b48d711e663ab492f940c9e7732ec65b8f3aa60f4c1c95b8fb717d610ac7e090871ec632dc65d8c4d25ba36e46578cad1b12055468b8fb901463dea95bd35b1cea4f6c95b4fb9995a32c42cc8e351f720d9c81c5307996e32ec983908d189a4b746dc8fb717d610ac77e8caf195a2b147f58e5d196e32ec62692dd1fd62b147db8beb085637ec24391791cea3f0478390869cbb121c72e91791c0a4b4c73a942d1f82318c69c908715f63d8c7ad81551ef5397665b8cbb189a4b747f58ac51cba))) (q (q (ReplayFast.packedGroup 6 0x50b46ba8ba31876459c7228f6723ea3ac49018cf71e1a4bac7484c3b97ea2fcc7728d0f1c864b3461d5409a6722b1474f8c6327be430c89d842b1dfa3c143188e51065e3d5a8facb3f25ea3d0c8fa8f67281228a42dd92951a8a3e4485980ad225232ba94ad29521fe1a7c26f8ff3275a4682a04cf671aea2cfc6a690c31e8650248d091a309be356485e8a65216242d48eb8b90a52b058408f8caf9fe62fc48d050bd967e353486192f51e8647d487f90ab23da42f28efc56b23be3a42659d3d12839406e605901aa7d72e8c9f54fb99b9a3ee46598d87248a32bc7dc91751c464a547128bfb1966361c67d8b3d1b1232dc65d8f3b25ba4c1c5f5842b256a1b8c19b8f93211a36fc7b14cafa0fa32ba94acfb91966361c92291751c46481c94a4cb3996e32ec79d92dd1f7245d47119295260e2fac21592b519661b8c0aa83371f2642347b18b45196e32ec79d92dd262a39d46dc8fb922ea388c94a8bf51b764d4c6148cb31f7245d4711929518ca3ca43b8801703e6441c69a8e3f1d9a4c547568cb719763cec96e8337211a4c1c5f5842b1dfa1b8c7778db9256a2a3ca03919123de2f94799535399b245e46c68c5f04224d4c7d19246968b491467d8b45240e38929a1d3431dad32ce98a8cb719763cec96e8db91f7245d4711929517ea32cc6568caf000e3b94816853d248a36ec94f91251b1a3364a064caf996e32ec79d92dd1b7232bc656903b01463dea98accb719763cec96e8db91f7245d47119295260e2fac2158efd195e32b47e08eef0dc606141f7903b0ef2001c7a28ee5262a2fac2158efd1f7232dc65d8f3b25ba4c1c7e08eef0dc645d47119295030a32bc6568db907de40ec6c3907d24894c568168c0f02d2406279dcf3b262a40949328d871b763cec6fd8fb922ea388c94a8d8d1b6a317c4d58d1923054096a068fc11f7240948ba8e2317f64c1c5f5842b1dfa32dc65d92b505aa421c777888512f642347328f62a4cb3ee467d92451e764c548ba8e23252a2fec9328fb9204a45d47118bfb260e2fac2158efd196e32ec95a82d5210e3bbc442897b211a39947b152659f8250344d592071d763892812cf3b262a37ec7dc91751c464a549838beb08563bf465b8cbb256a0b54812940d1f82421c777818502d249949228cfb0a7a3cf44668f4518f6301488d8f631bc235f479f5265a04a3cec98a940d1f823cec6fd8fb922ea388c94a8bfb260e2fac2158efd196e32ec95a82d5210e3bbc0b48f311ec64994732908ca4cb061460f8d8723fe499441b930d262540969838beb08563bf48128eef1f7245d471192951356317c6da8f3b1bf6460c7d188cd19d23a7c1958495066a380c65d8cb702d22c9c80c9069181e3412812cfb922ea388c94a89ab18be36d479d8dfb23063e8c4668ce9077e391c6ec8e03196e32ec95a8a8f1f82409479992f924ee501a674d1751c4633a494a4f3b9f7245d47119295260e2fac2158cb3195a3cec6f98f2b1b1a36d462f89ab256e319c67488cd033e0dec7d190e11c7e36746c48ed71f263d8c558893f21194ade95b8fb922ea388c94a8f2b1356317c79d930717d610ac77e90871dde172c6ce8e9f092a31ea95bcf3b1be64adc7dc8e831c223cca741cfb922ea388c94a8f2b1356317c79d8df3260e2fac2158efd280e3f048438eef0b9636740b48e9f092a3a0a63dcdf3085605a4741d11b20323d8c4338e829e573cec6f992b71f724c1c5f5842b1dfa3cac7778fc1281a45d47118bfb196e32ec95a8ebf18f54ade6b08d6f1ad235c495b4f2b9e563ee48ba8e23252a061479d8df317d610ac77e8f050c6239447699177210232dc65d92b502d633a44668f17196231ec7408f291c4932c67dc91751c464a5479d8df3030a33a46d88ddf256e50346b48fc1210e32c46bd8c7a9e573ee45f5842b1dfa3c147958c7b1f7245d47118bfb196e32ec75f92b49e5750347d48e1117d610ac77e8f050c6239447ab4e119c064be465b8cbb256a2a3c6928b991c2e2dc47088d791ea533a66d88ce899633ee46318f3b1be645d47119295196e32ec95a83c117d632bc658837b137e38fc7958ed71c0a404c3628fd91536219c8104f3b9f7245d47119295260e2fac2158efd1e0a18c465b8cbb256a0f0479d8fb922ea388c94a930717d610ac77e8caf1962495c6cc8a9b1eba361c7fd89bf1e5640844338eef24be384a7fdcd991f7245d47119295153641347fd8c7a9e77423479d925f276641046b08d691ae2345c95b8d4b256e3ee48ba8e2317f64c1c5f5842b1dfa32dc65d92b505aa412c8438eef12f639947b1504b9f7245d4711929513563f047998ead204a069c82582a49a9750348bc8fc11d1a3bbc38588771a954ade68b8fb922ea388c94a930717d610ac77e92b71a2e3ee48ba8e23252a061467452b79dde3f04756940d0e1626ac79e4ce9a4323cf429e92449a2f3ee48ba8e23252a4c1c5f5842b1dfa3c1431888cd06f63e8c7a2914f1c7e40947e08fa91dde318c5f281851b3a45e4746870b1a2e194c67450259f7245d471192951d5a50340d38d169ebb3d747dc91751c464a5454d930717d610ac77e924519f640943e48ee5209a3dbc7778e25256e3cca7aecfb91b62318c5588ed7001e2bec69a8f5d179640949224d199f464d4a6cccfb922ea388c94a8d9918f54ade7018cb71976) (ReplayFast.packedGroup 6 0x3ccc73a8ec31ea64fac75681a71d9a23347d18c5f1cf14a8e6da89ab1b4b067c3bd8cf9181a47f284ecdd127f2364a75dcc63194a309c7b3832aa2ff45fc7e08ebb19f639d4761542b9f721ee41a68d8d18ba36d4a158ce30ee22c1446e90df19523fba885cfc1280d2ede5db8b04a6db2e64733827926d9366e6cd910aa10b3654842535b9f724d6c8b65365a2021d148064e6799ce399a9e4c7b927914db64a5936ca33b339c8ce91a11ade48a48b3838f0b8e4842738cd03184d45fe562917ea4533ee4776916c98df4c147c58fb51afa484294bcb4f16aa47e27cbcfb9273a2a1c8365153a60a3ee47e98f050542237463c8c5f158a09d47498e9f1cca3a9c7a68c3d0632454a84dce9318223b628d8c9cd158a2cdc8d8909b25fa2efca0e51b1a2762b147028f471a223bac69f927d1ebe331c6628cc323623e5c5cf8e17032649d494b93051a1e2b147328eeb139a20f4929869f18de37cc3a092291e0a30f477e8f4d030a05a41728e711e2a25744339364a4533ea4914909d28194a5e6708f52a3632b1470291b11dd6064c7a987c51fa6344493a8ce0a1372b141e9941ca36f34b47a651b19846339c702883d139a2b1459b8b8316ee46840c992751dd646c46708cfa9dd744ec59b8a651a8a3baa8d8ccb524ea33848d84d1199ce1524975509d983e36ec84e8c5f1a2142766da89ab1b1a361c6158dbb119a4274816870b236d34466c6934ca363487c6f8844b183e361c8d791b12396067c6888db91fa636d478b8e0521362f647cb8e1722ea388c9e689b725164a5c9828d0f19ce4f345628e6516ba3d4c34f91751c462fd46e8883d139a336463792eb281a45e47d4942d1b4a30f294bce250f723ca2625c963283936967988f4c9a2337346878bcb1be6487c6f88cc31c0a361c5ae8f5317b23e5c70b8dbd279a45d467c8ecd180e34446d28c4b252e26dc951509b9a1e361c5ae8f53243e37c42258c1f18524f345ec8f971c2e45d47118db1213646bc8e58e25033e22443b48bcb1be637347668f2f1c0a154c951d28b107a494a797d19123194bd66e68d0f25ea501c7e09087213645d47118e2516ba3d4c6d88d87183e486467c8a531e5e1da4918924f239632cc6fa883708563f645db8f63107a273487d4f2f9a1e36c497a92191b0e33e452993cd1d9a501c7e09087213645d47118e2516ba3d4c60f8c291a722f9470291911122493c8e58cb31bea20dc7ec8bb709863cba6f8d41b28394bd69828fb9280e3f0484393cd158a36c46c38c1f033e0dec918924f239638fc65988371a7210ac5db8f631cca31c284dd3cd1b62361c60f8c290f724fec6308e0b9c162f94883909b20ae499e31f8c0724cd441e3b88017220e34d476691909c1f36ec8e68ca51c1d4cd66a49334a663370c3a39330a6b73f949d1cbb11c2d40d67dc8ca5206a41aa5d3cba72745436e6168c2b21b54bf6a0492fc9a4f37041409008a6a30f0489d4d0f941a44ea982c2d522755026255913a99cf2a3c89d50c382d644ea611c7a5227530866108c232059357e8f48d5ea27744ec2158efd1e0a18c472890c319ce45b42b58ca528120cac9828f251a1e459c9a88d271d224d6c97a8df1254639bc6658eb0a5eb44ec2158efd1e0a18c47288ed322ee420497a8f43162244ec2158efd1e0a18c472890c319c12c4658892ef26b64d4499b8d2719ce45b46879167227610ac77e8f050c62394486193051e4a5024533832b194a45d49e68e2323ea3f047d48eef267239bc7ab8ccb1b1a3ac47678e4522fa38928fad0c3280d39167228ba323e94d6e2b593511a4e3a4499b8e0519ce45b46879167227610ac77e81690df24d6c37c81690ad64d446938e91266e3814673916d1a1e459c89d842b1dfa3c143188e511da645dc8408fc11f523bbc8ef93b70d56164498f8ac526363a129add35b1cea38947618e4517f6353492893511a4e339c8b68d0f22ce16448ef52519dde3ccc6ba8d6f174649448d153519f72339c8b68d0f22ce44ec2158efd1e0a18c472890c3260a3c94a04832b194a3b4c8bb908125ea3d0c9a8924719ce45b46879167260a44ec2158efd21d637c48565247984e41ac31f845119c23aac7ab8b11279a39d49778fc11dde16448ef924725721dec84f93cf14e24ad2687d13b08563bf478286311ca2430c9828f2528120cac6528d0f113a309c8758f56a60b4c14861913b08563bf478286311ca23b4c8bb908125ea3d0c6708eab162239d49778fc11b0244ec2158efd1e0a18c472890c319c245d47118c651b2536069a884871ddd37c66f88ce722da477c0e68d811d814d46a04832b194a4ce463dc169184d4c16a048495227610ac77e8f050c62394476991772102430c97a8f430ad6381469393371d224c146b88ce11d562c448ba93cd1cea50b49778e2317ea3f045ce848719b2421c6e68eef240e4ce46758c7b263e2dc2928c52124a247d49a852518a4205848618f4324a15026a04913b08563bf478286311ca2430c67093cca813502471d8c3b240644ec2158efd1e0a18c472890c319c1480e8ba8e23158a44ec2158efd2186389436e8eef1f82501a7b3cf651dad30ee3dc8f28a81350248618e3b227610ac77e8f050c6239440c28f291c4a388c6709174a813430c0b49339158a44ec2158efd1e0a18c47288ce722da15aca048ce11d56)) (q (ReplayFast.packedGroup 6 0x29c4740517f9b7245fc7d4927527920cac74f9395065e2b129e4d3c9065e3c8a8bfc9cd173635d4907854927ce46842f48b829d034d24a0d4e7188ea3294613906b0c7e29c49e790e49c933a547244ca3a51627345628fd3065e4a2c59b8b9b1b0a328c7388e0509aa23144ea8ad91d024d6c7828d3f175a2ea45e7917f187a3ff473c8f4c9ce32b1459b928b1b0a3f4c6888e811ce22b1459b928b1b0a2e6c6518f531fa60cbc688907b24ea3c8c74090a71ed22c5c62f8cc51d3e0cac24a8fa3066a1dec4d58d8d063232949e481691fea3b647678f329ce31b7461e4e79a6da32940b482e51cf2317c738909b12e139e67a98f231d7649d27fecd491afa3ff28bfc6dd15894f2659386dd187941ee5628d11166e36147408ead20f64db436e8c3ca0f72b1475d81690dba30f29b6c7e51ed13ab6917819301364cf49244f5187a63f32650cc63072a32849ef877b1f463a7c9a8800f065646548358cd51ea24392853cb9b19462cdc6c28dd11b623d4c93a8ed323f236d46c98f2299472cdc7d787bd17053a065628e811b623ea46da832f28193a063188e511da645dc8408ac51f9e3d4c8fc8ec31cea3ea46318e81198a3c8ca13d0c3283933164d58cdf162f0a847b44e8198c61dec7d1800f1dae4d460c9809b21c9361641e92a0a5cb06bc9724ba79aea3ea45d34d01958a01bc6808d8499073f4c5e180251761343e7b490cf0bc232ca598c2a123014cb610788e526b54df693a92771a51353e6a78b97063635c468d937d1f124cb459853eb99ce4faa98dcce7263548867dc83372442373479e4bc39f722f0a929cd0f24a52dce6878b72a5d7339c9755305a10e4c146414e6ba60a39aa5b8cce716e13a969a88ea4a07f308c81f54139846504a980d305260131a69a88c68a4ef339c93b4fd99fb2421a79fd3051e7d4cb6996913a97bb339c5ee52b199ce4ac2692cce71a492cbe6738b2ea58f4b1c89d50c3a1863a029f3d3e722754df69be913aa5b73ee496d52f1a5e244ea930d30524c139969828e649f9b3f3489d4ebf9d7e44ea9d7d3af22754e9e9d3913a963b430c58e5385a60a4e12638cfb918e1439e873913aa45f3ee491753eda1864fb2831cce727954fde98293f6a3df339c8f752b3a56644ea87dcd0f21f550467dc9410a7ff339c9ff540198465002907cfb9241d33f66738cfd20c54ea67dc93a8a77b3ee49de53719f724dc293ccce724f14a666739298a5ab339c96a4f6d9eda44ea950cc2325413d1e7a3913aa5af4b5c89d52e9a5d244ea970d2e1227549ce7dc9272a73b3ee49ce4b7f96fe058c16c8b169c373ee470d4f89a38a44ea91dd23b227542be857913aa2c33d8c8434e0999ce382273bcce71ced33067dc8cc0a1473ee485150a59f724292872cfb921c9427e7dc909e9fdf3ee47f7510b9f72438a8a6cfb9229932167dc8c84a17342e489d4fc39f86421a777ceef22153f967dc8fe4a183430489d50cda19a44ea85dd0bb22753bb67dc8eec9c2b430c70a4f8ba60a3e2a5f3cd0f17cd41ce98290729a37430c68d51a599ce46928d1cce72345468667391a0a0834d44820519f99ce467aa04d4090a99404e9a890129f6b4c147da50059a1e4012801cd0f2005400668790009fff343c7ff4ffda60a3ff277cd3051df13fe69a88ff89f77343c7dd4b8398462e0a5fecfb919fa2ff44685113a52e444a7b4cf692839435e4668779202e368c647507f964a2cfc97e53fb89f250726bccfb92276380c5e18bb1004a35e2663cfb9227637ac74f832b0ef60efc6528c271cde332c88b8cc70f8a330c4db8dbd092a35d45628b131a9a2cfc85d8b7f04022bdc9a38fef01ba325c9fd907f21ae0b947058d4922c237346f99018a2c34c146738d7518de42747da8e091b064582705d0871ec6382c7c4507f9d3e12545518dcd1db14d1e6c7934720fd38a674f832b1bd638a46628c97194a39ba662cfb91d3e0cac1df8deb198a3a7c1958a71194a39ba662d1171c7a33143e29427136e39bc06e8a9f27f5509e6c68e9f065612543bd8deb1b7a38f466287c5136e39bc06e91cd27f6509c86f4e299f723a7c1958e4b0ef637ac7148fb90ef6363474f8dbd1946438c6e38f3320fd38a67148c271cde332c8534e299f723284871523d9dfa3394705c42b0bbe4a2a799d1cd268d4fee885926b0bbe119c6728eeea4d744ec885916725164dd4914842b274e49aa84dce4b1eea151484d509da60a356c6ac8fb49f831d1c7eb53f99f52503258fcfb90cc21d1c642542198465082843d0872217442c58f93f91f8242747128c1d0f724fec7998e0b27f242747128c652479382e5cc940d18ba382c3b8801723b634d47258e2911ba069c6068ead210a3594a158fb919ce3ce4916920f26da468a91ece0b247a4fe484e8e25163e1ee4903523d99ce430c00b8d3522162e5c9fd8f331ad62c7c9fc909d1c4a1ee47e0923d20f6361c8cf8ecd1c0a3ab49f68dfb261d382e58f93f9213a38943dc8c1d2356415c31f89af09c2301c91e8dbb1b0e472c8d7819f269a365c67c53fb963e4fe484e8e250f7230746308db11dba48f46c393fb1c153b767dc8c610f7230742708edd2792415c46787711efa49ca74dc0171c9636346528d031d363aa284ecce7163e3f0484e940d135645fc6c38b5d1cf236d44d58d871b1a316c7078da49cf3) (ReplayFast.packedGroup 6 0x49846da89ab274a389467191ff1f9e33ea671d3cd158a45d471193a51c4a1b7477753a5a79a26ac6da834d18ba30749d28ce30ee2005c60691db1a6a4214a1552a1a79a2b1459f8eeb139a36147a95261a542498291dc83d174648eca10935b16ee0e3c8d052a19d62485c9228ceb279a2b1459f8f050c6245d471192a11d62485c922932927994a86712883d139a4a84755942d2476361c6a2935b1be60e3c92952c38a52317413a8d8d2586302c60491870ef60efc74f91cd092a437c6548715283e3fba961c52918ba09d47b892c303e6482446e8c84a653317413a8c1f1b6a361c9948c0d1812481290bcd8d279a2b148ba8e23185233ec7758e25135631742708c1d242e415c3b88f7d24e5498675892611dee3bbc92293cd18be36d46c68e0f0ef638ac91653f7a7ee2f6c6374ef7a2ea388c77b8e25279a1b745624ef7a48a3bdc9e652619b1a45d471193cd24c209d462e84e1242e2eda930d1751c4638949e68ac5185233ec6da8fcea66b4f345628c2919f636d47e74bb7983a415c7be8bb69a8b4f344d58db527d63a3438581a7205a23347d18c5f230d2cf622784cb1ea53bde99488dd24593ac67588ef7167a35149e68eb1167a3bdc5628b25090e3bbc4bd86e31be64f3456293351d7e3f4c914842b22ce49848b0533592f61b8c6f98c2919f64f34562937514ca5074946842b266935168bc942d279a2b145928df3185233ec6a292c7251610ac93591610ffe3ed46c19374a4d725ec0aa926a967b4f3456291751c462cf47778d37279a3ac46e692069a6f1b747124b3da79a3ac459e8f6f8c7613847b78d3725912cf678291751c46389459e8fa91b26503299ad33522c13bde9e68ac51d623c1477b8fa9281a121c77790b922ea388c96688cd033e3c5c9ab8d929def3ac46148cfb21724f345628d4522ea388c90f8ef7185233ec85c91751c464f34562905d22ea388c9e68ac50dba3734712833709c23074622505d9dde417428693cd09c218ec96480171a6a3dba82ece251b723f3a77bcb3d1c4a138460e8ef71dde373429e905d160a005c69a8f3d1be609047d786730ffe45842158ea7194a452493e4faf8b223ebc8b093351f6a360c9464faf88563f4c9d3941c9def4f34270863b2592005c69a92cc967b4f345628eb1185233ec6a28b3d1dee113c7d790af04022e0a85cd1751c464f34562898d069a3bbc36e8e249d6345d47118eb11e0a42e467591751c463ac47128ef7173e04fca1093cd158a1b747778185164a4fd459b8dd5248a3c1490f93ff207e356c6b08d5927f237ac10091ff1ba64c144668f45223542e67d48d9328192e7e7588f050c6239445cf8f56a7eb45d47118eb11c4a4f3456293f522ea388c6758eb11c4a3bdc9e68b9f22f23c14318942d27d63a346d59245030a0fbc8ff90b922ce316491453f58dba3bba5cfd1751c46364a77bcba3173e3bda62cd3f922ea388c7128c592603132c9758e771b2f00949ad50b9a2ea388c7588e2519d64f345fa8cd9107a45e4a168ba3233a2ddca104dd399d645d47118eb11c4a04fc9e692451b0e2fd40c291ff19f248646518dd315361b8c7ec922922ce336441e84c322f242e44a5942c98b33ea46c9940c9b1f363c6548c589d6349149e68eb11b2e1ee49804eb1a48a3ac492293cd0f72361c9fa924518364f343dc93e51b0e3c143188ac5243e16449bf8da524914dfe21591611a924dfc2438d5b22f250b46b28e8d1d9a067c8e58df51f6a37cc84d537fa79a2b149bf87b9248a33ac8ba8d49090e45e4a168b991296399c84d8df3066e4e148b3935b17b62e14794844b176d4fd677785290dc64fd480b836720353ac67588eef1cd610ac7538bb5283939ae9e68ac522ea2e142258e6aa6033ca46328e0f160939ae6fa8837144245847358d4924523e5498091669d634f343dc8d87158a14a479893f51bea112c1b38f2f1be63ac478b8f289d63233467c8c0f180e4b2400b8f751db24db421591611a92004c7c58fb51afa3e52797c5290f72405c80dc8cd1e2e3d1480d92c89b4b3ff496d930ea137361c80b88cd1e2e3ca29bfd3cd1e0a18c47288ac526fe3bbc2438f569def50b48bc537fa48a33ac3188e51280e3d5c7d48c651ad62e745b88e051c863aac29493cd0f72306c6c3937f0ee22c1400b91db239634d47ba8ef706ce4b446cb8e8d19f2086c6078e671db21f9491653f99ae235bc9fc533b8d6e3d429a4d3491b663f4c9d3941ca69350745da8ea71ffa3da47568c63194a4d245da8ea71d5a39229a4d06b184e39c453885bd269232ca7d9c8db0b32402480588491f6534269528d089d9f3b3c6198c3126753b3e70c8c2d18564cea9f9d1f723e6346c76f4c8f9b8a1e2c64750a79afe439a9f8cc1d27e141ee90f93cd22ea49247118db120f63f4c9de90a71c4a4fcc76e9244a14f4f3436e8ac4a0f74e9ca0e4e79a45e49229e7cc3d0c613e2e6a48f8aa7a318c47288ed29f17122c7c553e1913a32944638ffd27c23e949e88599098a4f3a7fec4751ed1349e7d187791d3e349c8528f2d1ed14e563e28845196545fe5aa917ea793487c7a9917fa492483c5974ca399464a2c5628b371dd627346c28f531d8639d4a0e8bbf07a63da497e847524924b6c8bf924925b63da423a8ca518c636cc9e48c6324924b6c7248e70a79316f42fe8c2720d6)))) (q (q (ReplayFast.packedGroup 6 0x460a761cec325934b2463192c91b624f345628c2922ea388c76e8e251f9e33ec60f8d871ea6487c6e68ce919f237cc6078c0715364a844e692f5200a48d46fb82ef0986003c3b48f151dfe472c7e1863f1016417a5e3cbc71ca140169648db1279a2b1461491751c463b747128fcf19f6307c6c38f53107a40148018e051bea4ed290fd2c91b624f345628c2922ea388c76e8e251f9e33ec60f8d87243e067c1bd8e3f1a7248d4638924f2462472c6f88df5085645846a48d7d127e2c947da4edda5924f3476e8be5279a1ee49648c611b62361c60d905724ce46aa76ecedd24892f969e687b9259231846d881f31c7e48d45f28cd9248a361c8834cd9a5923b749e64c29a59230a466c81f31ff238fc98e4cd998524f349648c6127f130a69648db122ea388c9e68ac5243e3894614924519b210ac9248d3f20f64a2c9b88c631dae3acc0078afb1dde34d45e58df304823d346d08f8b1ebd3686964921f2492318c9b88d871b4237c266ccefd22ea388c71293cd158a336436e8eee9f17004c7c54cd9a79a061477e8f050c6245d47118e25185249146c392c91b622b145fa8f3123fe4584945801319b2318c95193cd158a35240c292c9183e361c92791cb1bea4d4480b93f719d14a8e0cf8769254633a49688d39268645e46f98ab51d1a38146be8d691fb14fde6f993f6a6a34b246318db106f638fc9a88d3898534f3456292c91b6230a47e78cfaa7f3307437c91aa9ff32c149a892c89ad335a43fb8ff8a4c3154c22a90e49d674f340c292c926e2221476b8eb319d14b26964921f24c23bf42158d3f24924f3456293f9187a4fec945941d1dd61ee47ab940d1dfa10ac75f8da524515036a0693cd158a4b1c9e4540d9f52485ca064f579dd64f343dc8ac524c23bf4215941d27f64a2c90f8d3f2492485c7ab8ebf1b4a48a27abd2c927f230f43188e511ead485e9e6921726524912775d2611dfa10ac90f8d3f27f64a2c96493f9187a4f348ba8e231c4a3bac6518f5324763ea4a0353fba43e498477e842b1a7e4f3456293fb191e36e49148eb12839323e9fd92611dfa10ac90f92491a7e4e749e68ac51a7a50741e98fcd275e35ec6bf8f4d245249f46478cab22594fee90f92611dfa10ac69f93fb2452420c84091751c4649bc71292c927f230f4a0e90c31e4a35846da8b3c9e4b420c84093cd158a498477e842b283a45d4711926f1c4a487c69f93fb2452430c6fd9249273a4b249fc8c3d0c6239447e78cfb1b0e3c949e68ac522ea388c9378e2524c23bf42158fcf243e34fc69e921f24c23bf42158d3f27f648a48ba8e2324de389496493f9187a4f347a98cfb284e307c41b8c5f11ba4d62792cf25183e20dc9b08ee923652cf6a068fa917462cf49758e771b2d4fee8ba8e2324de364c9308efd08560cdc6fd921f1a7e45d4711926f1c4a4fec69e916b06f650745df93cd1b72349c5958e0325924fe461e8631158a2cfc6a68b131e164574a0691791f5235d45d18b3d1f9e42fc81e8cfb1d1a361c385902ea7f737ec9308efd0856487c69f93fb189648a469e8db9066e498477e842b1a4e487c9248d3f273a4b249fc8c3d279a2fbc595940d265a3ea25f7cdb91dfa10ac90f8bef17b24bc46f88f4d0bc236242da8dc50f163dec2cc91551c6a3b544c3903704664a225f7d21f17de49f2937d3cd0f72487c9308efd085634fc9248ac5273a49bc5f0933b261d49be9308efd283a10aa99dc3d31bf611d47e68d7b24514fe69308efd085645d471193f91c4a507477e842b176a3a9c6dc921f249232949e68ac50b2245d496d933b1ffa31946dc8dc502aa1be4937533b9e9a35246c1933b1e7e3ed467d8df517094fe69e686dd1589509e5cd90832102487c9308efd085634fc8ba8e23284e4fe4980940ca59349848ba8e23259250847124c4d906e3132980d3011f5150869e68efd08563da418c941d243e34fc0c294212452198437190191dfa10aca0e921f1a7e3da4a10922924924ea466050199dd633ec68584951dca405a660c6e31b7219849e681850632342c7a290d6a2d74554796916b19815086a1093cd158a061418c921f1dfa10ac69f8f7520323d6c7ba93cd030a0c6490f8d3f158a22149d292290cc245ac796941aa0334a2c651816920324cd4914542192e2095c9e68ac5030a0c6490f8efd085649246bd8f511bf65084a0080db23624e745438f9714e23304262902aa3633bf421593cd158a487c9458ca326f639948d88eaaa8032b146bd8f511bf6342aa10cefd085622144bd928b1cca3d3280cc6610dc640629d2cd7b1ea237ec5439018a593498477e842b25923da29eecbbf1afe1b7c86652c9a5924f3431d93dca5934f3431d924509c24b247b78017110a34d49d25335a3624dec7328eaba4fa3c3c7a650179b0e36e43719016a74b4f348ba8e231dfa10ac67d8eeb1c4a18ec9459245243e34fc562853d1e7a25ec3718f4d1cca48a2775d28b1dd62b12675cca31c493ac66bd8f50a4c3487c9308d3f08563ac46c68f050c6245d471193cd158a26ac6758eb1279a45d47118ac5274a389475591751c463ac49d28e25279a26ac6da91ff266a4912755c6dd1ddd33ae8b3921719d649149948e25254220f4755942d17464faca1086dd28023a346e78eef1f861c2c0d381372122317c70752619d6245d471193cd158a) (q (ReplayFast.packedGroup 6 0x4db462f8d8d02d2388a5f6d2b1173a4a647338b7104f217645f6920b1a523a947ac8dab236d4dc676192c91d5a492496d8fd31a7e4f4c945937b26b64e7493e8cab1b7a4d2473a92751f52338461e936d02d22d347918d8d18be3da4711ca9f1b3a1dec74f8495065639bc64b8f331db12d368bb90811ae22e5ca0e8ebf06362b145a68d1b1c454e767698f271a4a49d29e9d3d3273a49229a4d34908ce4a2c9b893d3188d4dc69b88ffd25054dc69b88e510c623c149a4821f19ca37ac9158ca51d2a186c2fe8b5926e239443188f052692087c672846725164b8c851896f25221e2c6e58ea6a45741b406e8f689b97372c9154b59a6924dc472886311e0a3d34a0e8303275d4d269b8934924ea39443188f0516b234fc7ad8b8b26b64e4477c8b5925062e2c93e8dc11ffa311c65292410b321a8c8e84ef99e9a27fc2e0850b213a3be45f3900116e62d1c13c8bf10212467c6f68b89170e165ca048b3516b52e2e7ad8b8b26e239443188f051eb64bc47a68b5917b237c49418ffd188e32943c58f6914e23cb474b90d297174a2c9ee941c9eb72d649249371269249d4907939117b237c49249371269249d4907928b25063ff46238ca51a7e34f453890d312e23d6c19b8f2ca7234a2c5ac8d3f24fa507469e8bb5250637047fe8c47194a379444e9391098a2e2c8679109189e44fc74a91451bce434c60c8c9510f645049f052839fa64e9ca0e4c47a4924b6c7e993a728392d665ac8b3f0b224bf45df941c96b32d3c5aa917116b22d5c62392ef23e6141c76f4c47988e3a9c7b48c5f272a4a0c6238ea718be36dc7b48e9f1b9a324a941c32b250639c43bd528398be27649418c99265d311e5da941ca6e34dc476991f31a7e34f496493711da645dc8408ac5188e2d349778c9d26322d4c6db93711da645dc8408ac5188e2d3497791f3194a492462f92db185237043008cb31d9e1be461c4c9d8a0e3c8a98ccb5326323b0c64e8df322d20734769937123e64924562934908ce2d047618b5326e23b4c6f9805f08ce32746db91f324922b149a48de521f6311c8bb9081107a3b3c45c8da4a1f743eca169035241e37d45b94b41a4162d0453292b304f22d8c7da52b39d864acc7dd8f4d241e50b298cc33725153ed6a168fb51e9943ee77e8f4d1e2a142c87d4c9d82aa2d4a9b8d2c916a6121c7918c5f1ed24e549b8877b1d3e0cac7385371a5922d4c2438f2318be2c5c6dc8dcd23052d4e7e993a728392d365a68b5324c5402e4728e08a06b3c147778631206a3da46558dc1272a47448dd91b90ef6166423a8e511da645dc840900b26e232748909319188e3b6c91f8487189237348c2523fa47e4724769918118ba180476751c98a0e312281ad2c9206a3c143188e51283a3da465991c9090e3c8c3b684750bc23b4c9ca8a7118be2e549b8911317ee35fc93e4b959f463a7c3bc832b201641ac6b18b951f1140d69648f050c623944a0e8f69196647242438f2308ea2ee45388c5f17ee4dc43bd8e9f065640d25fbcec31e0a18c47288ed3269250b4889927d194a3db45fb928aa3933b0c78286311ca24d24a1684751da647cc93e8d7f194a3db45fb928a9c47311c9775371a5922b142438f2311ba37348c252439a9207bc7dacd831f69419663391e72296062420b90649927460c6499186a12f2fcc5fa909699fb420467e842b1dfa2e3a816cbc722ed33f667e902d16ba490c8408b4f249245dc769927526e2388c0078e9526322b146318ed31ca218c48e493609c472d3c7118df124922d74921902d19fa42048bb8ed324ea4dc4631938a9c4740b467e908122ee3b4c93a8e510c62388c44293491879388e840917719fa3b4c93a8e510c6236c4711908122ee33f47699275205a318c79a4e23a69230f267ed08119fa3bf421591771da639443188b4f205a2d749218e231be2140c9108c3d131a22149af853d259a06144668ec91e8a0d9c9b68c04a443488467e8efd08562d3c924908122ee3b4c7288631205a2d749218c311866121c6e68edf18be472473c939d18be47246628e6926c139e666f8f7f211d4886562935f96ba490c816931919fa3bf42158b4f1c4637c4840917724924e749af8f271af23f4a711ccfd1dfa10ac5a79249205a42048bb8b5d2486388c67e8efd08562d3c924908122ee40b45ae92430a7a32d47938bc32752370491051c9962e4db476f84871879388e9ce8cb52632433c5e18f2699fb420467e8ed322ed33f67288f050c612e3e78286311ca23b4c8bb502da10240b48bb8b8f08564a2c5a79249241e09e45328cfd1e4d2e3e84091771da639443188efd1e0942be8d191a11ab63564091935b01a242bc5c790cca05b420481692751ca218c47118e510c623c1477e842b251639443188f051dfa10ac7b48b4f24922d749219349187a47246d88efd08563da45a79249158a373418c8e791fa61b8c5eb93bd1a163d1486b51c9a6323a2c19591c91fa64dec93e8cab18c648bc9b68c7a9c4750742158efd1e0940b676991769827318c9178ed6a39336c437193bd1b9a435a73ccefd085639e49bd8e651d6249f47a68dfb23912f1e5e38ed2a6973b6c7124c15982a304c9a54c219842423c84b8c0f1b0e40b2727c9af0e2a393a8baca9f186e3e067c08d0a98533ff480487790b323a547388f68a79b27549ad4e4f9c9e) (ReplayFast.packedGroup 6 0x4ac470b4d7ba5922c5ca0e8edf1e464db40b48ca51cea3ab47e98b5f1e4235ec964941d162e3c847918e510c623c147b48f1526da05a46528ead158a0c646e68d0b01b63ba4613906f18c629c493a8cb31afa3c3c7a64d7ba2263a2c9059249065635e46138c6324e95076a0e8f6926da05a46528e751d5a3f4c6b8831b169a39443188f05275e3afc6bd8f4d184e41bc5c98a711a3632cc6808dc91f9b1a8c8dc4d7b92e23dd473a8fd3283a0c6c6bd8f1526da05a47e68de11b9a40725a6d2c91da639d47e98b4d19c135f673a8fd31afa2ea49248d3f1786320c9788f5ea2ef45dc8408b511cea3f4c8898ecf2492320c98d4f15a5922c5c78a8f211cea3f4ca0e8d7b1be635c418d8ebf20824ebc94592c91e2a39d47e9941d06364ebc20f8f4d1e0a18c47288ce0a5174a2c9e68d3f278225ec7a64f159e2a507473a8fd31af637cc58b8f471bf23b7c6b8831b1d7e31a48fb93449bf325ec9648b171cea3f4c5a68f231ca218c47828efd1e8e37e46f98baf1e9a34fc2858b0126b642744ea8ab51d493c56442928aa79b39d47e98ad927993a9675286d91e2939d67618e75269242bc7fe8fa9187a1b8c64d4ffda83a3ff47b48ead18c630e47248e7098734b246318ca5269230e461e86311ca233847698db31d5a2f5c3b485bd0bfa46546138c3520d633ac66a8e8098731b8c64d4bd79d860cdc8578e7526922f5c61e8fa91b663da46528ffd113a30e463193a119652f5e6e6941d17ae3ab47b48337194a4f849118d0ea15f42bc19b90af1ffa32947568f69283a4f846878c951d2a434a857d349215e3b4c7288631187a1b8c64d50afa15e2eb46328ead1ffa30d41958e3b27f12eb69458bad241e492494b90af158a389459b89cd164a4bf45df941c975b42bc9458ffd1d5a2eb49458b5522fe3c4c69f929926b64f74a0e4bad975a4b5c2a4827923f23d6475a52d7a5922c5c8d18b9d17323c825d6d2c926922c5c6b58f231ca218c461e86e3193542be9459113249234fc90790af175a444c924920f1a7e45dc8408b511ffa09e453292d725d236e46ae8d591d9e3db48d28c650df24d6c93e8bf1274237cc7ff4bada4163c4c94c935b27ba507294cd2c9162e4a6479050afa22649249078d3f173245fc9058279215d4e0626593809b7b3dfc84b5381889e482a58bcc5f162e3ab49c0936106563a7c6de8bad18be2c5c756938126c20cac74f8db71b9a460a5d6cbad1b9a4e347b44bad9d862eb473a934925ca30f47d48fd31ade2e643188e511da6444c9248c831af22dc49054dbda5924d249728c3d0c62394467052e5a5ca36f462f8d9ca6fb49d4641937ca7033b0c964928b175a39d49a48b1718be4e0462f8b171d5a4d247288631187a2c9c1958e9f186d4e066708dbd27023b0c62f934923de326462f8ead164e4e5c1954c99987a18c47468da91b9a460a9c0cfa9186e30f26decc5f194a3ab46c6877b1d3e4734195906b184e062486f8f691b7a29c48724ceba2264a5c6755123983a1be48919380996b4a3c3b48d389673436c60b8b3921b92eb65d68cab196a3da46d78c5b1d5a2c5c71e91811d0e15a464c906b06563d9488f8e8b232246525d6ccb31ed236bc62d8ead194a2c5c538906b06563a7c6e68c9297532ea45d68d49002641ca5c1c5f3170547de8fb91f31dbe2e5c6b881bb2679326e7b48bd71d5a32940b48c391966370464d81690ef2166474a8f45254a41b464b901499373e9464d8c9520da17f44b892a525f52d2e73a8ec2962b2c547828630962b2d447288ed296a32d4458a8b4b24c545c667e91709a6333f46985023a0462e92756ce051d5a4f4c96d93951fa64f3c96d8bd316ae4f4c9458ead1c0a4d246518e5124ea18c46b78d11187a4db48a9937d173249e46a681691b523cba6a6cedf1a9a507418d93f2a79f50749459349175e3b4c9e7936d177e3da46bd8b55169e45c47698f271ca249d49be8b990c6235d47828d4f1dbe05a46888ba91756363462f8da90ad24604717877b077e3a7c8008fb91bd63a7c195877b077e32946138e6f1996445c6618dbd19ce03748e6934721c5339e6738fb90ef6331c94790db1c3e37ac74f832b077e392c7148ca5184e39bc6659117136e005c881923d1e0a18c464093cb1ca23b4c9d88e192312307482d50019c4a383c24a90011c722ccc7d553cfa79e39425d7d2c9177e3da45e78baf17524a2c8f99113252e399459f8ebf07a63d34a048f05139a382c3188e251b9a03747288e9b1e453cbe54f8d2ca4f34d247288631187a0b9488992971b12389493c897b1e5d4cf618d8e14a2a73c9c9648ca31ca218c49e9928b1c0a3ab493a8d111c064b6c8f99113252e3894a0e8f691d7e454c7904ca3a592338496492db1da64a5c88991f3179e2f4c5ab93d3251638146518e251a9a3c8c6e6933d162e363463292db222636f465586f9183a3a849a68c0909c23a4c8498e0f0ef54cf699e8ccb1d372c5c6328ca50df230747378e9b0656396474f8c091d2535366a68d71283a35ec592831b163a41048098f890e822c8c5c691a9218247942ee52dba59234fc92492db1fa64f4c945937b26b62ec47568e0526924e749b88d6f1a222f0c6708e510c623c1461e936d02d22fb4964924925b63f4c9e9928b26f62ec49b88bc319c23944318927d195636f47b49349187a))) (q (q (ReplayFast.packedGroup 6 0x471e62e8e871d3e0cac61a4e3d84ea31746db8e3d1d0e324c56e8bfca6173c143188e511e453a4e7768e511e463ce446e82a104ea31747498e9f065630d282bcbf517e61dec72590dd002e138482b4e3d84ea317460e8bf517e61dec72590dd002e138482b4e6d98ba36dc736894309c236f47434b2b9e0a18c45958f050c6238f49858bb5205a471c562942d1cfe3c14318930b205a50b45da91c71b6e15144a191bf207a49dc74686e3034e3e046e29184a37f471c6db89430dc63e0479c4e7f9dde39fc6fd89d9275e3d4485391611ac63ce470d8cab0d463fbc8df4e7f958a0f4c78286311ca23b4c6e68db727622d7c29e8e7f22c24ebc6c193030d6e3cfa71ece5119c12cae7768e511e463ce41508eed1e7236d45958e9f0656317c6528e3d20d629c496e4e7fa48205546c48e7f000d40f690792a7128615146db910b245a1dec19e850d230a304468553b19e0a18c47288ed3212638649d88fa3207a44c4746530ba05a471c98593311ddd371674f909ea6174c2c4ec8add1b894c2e5628f050c624c2ca16928d179e14f489589ab1b6e2b1463c8dc31f6632a46e18d091b96386c8b08f8b1be62fa48044fb38ef616648c290092482069c6f991611f663e2c5d8512b97fa26ac5af8db7158a2cac8958fa321524b1c757833721ad4c2e76d86dd1c494cc66db9331128636dc9fe86e31f024c2a998d093212e3e8c9988e2b19094c2e885819f0b324c2a7c0c54516560c647c0530b935614f498551c79e0a18c47288f22a61736e4371894326154ff66548dc31b721b8c3a393fca05b31c47828631205a471c9348da718a61b2c7778db1278a318c65a8edb1b25314e6298ca09b4f34c46ec8f050c62389c9cc8eef1b4e3b649e2cc1d2789314e6388c529d171b2c7774c539a62471c8168c531a6240b474591c7205a1b8c93491751bf63c143188db31db6364a745ce271ddd314e6308e2718a63bba6d9cdb31d164a3c003819f0ed240248c68dcd1882366a8bacdb31db14ff634b93fc9db33764782863127323b6476d8d929db34a3c3298769231949a678286311ca23382713c4870a0e4bba629cdb3263a0d8c371800f15f634d4629502d98e234c478286311ca23b4c8e38b79205a37ec7138dfb18b634c49348eef186e3a7c1958b269c4f389c767502d9a623c14318902d1ca23b4c8e38b7918b636346338ed91b5e316c65a8d311dda363463392691dde2a7c65093af1e7245840d78c9312f61dec7d18f7f22ea393c60b88cd18413b667678c1d1db23bbc65093af21ce429c8b08d631f2a32ac351934d2371440e60e8d8d0e2214a4649877b077e3a7c7258f3322053b6660e8daf18b632d477687110a5232849d78f3922c206bc64982e5077e3a7c7259103a206125400b8ed923123dc2816d1c716f231c41088d311e0a18c46d98c5b196a3b6c8168db318b632d47c3502d9dde49a47128e27a6f2389c98e4efd9dfa40b25c7cefd171d2f1e77e8bc724993b3e58a8ece9d873b0c77e8e4ca5934b2477e93d4a7334e649644f6b9dfa3daa85fd023217d354e77e8d52a85b3bf4a168ec2a0c7418c96451eda04647b28b0cb1722c139f658a8e7c9e0b3bf478250a9962a408c8544f239e464b22777cefd1ddd4bbe8118b1525dd3a367468ec2a3872c548e14ce199c24b22855d023162a42aa934cb152046180436e92eea31325848c44b799dfa4b2478286311ca23c8a6e0d16d22cd371669e8ec0a83b45340074f87928636346d98c67186e1b8c54f877b1f463dfc8ba88cd001e30847c38c17195650746548a9f1b6a442c0d78e4ea83b1dec61b81af128648b479c8e1b1e8e3bb28e3cefd158a471ca0e8c711bf6121c6e24d1d9dfa4b2478286311a39371677781691d7549066e292409f4b40247d28dc11b8643942f0914ca83b471c6fd941d18b636bc7438fa318e24d52799c7151e65471e77e92c91e0a18c48e38b7924d239446704b799dfa4b2478286311a3a3bf48e38f050c622de48e38c71184d2de676d8d92a4d33bf45628f050c62121c77792691dfa2b142438eef0c7631845bc81f31c7e31c49648dd91a46194c9cc5269a1263c5c9344d1d9ca23382613cefd25922b146ec8f050c62121c6d88eef2732194c8c68653001e3a54613840b15f634743b4800f1f822eec8a64c2799422ed46528c6302d2309c3f2914c9777216c03d904297432e845dd90ba987b49347124ca19dda4a328e3d41d18e24d548e38bb51b9a36bc62d8fa3192645329aac00f26a9471e6d78c5b18ce471c9148ca11d81471e6c68ca504223a1c3bd8e9f239a437c19591c6a83b3bf49648f050c62394479153499b5e328258acefd1629408e8118efd9dfa2c5e21592c9162e4d24a0e8c3d0c6239445a68f22a83b2c5ca0e8edf1af649249648d7b162e50747918e510c623c147b48f1526da05a46528ead158a0c647e9833d01b63ba4613906f1e42318c5389275196635f497f8dc91e993f4e6e68d0aa493444c890924906563f4c7f24d7ba59235ec58b941d1dbe3c8c78a936d1cea3ab493d92491fca3f4c19589711dd23b9471d8f651eea3c848bb8c65263a0d8c9be8d0b182a36ac6105177a592507458b8f211af63b7c93d92491fca3f4c74a909306563d947919177182649d27e9d2c9283a3da49b68169194a39d47568fd3162e309c8378c6314e2) (ReplayFast.packedGroup 6 0x346c8cb8e149b5b3c143188e511b5a33826afcb4f16c617646af4dad9e0a40b45d39181220249347028d6b173a467c9d48ac5167e4f9c2438eef0c6237745be927715263a3470a8dad1b9a2c8c6fd8bb921821b8c6a8870b1e7a23341bd8f45229e342c6088f98a7533c143188e5119c2328478286312202493470291811ad62e747288ed316e2418c9d49181158a3b0c8c09101173a3c148168ba7158a35ac9268e051c12467c6f28b9d1ad637fc5e04ec3890e3bba9d4d20b04f24dd49d4928ca20340b4a16524da4d234c478286311ca23b4c8c0902d249a2d2c7d48b9d1ad644047618b5f1ea237ec7458363261d3d4668d8f5125dd2d7e8808ca09d874604698902d1d8636ac5af51019a623c143188e511da640b49268b4b1f5246045d391011b7238d45af51019a623c148c0902d249a2d2c7d48b9d1ad644046988f050c6239447699181205a49345a58fa9174e36e49f58e2706c61b8c6f28db91ad64ff4760852927da37ec9b2900b25e22e8c86353ed9bca2e745be8b3f1ad64fb470a8d3d16461984862812315262e845e04e279c4e3bba880d2ef1a3608e46e685071cb636e477793fd0a523b047778dfb22021d14806900b265a2e8c8634e359c6a0d8c8e18b209c6b389c7774b219b722e746b58f050c62346c9d792ef164245849f38e351fbd2d7e6988e5b27d608e497753eb9cb62d7c9f551c39bf60d8c98750c59cce4dd49468bb3218a470c8998d6317ba402470d939b0b31493678286311ca233849269181158a4f8c2438eef0c7630d49269181158a4f8c2438eef167e48545ce8f05205a2e9c9f38631273237ec3718db90c762fd45f98f6f2126425c86e8f4522aa067c6859009181e368c8175399958a121c77786e31b7237649cc93af1c6a1c2c8b08d89205d30d67a88dfb18ca30d49038e9521253d462438eef275e3d448b08d7f1e1e3e529f1d181158a121c9269181242a3c145628dd90c623bbc6ff8c65251a2ecc97b936527321c2c9f19375241e2cbc96390aa97832df459f9365218e38545e08a93217549369268d1ca5e3121c9968eef27fa3b02926d181242a2b149268ac5230248545ce8f05205a2e9c59f863125e2121c9f38eef0dc606145928cf11e794bc68c08ac5090e3c1431892f1242a46045be902d174e2b14946920f26ea0cdc5d98dff1b7235ac6ec8eef26ca06149f693992386364c591870b21823b6c8268d6320fa0dec58f9008a49b48a477684871e723bbc0c287e519e23c143188e511da62b146528d93249a4b1c8b38885244623348264cf19e0a18c429e8cf0964b121c77786e31b7223340cf837b22aa38d46fd8fa49c6b0dec8aa819f1c6a121c77786e3177e2c945ce8d6b1bb238549cc8a932466399c9168b172276421c8e292371ac63d3c7b14b5f96be0cbc70c50c797664bdc86352f1a42a4bc490a9181173a35ac8cf8ddd1e0a18c48318b711ca23b4c5628efd205a2e9c59f8d2d242a46045ce8d6b233e37747828631158a49dc7468bbb090e3bba696cd2d090e2efc9f38eef23da1b8c0c28bbb1d1a17645a78d0d215639ec7aa8bcf20fe389429e89cd1e7a3ce41f78dc122d60dea696cf050c622e746b5919f158a34b46dc8ddd030a4ff45dd8ec11d1a17640b483ef17464d6a696c4871ddd4bc668e8f050c6246045ce8d6b233e2b1459f8b7d205a2e9c93b8e091d1a48445e092f1217645845498e151b9a0f646fd8dab1dde05a46964b4f969e2d9c8638d7f21992e8e69692f122c12eee3858dad0dc606149fe8f3d033e0dec8a78bbb22154856816942ca30340b48c0921516f22e8c7828b4b1f5238149c08db718ba22e472580a319bd4e067768f7f24d12e8e6988f05205a48545a58fa92302381472d8f050c623944769926917464e048d18d6125aa2e0c905820125d13dfe782863118ba49dc7468da91172392c6498f389c973e8c7258f7f119a005c6a05215a30238148168f050c622fcc5fa92151ca250b45958c5d04ea338493b8e8d1b52069c8c3877b1c96437400b84e11cb12cae8168b2b285a3c143188e511d2248a45628e0519c22e6493b8e8d1b6a069c3859363077e391c66692dd1c2e26dc091916723424b1c2a48bc71c4933366648ccd20854d8e62f936ea6f328bc4db92dc965750b47028f050c62394467092771d1a069c59593790ef52cae62f936ea6f31f1442290e4a42b3c143188e511e4546065bc9181242a084462e93791d3e0cac61a52159dda340c5bc8c5d242a3a7c1958c34a42b4de45bc4d419a824854847518196f246047768d031e0a18c4728902d16562de49348e939da634c47498da91d8546065958b79230249a272dcd311e0a18c47128edb1cb64d8a8c0cdb71a623c148168b4b1f5218c48c089431dde3b3c7288ed2a30336dc6988f0516963ea43188e511da63b0c7678eef23023f5c2fe8b26a303317c593832b0bfa3a7c8858569230143de6988f050c622cfc59d90f726953a4e6988f0516963ea47698ecf1dde317c593832b1d3e30da5c1cb3b173240fc9058fcf089e2e0c9774ecf9d9e0a643008b3b207e4bbc9f5cfcf24153b0e7828b4b1f5218c47678e8d1d864fac9054b2b96563c143188e93183a2b149858db718ba09d47368eef1c7a2ed48e390571d0e324c6fd914d275e3d4485391611ac6386c6558fcca38f36dc8e389d91e71)) (q (ReplayFast.packedGroup 6 0x37348168dd91c863f749644c01a05a2b146c38db9066e45546009218a2ab3634466819f06f645547d28b1f16f1405e8168dd91b0e3b3480b92c896f3121c7775219a05a37646c38ecd243222149644b9d9b1a2e74a164d6b9b1a35aca164dd99bb236368168d8d21b62c145bc927f183e361c6158c5d11724fc48d74c2ba05a30ac616942d1b1a44e4934920b1ada31345bc8db512962d545cc927f0ef2344c7b591711676132c9ff813f207e3bbc8d09413233a356c6ac8d6f15ee08042e58e0524824c126c6cf050c6236347288f229fbb40b46c38fdd1899363681689ab1b6a361c6c68c5f1c1e067c3bd936f181a33e2905cb5d1e0a4f449055171985a50b46898f6b05322cec81f91711d9e3c149e84f6b98563dac73e8631255e4202626d02d1b0e3132a16d02d285a49fc86d8d53160a361c60f91af224231846e693f0a24344845c79080a24330b4615942d1a2644848f892ef065e4482977c23925dd50b6890942d158a423c8168f3122c236c40c291ff158a32848168c1f0dc6405c76388cd06f618fc1b38f45163e4072650cca11d7e4ebc6fd8c71230132869ba8e651941423e2438eeea24340b46158c2d2242423ca168c5b1b5e32a446e902d1b1a383c3bd8b30995340b46548eef18b636349d38e0f04224f7a847cf050c6239447915121a1b64484847877b16f2354c6d78c5b16fe363c6e68c929aa740b46a993da995340b46dd8daf18b6363460f8ca91c561dec8e68f3321be26bc9dd4ca9995236bc62d8d3d283a3b0479c8bb51fca34e279ccc5b1e72442c4a193df8ef64f7a9d3cd3d1e724e9c9a48ec09e733bb479c4d8fa05a36ec60f8c5b1b1e427a654d02d1b76307c6c68c5b195200b49ef877b239a437a5aecb5d205930ae615902c9b7736ec8164c2d985a40b6934902d24c248bc5ce8d711a624a349778d1b0636349497b8b71004a431a97bd2f7245d4a369349261245e2e748168d711d7e4a3497b93a316e148be9308d311e0a48bc5a58fa917fa4bbc72a9261205a36c41b193c51e522e9c00b831b275e34d47ef91609cab141c7774bfda4c22ff42438eee97fb49848168ebf174e2ff42518c611caa4c7462b9376a45f48bc72d92611a6208e419792eea45f2b14930902d1d7e121ca168eef02d24a349178ebb17fb1f944768bfca4c340b493091bd187a36346ef8c5d183a381426a93a31b82340c79c8ca51d3e4e9c8918eef1b2a1c446494c1d983a377c61e92611efe49a260ecc3d237a40b49308c1d1c0a4e8c9538f38983b30f46ef92611e0a18c460e8ef11ca233826efcc3d237a40b49308ddf1e0a18c498d8e0527463ce468192a724d2394474952a7a54e4e9c777531ba4c24c6c61e91bd24c240b47018f050c624e9c7778d111ca233845e18db51fe9344668891bd205a2b147588dfb187a4e9c6e68eef18be4984782863124ee3a347288da91da64ec4963918f1b814c6e98d8e5a987b3c143188e511e4546f68de9260a74700940d693a2a37b46f49344d119e0a18c47288ce0a58f40b49638d1118793dfe8168b991ade3c143188b711ca23b4c9058d791efd3bc613a8c5d1e0a18c493b8e8d1b52069c778918709c236f28ded02d173235bc8de902d1a4a00949d1928ca37b2dc497b4e9f913a32943bd8e9f065646f49b09071191a442a98dd02d1e0a18c498d8e511da54bde81692f717664a346bc90aaa4c349a49308b79285a40b46338c5b1b5e4e9c7778d9d21ee1c4460e92c31736324c881928f0ef52e6e9178f38a1ef36746d7902d1a623c1431890f71fca2ed472d8b9b139a36147288ed324163f3c9c985f325dd4e4e6119392976b4e9c7778c5b18ce36345628eb11cca37ec8b093df05ca1dec8e68bb5241a4eea5dacbb52215367662d902d274e3bbc6ce8e9f06562c9a7f2cab1245e37029d1d3a31fc949869309268974f48bc94652619e0a4984a168f050c6239447918ba71b5e316c78286311ca23b4c9aa8fa327be47f462d9410a3fb3bbc8fe86dd158947f64d58c9323fa069c6068c0923ce319c8168e03229a32a4644914b183a105c70c8f671dae1d8c8dd90a50ed22bec1d888cf20ca473c69a9115282e401a930cb4b16f23ea49308ec1206648bc8b65261a066319c6d78c5b1b1a4984582819f167222e46a08b7f183a363a59ccd311cb62ce40168f050c623944769903318b6396c87b8ca9156231e48b389cd1b0a30dc905877b0f7a4b846e54b3996723bba930cc67205a4a3c9308ca721ca2f6c9ba8f47218d372e6e59160a06734c48198eef1672396c6d78c5b263a22e40078afb1c7e3c5c69a8d409673180436e92eea067172c8195103835e440a653cca71b8e2ce263ccc791a792e9e9a48ba6a30305a475d4ba79d8248bc8b654119b5e50449aa502d9e0a18c48168ba72302493470291011ad62e748318b711ca23b4c9d48b7d158a36b49149213167e4f9c8f6918127523c148168ba7249a3814880863120c635ac5ce919f1ca23b4c5be8ac5090e3bbc6d68eed1e720c6459f93e71d2249dc7048a931d1a385c70a8dab0e1601ec6658cc9199a37ec88c90a0a3db47b4855937904f2459a5becd6b173a467c5b88b7d2416444c5b28b6316ce2efc6b58b9d233e2df493b8e0927ce2a4c70a8bb92182432458a9030a19347a48644bbf977e4f9c85f91ed22b22d3c6af85d91772) (ReplayFast.packedGroup 3 0x49a47828d6b1ed637347944f059e0a482a7b5cf6b185935ae6b593ff28593ca6794902d160930b67828c2d1a2540b678290db20593c1678286311ca23384a168b9d1c0a370490793a31dda37348168c011b72361c60f8ac5202e4f940cf915522c2472c6f98df524864dd25cecb9d1ad650b46dd902d16ba329460f8f050c623944769927716e23a346c68dd118ca4fe400b8ea91a6a367c7ac8ecc9b1b2d746b58b9d285a363478286311ca23b4c5b891f91b2537067028dc1173a35aca168d8d158a3c143188e0523de0e3c73384d50b8e3a346ee92111776121c7774dc19b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040050200000000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040050200000000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  exact peel_all [9,34,58,66,77,102,106,153,160,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
