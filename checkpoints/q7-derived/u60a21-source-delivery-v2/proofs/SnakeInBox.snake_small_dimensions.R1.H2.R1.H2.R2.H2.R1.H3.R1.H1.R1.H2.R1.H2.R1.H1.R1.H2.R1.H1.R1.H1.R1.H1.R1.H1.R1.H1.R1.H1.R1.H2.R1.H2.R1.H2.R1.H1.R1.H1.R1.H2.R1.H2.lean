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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4374811)) (leaf 35737416605737)) (.fork (leaf 44535523156041) (leaf 4276563))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4563499)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53286355050)) (leaf 45501833335)) (.fork (leaf 55528894341157) (leaf 53401953))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 132506252353737)) (leaf 4456945)) (.fork (leaf 4555177) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 841863304062557166928214507588)) (leaf 4587977)) (.fork (leaf 4276601) (leaf 4235779))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4366867)) (leaf 599)) (.fork (leaf 58399683) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 92919001325703)) (leaf 58384685)) (.fork (leaf 4456839) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 122) (leaf 7129)) (leaf 57269049)) (.fork (leaf 123710025162959) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 55974555)) (leaf 457066963705)) (.fork (leaf 1267728283084220674326203465856) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 97318389293101)) (leaf 42336097181701)) (.fork (leaf 52212482138) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 46574649350)) (leaf 4530727)) (.fork (leaf 4243795) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53926305) (leaf 1228113899115955198962762645616)) (leaf 4522465)) (.fork (leaf 101716973658265) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 136904835670185)) (leaf 70926889607285)) (.fork (leaf 851768033450251791294590943256) (leaf 4276579))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 53332555702301)) (leaf 69823350956087)) (.fork (leaf 99517816021045) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 53331750395921)) (leaf 469282267927)) (.fork (leaf 53332690018391) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4325685) (leaf 112705378295877)) (leaf 85221614641283)) (.fork (leaf 54532587) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 127004935774343)) (leaf 135805189939383)) (.fork (leaf 17043571204103) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 55040553)) (leaf 653673446877058986333161201670)) (.fork (leaf 448207512287) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 97318390276241)) (leaf 4587989)) (.fork (leaf 4440475) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 476933612333) (leaf 70927023824991)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4276533) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4374837)) (leaf 137997233119347)) (.fork (leaf 42334217707533) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 54696447) (leaf 643)) (leaf 70926889394241)) (.fork (leaf 132506789388457) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 16084304263614980227)) (leaf 454248047345)) (.fork (leaf 56187573) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4391269) (leaf 33538661785629)) (leaf 56351433)) (.fork (leaf 1129071441495703231432567619656) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 466060649233)) (leaf 57645927)) (.fork (leaf 56548065) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 112707257475149)) (leaf 841863303177095435342177665044)) (.fork (leaf 141303956250817) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440571)) (leaf 45631544647683)) (.fork (leaf 4522451) (leaf 44025258081))) (.fork (.fork (.fork (leaf 48453926946) (leaf 87421711769627)) (leaf 4268551)) (.fork (leaf 4424149) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4489633)) (leaf 965653078595662189055595044870)) (.fork (leaf 4489679) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 29139004465157)) (leaf 34637770743823)) (.fork (leaf 48856629288) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4571575)) (leaf 114912858317001)) (.fork (leaf 128106594902153) (leaf 463107498759))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 140204577906811)) (leaf 1168690358751333830316596461656)) (.fork (leaf 767577834835439090877182820374) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 985452865374135659451705769998)) (leaf 5014110)) (.fork (leaf 69827243728991) (leaf 4571563))) (.fork (.fork (.fork (leaf 4227425) (leaf 4522395)) (leaf 53942691)) (.fork (leaf 120406926319643) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 140202833862863)) (leaf 53331750412361)) (.fork (leaf 68725718556701) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 56367819) (leaf 58384705)) (leaf 106114751766697)) (.fork (leaf 47830836371463) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4588003)) (leaf 4391267)) (.fork (leaf 4243837) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 58039191)) (leaf 112707257376845)) (.fork (leaf 747768376060085868192602570766) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 469148033815)) (leaf 4358525)) (.fork (leaf 141304358969569) (leaf 466194883345))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 136904835899561)) (leaf 119311441764553)) (.fork (leaf 4243763) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 57809787)) (leaf 4506061)) (.fork (leaf 703197093815532109814848192524) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 121510330736797)) (leaf 4456953)) (.fork (leaf 121509793800269) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4325753)) (leaf 136904298930377)) (.fork (leaf 44) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 653673446877058986333161201668) (leaf 119311441666201)) (leaf 58384669)) (.fork (leaf 4391247) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 35738356146207)) (leaf 4342025)) (.fork (leaf 461496689413) (leaf 4374825))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4506057)) (leaf 4456865)) (.fork (leaf 1223161534422098876556561989742) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 70927023808609)) (leaf 4473241)) (.fork (leaf 53823291506) (leaf 4276531))) (.fork (.fork (.fork (leaf 4407791) (leaf 55531042086981)) (leaf 40134926016521)) (.fork (leaf 55401045) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 85214097530899)) (leaf 141304358985975)) (.fork (leaf 4424177) (leaf 5021748))) (.fork (.fork (.fork (leaf 4506029) (leaf 1049843277800703140339202981928)) (leaf 52231030431771)) (.fork (leaf 4588027) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 107212249784323)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48051224604) (leaf 133))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 110512261243017)) (leaf 14844816416771)) (.fork (leaf 4432411) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 35736342749209)) (leaf 98)) (.fork (leaf 92918464454791) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 138005287166179)) (leaf 26939175854089)) (.fork (leaf 53959077) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 673482905652448238364382052364)) (leaf 436126442177)) (.fork (leaf 1143928535577249675705230868558) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4538769) (leaf 585)) (leaf 15976151900248694787)) (.fork (leaf 4309265) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4473337)) (leaf 569)) (.fork (leaf 792339658304644129070137147440) (leaf 4210983))) (.fork (.fork (.fork (leaf 470893077275) (leaf 141304358904033)) (leaf 4555235)) (.fork (leaf 4538777) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4555237)) (leaf 4260161)) (.fork (leaf 99516339658901) (leaf 4260175))) (.fork (.fork (.fork (leaf 4374827) (leaf 4407695)) (leaf 41877512257)) (.fork (leaf 131407143526567) (leaf 70925010329689))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1257824460501553204927940493436)) (leaf 57088803)) (.fork (leaf 4391295) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374849)) (leaf 455590388467)) (.fork (leaf 4497955) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 139104664461493)) (leaf 66526426882133)) (.fork (leaf 22541129293829) (leaf 4456929))) (.fork (.fork (leaf 136901614280873) (leaf 57731139264581)) (.fork (leaf 35736342732817) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140200686117023)) (leaf 44533509398537)) (.fork (leaf 846815668756404478286534066198) (leaf 58384727))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 4407755)) (leaf 653)) (.fork (leaf 4374813) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1084509830141125496230477217846)) (leaf 87420906365063)) (.fork (leaf 106113677861009) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 836910939368709853920291733522)) (leaf 470758843163)) (.fork (leaf 140204713140347) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 124807791796355)) (leaf 464718308107)) (.fork (leaf 1252872095844639916863203786938) (leaf 55777923))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 69823216607263)) (leaf 91819355463811)) (.fork (leaf 53332287348809) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 130306155323469)) (leaf 4522491)) (.fork (leaf 53330676293663) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 70926889590881)) (leaf 141304224751809)) (.fork (leaf 68727329169461) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 43891023967)) (leaf 53778831)) (.fork (leaf 123709622493337) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4440501)) (leaf 95111044505643)) (.fork (leaf 110511187435657) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4227369)) (leaf 40134925950983)) (.fork (leaf 1049843277800734667185862017064) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141303419248833)) (leaf 54680061)) (.fork (leaf 665) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 44531361898505)) (leaf 98416693764227)) (.fork (leaf 62125695672361) (leaf 4358465))) (.fork (.fork (.fork (leaf 4588005) (leaf 99509896421429)) (leaf 53331750412365)) (.fork (leaf 101716972740661) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 53332287348821)) (leaf 4342043)) (.fork (leaf 127007083520135) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4276581)) (leaf 136905641074869)) (.fork (leaf 4227373) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 7147429601283)) (leaf 58186665)) (.fork (leaf 31339772813353) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4325715)) (leaf 99513654485013)) (.fork (leaf 137997098901619) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4374835)) (leaf 127008023060679)) (.fork (leaf 99515801968661) (leaf 56498907))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 118207768879239)) (leaf 87421577486363)) (.fork (leaf 91818818592899) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 109411541508227)) (leaf 1247920940039705215139034103928)) (.fork (leaf 623) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4440525)) (leaf 132506789159081)) (.fork (leaf 655) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4424089)) (leaf 4210999)) (.fork (leaf 113809185431687) (leaf 451160662759))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 473711993635)) (leaf 476799378221)) (.fork (leaf 86322065793051) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 133605898084451)) (leaf 4407731)) (.fork (leaf 876496006111077417330701516834) (leaf 4342113))) (.fork (.fork (.fork (leaf 53598585) (leaf 57219891)) (leaf 4325755)) (.fork (leaf 18143888236565) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 114912724066501)) (leaf 133605897429091)) (.fork (leaf 117111747322053) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4260113)) (leaf 55433817)) (.fork (leaf 52883652708) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 76424849481731)) (leaf 35736342749201)) (.fork (leaf 58203051) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4309347)) (leaf 69827243728959)) (.fork (leaf 55073325) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 85221748859011)) (leaf 127005875314855)) (.fork (leaf 88521223381137) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4555257)) (leaf 4489627)) (.fork (leaf 4571527) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 931005867666333557035696324664)) (leaf 4407759)) (.fork (leaf 135805190037703) (leaf 4538835))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4325653)) (leaf 134705544077493)) (.fork (leaf 4522431) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 123705863954585)) (leaf 58006419)) (.fork (leaf 4530727) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 54352341) (leaf 34637770743847)) (leaf 136903762026697)) (.fork (leaf 4473315) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 55237185)) (leaf 4210987)) (.fork (leaf 4473317) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4563499) (leaf 4260167)) (leaf 53332287332425)) (.fork (leaf 85214097530891) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 62126769446957)) (leaf 131407277777123)) (.fork (leaf 4407767) (leaf 4243813))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 871577492225609516479219892256)) (leaf 812149115899509319876720771140)) (.fork (leaf 80823433846787) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 762606125262424593148619816980)) (leaf 138005018599603)) (.fork (leaf 130307497500845) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53025075)) (leaf 250)) (.fork (leaf 1228113899115946189564484649072) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58384671)) (leaf 4325661)) (.fork (leaf 140204578660475) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1129071441495734758279226654792)) (leaf 4407803)) (.fork (leaf 473846227747) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 727958917284696616160911966214)) (leaf 53332690001951)) (.fork (leaf 70927023349823) (leaf 4506023))) (.fork (.fork (.fork (leaf 42145980485) (leaf 120406926254107)) (leaf 74225826193411)) (.fork (leaf 56908557) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 136904835915945)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 25840603750407) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4456959) (leaf 4456849)) (leaf 68725718491165)) (.fork (leaf 4522421) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 16084238292916330507)) (leaf 54494462076)) (.fork (leaf 22541129293831) (leaf 4473223))) (.fork (.fork (.fork (leaf 4424189) (leaf 72018481422339)) (leaf 56892171)) (.fork (leaf 70927023825015) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4211019)) (leaf 35737953542169)) (.fork (leaf 4292907) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 4407775) (leaf 112713163448397)) (leaf 46440415236)) (.fork (leaf 85214231748619) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 66526963769429)) (leaf 140204578857083)) (.fork (leaf 53330676293661) (leaf 4473289))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57629541)) (leaf 871577492225609516479488393296)) (.fork (leaf 1030033819615609698666218127392) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 985462537371051437238592258062)) (leaf 67627683438675)) (.fork (leaf 58022805) (leaf 4456873))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 138003542139035)) (leaf 55827081)) (.fork (leaf 80814775779332) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 26)) (leaf 4497955)) (.fork (leaf 54663675) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 68726792429613)) (leaf 452368769771)) (.fork (leaf 132505178595533) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 42334217674757)) (leaf 4276521)) (.fork (leaf 53332689936415) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123709085573321)) (leaf 435857973953)) (.fork (leaf 635) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 69827243663455)) (leaf 56171187)) (.fork (leaf 457201197817) (leaf 42414448713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 54843921)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58384761) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4571571)) (leaf 85214231765019)) (.fork (leaf 53332555767837) (leaf 4260217))) (.fork (.fork (leaf 44964896879) (leaf 55024167)) (.fork (leaf 122606352326811) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522393)) (leaf 68726792233005)) (.fork (leaf 4424097) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 34636696870927)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 55630449)) (leaf 69823350956063)) (.fork (leaf 136905641205941) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4325659) (leaf 137997098901595)) (leaf 106113677910169)) (.fork (leaf 841863304062539150880236142612) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 139105067032699)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1044890912811712427400822308902) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4292893) (leaf 46173003905)) (leaf 123709890928845)) (.fork (leaf 11545476112387) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 53221707)) (leaf 130304007577645)) (.fork (leaf 53008689) (leaf 4587993))) (.fork (.fork (.fork (leaf 4571561) (leaf 1262776220732490710621275799678)) (leaf 851768033450220264447797690392)) (.fork (leaf 437603017411) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 101717107974297)) (leaf 645)) (.fork (leaf 4325683) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 125908377215173)) (leaf 55056939)) (.fork (leaf 631) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 447939044063)) (leaf 123705863954577)) (.fork (leaf 1247920940039705221736103870584) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4276569)) (leaf 4571535)) (.fork (leaf 871577492225609516479488393248) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 56154801)) (leaf 124808194449539)) (.fork (leaf 141304224751841) (leaf 47245819920))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4588033)) (leaf 4391287)) (.fork (leaf 583) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 58219437)) (leaf 752720740753933180650568089616)) (.fork (leaf 4489725) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 56924943)) (leaf 440690401997)) (.fork (leaf 72019286728707) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 478275953455)) (leaf 99517413531813)) (.fork (leaf 53332690051161) (leaf 452771472107))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 137996964618331)) (leaf 103915996995637)) (.fork (leaf 4358441) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 67626072694811)) (leaf 69827243532351)) (.fork (leaf 464852542219) (leaf 4571545))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 135805726941411)) (leaf 139104127393965)) (.fork (leaf 138003407855771) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 139103322218709)) (leaf 48934106603603)) (.fork (leaf 4571573) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4260137) (leaf 53762445)) (leaf 85218258313243)) (.fork (leaf 136901614297269) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287299657)) (leaf 629)) (.fork (leaf 45636067449) (leaf 4424081))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53975463)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 881482221023039860632889884708)) (leaf 40134925950981)) (.fork (leaf 4374801) (leaf 460288582399))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 88521357615247)) (leaf 95115071070253)) (.fork (leaf 76425118900227) (leaf 122609976631495)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4292989)) (leaf 4407743)) (.fork (leaf 70926889607261) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 56515293)) (leaf 4506085)) (.fork (leaf 69827243729007) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57990033)) (leaf 52822711)) (.fork (leaf 44535388905489) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4571583)) (leaf 4473301)) (.fork (leaf 46734143692805) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 649)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588017) (leaf 4342033))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 841863304062557166928214392852)) (leaf 4538755)) (.fork (leaf 139103053652125) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 123709085573325)) (leaf 54303183)) (.fork (leaf 53017886822) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 673) (leaf 56875785)) (leaf 926053502972486242928262037558)) (.fork (leaf 464449839883) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4489713)) (leaf 136905775440087)) (.fork (leaf 575) (leaf 470356140827))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 141304224768237)) (leaf 67626341195803)) (.fork (leaf 55530505150469) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 85222151577731)) (leaf 54876693)) (.fork (leaf 51407077454) (leaf 53746059))) (.fork (.fork (.fork (leaf 4227393) (leaf 4268551)) (leaf 4456943)) (.fork (leaf 70927023611969) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141304224686305)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 4456897))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 106115288703129)) (leaf 4243739)) (.fork (leaf 123709622493385) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 39058595863)) (leaf 827006209981051255601953816590)) (.fork (leaf 1129066605497276867736515969096) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4505991)) (leaf 1049843277800734667185996464168)) (.fork (leaf 68727597867061) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1044876405701877051850725834790)) (leaf 955748349207967563039883952259)) (.fork (leaf 4276565) (leaf 55990941))) (.fork (.fork (.fork (leaf 4571523) (leaf 51129505521691)) (leaf 72018749874179)) (.fork (leaf 141302345244833) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 443375084243)) (leaf 134702322458677)) (.fork (leaf 124802288099427) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 140203907735783)) (leaf 473980461859)) (.fork (leaf 88521223397517) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 15971647750865510403)) (leaf 461765157637)) (.fork (leaf 4473319) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 57056031) (leaf 4407779)) (leaf 4522419)) (.fork (leaf 24740152582149) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 67, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 891386950410734484999266664520)) (leaf 127008023044231)) (.fork (leaf 88521357598865) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 58384737)) (leaf 4571547)) (.fork (leaf 1158785629363652716749034520660) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4243741)) (leaf 639)) (.fork (leaf 127008828317795) (leaf 54483429))) (.fork (.fork (.fork (leaf 43756789853) (leaf 437468783299)) (leaf 125909315919971)) (.fork (leaf 1163737994057491022556762914902) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 57072417)) (leaf 4489643)) (.fork (leaf 53205321) (leaf 4440451))) (.fork (.fork (.fork (leaf 4489723) (leaf 123705863938201)) (leaf 136901614280857)) (.fork (leaf 4211023) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 2163392811492445440261135065858036871672676356)) (leaf 53330676293649)) (.fork (leaf 136905775308983) (leaf 4522489))) (.fork (.fork (.fork (leaf 55220799) (leaf 4227381)) (leaf 136904835915977)) (.fork (leaf 1104319288879598739917588643902) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1049828770395719859609753681960)) (leaf 99509627953173)) (.fork (leaf 4489697) (leaf 475322802985))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 86322064891931)) (leaf 4571537)) (.fork (leaf 57727649128457) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 454113813233)) (leaf 448073278175)) (.fork (leaf 1079557465668652625655670014100) (leaf 57826173))) (.fork (.fork (.fork (leaf 4424185) (leaf 54499815)) (leaf 110510650499207)) (.fork (leaf 455456154355) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4522453)) (leaf 70926620958785)) (.fork (leaf 132506789404841) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 125909316690019)) (leaf 25839664226311)) (.fork (leaf 4424105) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 123708011454617)) (leaf 140204578889919)) (.fork (leaf 132503030833297) (leaf 132506252353743))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 48185458718)) (.fork (leaf 114912724033613) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 2698708711537573147103288501221146424141955106)) (leaf 139100905971885)) (.fork (leaf 4440533) (leaf 172))) (.fork (.fork (.fork (leaf 460020114175) (leaf 112706183602251)) (leaf 111610833232003)) (.fork (leaf 4456905) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66524279136309)) (leaf 443509318355)) (.fork (leaf 57662313) (leaf 4243789))) (.fork (.fork (.fork (leaf 4456857) (leaf 4571559)) (leaf 40133315338247)) (.fork (leaf 4243835) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 50064736314)) (leaf 46732801122309)) (.fork (leaf 4292909) (leaf 43085619283))) (.fork (.fork (.fork (leaf 56679153) (leaf 443777786579)) (leaf 112713566560333)) (.fork (leaf 140204578824383) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 67627817787491)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 85218258296859)) (leaf 35737416605713)) (.fork (leaf 1228113899115955198964373258352) (leaf 13745036271621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 441898509007)) (leaf 29140078370853)) (.fork (leaf 107211712913411) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 455724622579) (leaf 5021876)) (leaf 4391251)) (.fork (leaf 437334549187) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 123709085556937)) (leaf 53332555767885)) (.fork (leaf 58384725) (leaf 4227433))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 99517815234611)) (leaf 4301323)) (.fork (leaf 35738356211759) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 45099130993)) (leaf 55253571)) (.fork (leaf 4210971) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 55450203) (leaf 4465183)) (leaf 140204444672231)) (.fork (leaf 4210975) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 140204578889967)) (leaf 66527500640329)) (.fork (leaf 66527500738601) (leaf 470624609051))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 49259331630)) (leaf 123705863905425)) (.fork (leaf 940910596906454227163330347068) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 70927023743041)) (leaf 4301323)) (.fork (leaf 53565813) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 475054334761) (leaf 1247920940039705221737177874552)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 119311307448473)) (leaf 43432789811215)) (.fork (leaf 64328477483107) (leaf 4227345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 633)) (leaf 463241732871)) (.fork (leaf 57039645) (leaf 119307817394313))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 52642485)) (leaf 58384717)) (.fork (leaf 767577834835412069279418597398) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384681) (leaf 69827109511223)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 461630923525)) (leaf 110512261111943)) (.fork (leaf 443643552467) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 4506083) (leaf 103916265447477)) (leaf 141304358985919)) (.fork (leaf 56531679) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 451026428647)) (leaf 68725718556749)) (.fork (leaf 7194383321030331514884) (leaf 681))) (.fork (.fork (.fork (leaf 4506097) (leaf 12644987756547)) (leaf 4596271)) (.fork (leaf 4260169) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 43435608825863)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 442032743119))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1105924)) (leaf 24740957888517)) (.fork (leaf 807196751205662006868798095366) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 846815668756377456688769843222)) (leaf 121509793849421)) (.fork (leaf 4334095) (leaf 4440517))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 47380054034)) (leaf 135805190037671)) (.fork (leaf 935920755438411884356153589818) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 30239724216359)) (leaf 58383297)) (.fork (leaf 57613155) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 4473257)) (leaf 56859399)) (.fork (leaf 434515632827) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4456951)) (leaf 53331750395977)) (.fork (leaf 55614063) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 54139323) (leaf 46734412161093)) (leaf 473443525411)) (.fork (leaf 4325697) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 22541666164743)) (leaf 4440573)) (.fork (leaf 34636696870935) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1158785629363652716749034913876)) (leaf 4227357)) (.fork (leaf 593) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 40266702889)) (leaf 132505178546321)) (.fork (leaf 453979579121) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 4555239)) (leaf 4210991)) (.fork (leaf 16079734143533146123) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4292891)) (leaf 87421443301511)) (.fork (leaf 57729796874249) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4571585) (leaf 657)) (leaf 123709622067353)) (.fork (leaf 51129237069845) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 708149458509379421723259224078)) (leaf 123705863938193)) (.fork (leaf 120407060602907) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35736342732825)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4227417) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 72019286745091)) (leaf 120407194820635)) (.fork (leaf 95115071037453) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4538779) (leaf 132507057823917)) (leaf 4309293)) (.fork (leaf 1059748007188411278803332268172) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1143928535577249675704961974350)) (leaf 139103322218701)) (.fork (leaf 444985893593) (leaf 58384695))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 464584073995)) (leaf 4440493)) (.fork (leaf 4227429) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 457335431929)) (leaf 445254361817)) (.fork (leaf 641) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 95115071037483)) (leaf 38655893521)) (.fork (leaf 615) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 132506789388489)) (leaf 136905372803303)) (.fork (leaf 67626206978075) (leaf 53002939))) (.fork (.fork (.fork (leaf 4538837) (leaf 138005018534011)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424133) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 87421577420827)) (leaf 140202833862815)) (.fork (leaf 137997233119323) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66528305913909)) (leaf 792339655980340863884071403552)) (.fork (leaf 136905372803273) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1163730740281207899548793618518)) (leaf 4440531)) (.fork (leaf 469013799703) (leaf 56711925))) (.fork (.fork (.fork (leaf 4325757) (leaf 22541666164741)) (leaf 671)) (.fork (leaf 473577759523) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 445120127705)) (leaf 822024830477183337389646970892)) (.fork (leaf 4235779) (leaf 58384765))) (.fork (.fork (.fork (leaf 40132468775) (leaf 109410601984131)) (leaf 43488321625)) (.fork (leaf 792339658304644129070137081888) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4407723)) (leaf 52229017165851)) (.fork (leaf 732911281978543932467369525284) (leaf 4522493))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 106115557138605)) (leaf 103915996749877)) (.fork (leaf 931005867408065628105368862776) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 625)) (leaf 114912724066449)) (.fork (leaf 139103322218653) (leaf 39192829977))) (.fork (.fork (.fork (leaf 58384741) (leaf 931005867666333557036501762104)) (leaf 121510062301261)) (.fork (leaf 35737953558581) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 127007486189767)) (leaf 4260193)) (.fork (leaf 647) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 737863646672391243276268879882)) (leaf 53582199)) (.fork (leaf 130) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 577)) (leaf 136905372803301)) (.fork (leaf 4522497) (leaf 58384657))) (.fork (.fork (leaf 35738356211743) (leaf 4309291)) (.fork (leaf 39033266823171) (leaf 4260145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e8a5f2cbcd147628e45198be5147228cc5eb8299160e2c2c5f185fa97cb25dc5848b0f053217ec35b80b297c72f4c35b825b17c3254c5efc57f13352f765cd8857136e28f451d806307ba228425b89770f0a0f0c5edc8c307ed2f66509823e97af2f341ac80b30e861adc2bf85fb13362c4412d8bd297ab17042c28431152600dc1d6828705d204e45a784e104152f4e4968bd313f227ec45084b700fe11ca5e9cb9b10ae03ec3c2807f114227fc25b4bb1973a270413a81910d422ea25e8cbc9179a2f4428489530afe209c0598bab1336096c03f8bb1096e28b458582989763192c28489530afe02cc4138bb097a32f345e488270a1202cc5188a37179f0a6458385fa9793192c5e6c2170fea096c4968bcb179a27ec4ff8bc8979b2f3416187130fea0c9c12d897700fe2b7425b4bcd81f611cc42b8b9b13f2228456b8ad9096e25dc30f83270e252f2e4fe8a01179326dc5cd88a1178f1e1442b4bc594ba25fa5e1c2dd075a10c25e0c4e10f152efe2128359021e1ca44dd85a501a624440768846977710945898b0d17752ef642d85c111921e2c5d94bbb93a600d42f18bb98bf628b414c4bb787ee12da5dac17908f2188c2708bb3876a2d241054bb18bf62eac588899b096e096c03f4bad924e2eb25d7c619175b1c942044bab975628b451a8299161225da5d5c5fb160e2c3c14c8a2f12ed2ea65bd8b7f174f10745578736974b2ac455a8ba3883a2de439b4ba192922e7e4718b9d93820d025cdc6990b392e661a3852c972f13ec2964b95832614b25c9c8e70a592e462eb852c971f1cc42964b8d883214b25c5c0390a592e264c5852c970f19c42964b85848a14b25c1c52d123e07025c0c52d055a07025bfc52d08ba07025bec52d108607025bdc52d038e07025bcc52d070a07025bbc52d085a1daa5bac52d016e1daa5b9c52d12b21daa5b8c52d0c9e1daa5b7c5930c0d2db6116860696d70f4c3034b6980ba181a5b3c9af0c0d2d962bb876a96c708343b54b6187721daa5afc03f0ed52d764c9876a96b719e43b54b598fda1daa5abc4cd0ed52d56368876a96a71dac41a845896a31dac14d8458969f1dac3b08458969b1dac4bd845896971dac333845896931dac3ed8458968f14b40f180dc968b14b41c980dc968714b400f80dc968314b44ee80dc967f1dac3bb837e967b1dac231837e96771dac074837e96731dac422837e966f24fc3034b3585f6181a599c7c90c0d2cc609d8606965f22443034b2d8b12181a595c3af0c0d2ca630384c305512c9e303815905512c961fe80dc9647021c06e4b219266037258fc62101b92c7636380dc96370dac06e4b198886037258bc0dd12da20f258ac0dd061220f2589c0dd095e20f2588c0dd113e20f2587c0dd0b2a20f2586c0dd045e20f2585c0dd07aa20f2584c0dd00be20f2583c0dd136220f2582c0dd0ef60dfa581c0dd08ca0dfa580c0dd01d60dfa57fc0dd10960dfa57ec6b50c0d2bee1ab860695f30dfc28380dc95ef0dfc0cf80dc95eb0dfc47a80dc95e70dfc2f080dc95e303e41bf4aef90aa0dfa576c54506fd2bae0f2837e95d30e541bf4ae780420dfa572c9df06fd2b8e362837e95c30dfc44c800095bf0dfc113800095bb0dfc1e6800095b70dfc02b800095b30dfc348800095af0dfc199800095ab124c0e04ad390fa0702568c57503812b3e10481c0959b0ecc0e04acb93220702564c67503812b1e18e81c0958b0acc0e04ac38eea0702560c46103812afe0e089f10a592af60e086d90a592aee1bb81c095730704489852c956f070414f852c956b0704228852c956707044c1852c9563070418a852c955f07043f1852c955b07043fb84589557070426e8458955307040bb8458954f07044638458954b100c1544aa381260aa2550c93d05512a7e31782a8953b17e422c4a9b852e116254cc459096a1daa54bc4590b361daa54ac23508b12a4e22c826b0ed52a460e0813d10792a3e0e0889310792a360e0858b10792a2e0e0821f10792a264e882a8950f05fc1544a85919a0aa2541c5c705512a0613282a894ff1c741544a7d88020aa253dc62b055129e616582a894ef1e3c1544a75855201cc3034a73855224843034a718c160aa2537c2a9055e181a536c2a90ee2181a535c2a901c6181a534c2a90a66181a533c2a90392181a532c2a90012181a531c2a913de181a530c2a90dae181a52fc2a90a4a181a52ec2a901aa181a52dc4270551296628c883c94af06b441e4a55920620f2529c28f1079294621f883c949f031441e4a4d879e20f2525c059107929264d5883c948f0cd441e4a45907a1c8406e4a43907a024406e4a41907a24ec06e4a3f8c5a20f251ec83d0f26037251dc83d0206037251cc83d0aa6037251bc83d073a037251ac83d004e0372519c83d138e0372518c83d069a0372517c83d10320372516c83d09fa0372515c83d09620002514c83d02920002513c83d0b320002512c1690551288e45e82a8944316dc1544a1f84a20aa250ec7090551286e1f582a89433000403d883c942f000430a883c942b0ffc0004a1381160002508c9370001283e3128000941b1a8c0004a0b86860002504c8150001281e000887506fd2816000856d06fd280e00087e506fd280600088af06fd27fe00085ab06fd27f600083e306fd27ee000807106fd27e6000891d06fd) (ReplayFast.packedGroup 6 0x11e26b8c0a91042218c39189b312de0db43648445007a0f5c2e888d708fa058c3558d709af31aac1eb8d778ba211f26bacd1f0cb935ce410851d10c6197c39183d71366174446b87d308fa058c41886ab007a35c613e83cb00ed35be5f48d6d906200f26b5c27d00ed35a61d68b9f014d359e48087c09acb174446b847d02c61aac6b0827d056a01da6b1c5170d2535864c78c570ce5357e5898be1108e0b5c30984ef06ea0f846aec7630fb9356e4a98509090e237c6acc069108e05446abc77d1aab148c2254d53945a2c4c2fd8847197a1df4243852311be3546225815100d1353e5be841d178722045ce8bc30b093406680826e9a9b31bc59b82209a972c1459f8b4516ea072a6a4c0ff1215351e5168b130bf6211c65e80ed090e35164888d438e52034c2d289ba9a831e2c28e4d3f8272220269eca2d162617ec69488469a7701e44d68d230e0934e65a682b7036215e43838d0c9a6f34c429e88469a6b2a24520889b0e0234ce114893114e134c62fe8d2f92fa08f4696c69b08162f22695c9b7114134a665e84870e5226ec2d280d3122203b4383820f0af216d4233877d06ea148c3b1844b0fba05441f08069031a174c4a382d7006a1adc2128953026a15fc5d588c3176e25dc4cd825b19e20ada693c8631041349628b81c29a471eac1834d2187be1de268fc37911153476250813699e72bec6794d1b988206f268cc1bd06e1345e5a8820a9a2b211c0e9877d106d343668689f9114211cc5e884870e5226ec2d280d3122203b44234d13957a0f9a688c52b15c60a92687ca8917fa25841144d0d9736215c07d8bd1090e1ca44dd85a501a6244407688469a17334c4bb4d098e52211c4dd80ed0b4a24440694d0795ae12da682c57f0e860a62681c26f1a0326ec2d280d3122233fe076884699b7336c4fb4cfd99460ad444b8c3f02b933be1c08cef036933ee674888a99f30a9403c86dd0f561c1267bc0ad19eb0e641bd4bcb98ce20ea5dbca03176e2f2a5d5c3590d020f0c2bf89530e861adc5d54cf38cd606d2678cadb15be2f4a677c90103b133b643c8517014533ae09887a299d30de44fb4ce78f562552672c3990819338e28b853a99c319ac3df4cdf860e33763d5820699b70de400b4bd795c22b7c4bb8a03146a2f2c25b8bd707ee2eac46186b719ae1a0266cc0430e0e0eec15b8adb15be2f4c0d8825b17de121c39489bb0b4a034c48880ed108d2f865168a2f0bf625dc35b8be099af254c2bf4cd5979a142424381b099a7266c12d4bc9836221ac0d08bc899a32d345a883b50416232407f4ccf883a0ba45ce8ccd85ba0eb2665ccbf0e6d332615b8bc1969a2d445e04cc784ea0b741d684310b0a2202662c48d1987175420e4cc1841e02a441088630e4626cc4b7851d0b822f9c23c836d088a0f5c2e8847d0d561cf409382b6997f27043504b9d973a06425cfcb9f014132f64138bc8979b02cc5e64cbb8d32236a65cc09f128532de31b82d2996b1e742404cb38216219a658c55f03f932be1d28030995b273c3584cab86aa2092654c5050335329e47985de994b09fc39f4ca3884602c2650c9510c8d327e17787ba993b126c0964c9b877a011264cc9970cf9325e19187f0992b134c0b64c93917e16e2648c2550e19323e1f7807c991b03d44274c8b8a82077a644c38f0035321e4ec86be990b0d8c4154c8391fe17ba640c28b0ea531fe21c80be98fb14345d64c7b834a2eb263cc8f9175931de2f28bac98eb0a0c5d64c738e962eb2638c6990e0531be5d684070c0d31b65d6809b0c0d2cde59b8bac98d7156c5d64c6983f22eb2633c3a1175931960168bac98c7272c5d64c618d5a2eb262fc353175931764118bac98b7140c5d64c5985762eb262bcbad0efe2eba62acbad08d62eba629cbad01e22eba628cbad0a7e2eba627cbad03ba2eba626cbad00322eba625cbad13ae2eba624cbad0d7a2eba623cbad06c22eba622cbad0a262eba621cbad0e5a181a620cbad0826181a61fc611175930f615c8bac98771a64255837e98731b8c5d74c37878a2eba61ac049175d30ce4cf8bae98631a145d74c2f86562eba616cbaf00660aa2544ca89175d30ae5d786b3055130a63248bae984f1ef45d74c25893a2eba611c12f175d30864438bae983f08545d74c1d877e2eba60dcbad0d822eba60ccbad06ca2eba60bc82d175d30565d785151759304e5d78755175930465d6843b175d303e5d780c1175930365d789651759302e5d78657175930265d789a71759301e5d78281055130165d787450551296e52d8bae98072ebc14a8bac9803111c5d74bff819a2eba5fec971175d2fee3ea8bae97f3254432380d697ef191428085570e4609a443181631042225c5fac42100ed2efe5df813497e71ecc15b4bdb86f213a25d0cba1173a270401b856b05ba0ba413a81910d422e925ebc35915c22b7c56d8bd70e8625dc2bf8a0317961a045ed84b697df2f245e68509104e254c059857f13362eaa5f8c8810cbe14745f38b5316a22d342c2843117e22e744e08ba116a62d4413a819117c61a841908ba5088a0ba41b6856b08f20a1c09c8bee97e30b7401b83ad050e0ba409c8a9317830ed45e0820a97df13841054be790b62d445f34bed84fe1cfc59d8b3f10bd2fae12f820a97d3216c5f3c8c904152f8e5ce89c1156e2acc13a81910d42)) (q (ReplayFast.packedGroup 6 0x11f4355827d00ee0ad45ba8d65108e081c3be89670a460c1c22589ad097615544dd826f06e137de17483ad086216144404d85856e2cec59f8bf107ae36126ffcdff03622dac054882110c61c8c4d98dfd0a3a216c46485c108f21b2401e820b0b8211e41b680cb04620624168802b146637dc19080a91042218c2e0847906da11141eb88d702c6174423e86ab04fa01dc15a88a70e7226b41838967091e37e42e0847906da11141eb85d108fa1aac13e80770152208443188d702c60ad44d687d1060616b45a78abf170937466e88d3309ee2ecc6638a0b03ee29045048a89180a156453885af04ee12b41148ca91a1e194c63f8dff0b8211e41b68a0b03ee29045048a89180a156453885af04ee12b41148ca91a1e28cc6e880a91042218c39189b31a662ecc27b82f90ca631fc7048e07064225bc66084450a3a1b242da83d717d200f42e888d7169e11f40b1888105d21aac373827d12ba01dc4ea88a7091a37ec6614e098e32216c0d8851d1bf9381e5be8b83083a0ba444085d50dce38162468db993aa25726abcd57137536be69f8a93176a0db422283d70ba211f4355827d00ee229c054882110c6235c0b182b5177a36cc5558a99196638046dd83b50f1613841058739135a1f4432e8303087a16b44458b85127225ac3724d6d815220844318723136628cc28e8d6d12de0c846dc8dae9c0721e44d68d23091d34665e48cb30e5209bc243837117a23104598827b08e60cb4450888b102210f44fb8d189aff0f5c6bf4e0181522084431836d088a0f5c46b81630ba211f4355827d00ee0ad44538c6f1bbe232c63d8879023a123c181896701ca0c1c37c8d4b1b5a1ccc0334dff856e2f9c6b64dfd946628b432f896f07ae0c842e88b1308fa17ec42386ab197a1cf424381270e5216d44dd877d1aab355425d4dfb97920ad463d88470efa148c22584bb137609bc1b88197135a0c1c4b3820719f937e663788cb18f621e26fbc5dd0f66059c5168b13162a2c5c2fd8847197a184c24383750e521d8c4dd8311097601a422585d311be148c16b83710efa2f8462085b504b6049c5e988ef102201dc13d8c6705ca229c6fac9191bc6016a6abc4bb1aae211a6f9c821084137c61b686c9088a00f41eb822511ae058a699ca89148234ca6f7cdef17ee0eea6f7c2b715b634343838bf7008537b65da8bbd1ae236cc1904deb89d61e626b9cd73015134ce2d484c11a6537a639b8de790261cba6f2caa7155600126f1c0c71bc305341c04ddf98de1c8c46b89b302c625bc6b08c7b0d9215cc01e843d11960b8c43c4d838c8a14042ab80990d2a0c2c28e883112de00f44d9872304d2218c08381631042092c6b084211b05377622283d69bb730fc63e8097063626546eccca11a9534066808bc89baf0de432e4db3956a2df45c0841d0e6e36cc4404bb38fa6242c5498bb3156a374c28e896f06422df45c0841d0e6e220440986e71bab1cbc4ae887310512ece0f5871904be03fc5d94dd3974a123435d843115262ef42c28880974b13dc20a85d510262e926c1c20700ee259c4de8d829ba32a245208aa50bda373e53882290b5e1c5c2564ba3891a10542ea88131745373667283b09a77310c69d4dcb99361bba6e4cd89174202a441088630e4626cc4b780230d92111431183d7076a174446b847d02c61aac13e807700d636ee4918dba9b632a24520858f07ca34ca663ccc705d22dec6d888809b8f331c174888116f636c62c28db10839371613e86ab08fa13ac11281629b870b5c35b4dc182c601dc275827d08fa1aaa6a7cb831a9e0ba26dfc6c90cbd36f6275847c9b77310c63e881f1a7536e6054882110c62c5458b8b4516fa2e0420e8737110232fc2ea848d0d7610c42c28bbd0a3a197c1eb88d71aca058c1d882070606259c3e68187187e025c5778c3a9b6f1eac37c4d6b8d5635aa681cd03179136d614689689b5f2d145be8b811b5e107439b8881177a36ce65f85851b631754218848d0d7536b6054882110c61c8c4d9896f06da1b24222803d07ae174446b847d02c61aac13e8dac9b5f02a441088630e4626cc3e9851d1062197c01e83d70ba2235c6b2847d02c6081c355896704fa0c1c6d6c077056a365a6d5c6e70e3136a621885849a7b2c5458b8d3c9b4f32bc20f8da5906630c40534d3d9a7a06c267fccff1221368e6c487e102aa00f403b802304fa11146bc4da198de21e2681cbcb1a060dc25e5cc411795367e054882110c6235c0b185d108fa1aac13e8077056a26b43e883070606259c4f582071aca2dd45aa4d9d87320b326cdc2d702a2366603485d29b2f229c1154d9582a2364e03488de975f323c5d74d91994a046a6c7c96f13652eb659f8b3b16722b8456f86450a02155c04c8695146614746b68d3d06420c2c4b78831136600f4391826910c6058c4108d610842081c03b8967114e360a6b6c51d0cbe0f5c2e8847d0d562cfc59d8b390152359413e8821040e01dc43189670e460c1c4d9822b0fa6229c6b64baf87e21c3c5d7813f1759363665282049b17278c6c4c2c7174305e469fcd3f050e00dc5d08bb105b9361e60e859e9b0b174423e86ab0152359413e8821040e01dc431896702aa235c1838163056a08aa6c1c3070455359605488211aca218a6c0c3d70b6a35fe2e8812708fa35f6355873c9ab335642e94d7b97aa) (ReplayFast.packedGroup 6 0xa4c11880a91042218c6d78653044a058c275847d0d5609f43e580769b5f00f4011844507ae174446b847d02c61aac13e889700ed2b2e65686af159607ea664c0a91042218c6a785c108f20db40658231199200f4364865f07ae174446b847d02c61aac13e889700ed35b63bc819507bd33266e287cb00ed374650581f7148228245448dd10ea208a42d480a91042218c39189b31466372c5518aa51766282c5208a09151208a42c782df0fae2a526e5ca0b03ee29045048a89045212b413b804b0b5e163c16f889d089a28cc4328559141a30144fd8a7109be29744bf8c9b0f6a1bba6e8cd3f1ba21ed4054882110c61c8c4d98a89148228cc0fb88650f8e194c5058a0918fe30146e58cc915262a9c5568ab517662ed42d483170452343c60b8ca9183235b45de8db3064225bc364803d16d636ba664c1f70ab2282c5048c051992298c5518db105be1f5c54a4cc99b1234fc6e887b501522084431872313662a245208a3303ee21943298a0b141231fc6fb8cc91a9e0c844b78dc709ee16a41148ca91bf637245198d4f0642371c27b81bf0ca6283463f8c051b4a2d3c44082e90b0a10c41d682dd173e2e7420e8d8b16de31bc14982311966368c4658e0116de31bc0c480a9104218cc3cc86ab09d609f40b1807718f60ad439c8e029c03092c0648e01152e369a700c6e50b02222c4b3843d091e197443c8c7b02c613ac23e86ab04fa37e403b4da596d634fc054882110c628cc6a783210416138423c836d088a0f5c46b81630ca6174423e86ab04fa01dc15a87990496202c6e384f7037e283463f8c05110216142188da5173a10747008ca11bbd369635d80a91042218c46b81630ba211f4355827d00ee0ad454b82dd075a18ec1748b751aca081c4b38307135a32bc1cf8da49b9300f401186c9088a11e41eb84e10ba2235c105847d0f32058c355824b110209f45ea807705ba0ad4278887f173a08ac20e830718f6259c1038cfc9bf734fc5198d4f064227f46fd8d89174202a441088630e4626cc4b780230d92111431183d7076a17445b687991b92092a6fdc03d1bf62d3c54a8bb511020ba44ba858504ee10c448a83ad17f20b745ce841d16de38026fdcd3f015220844318723136628cc6a7832112de14745da820b06da1384222878b07ae37ec1da4cc99ba21ed417c865318fe28cc054882110c6170423c8cc906da1c8c4d98c811b5a28cc054882110c6170423c8cc91b0a37fa6d6c32112de111428e86c907ae2f9c5f4803d0ba22d3c23e87990d56092c13e880b00ee21fc6d687d1060e0c0c4b387cd081a039416682071aca2c1465081cb194a0f043d1886f15f22d7461d89950735372e5448a411466282c5068a0913f62a942f68dcb045137e643f805a9b030ba444083ad1b5134666ec8d649bf72db4054882110c6174446b847d0f32058c355824b04fa202c6dd80769bef29045198a0d141227ec68789611b97163c25682df04ee22740258dcb09bd36165a28a330152208443185c108f233241b680cb04622f9c5f481b1056e361401e86c90cbe0f5c2e888d71aca11f43cc8163040e1aac125896704fa0c1c03b82b509e221fc1154d85908e2c4c58b8b151b0a1aac39e827d024e01dc2da88a71aa61df41b88523188209ec225815100d2174c16b8be104b62f4c172881100b6319c6e6c4411a4a24626c2cb47168a2d0c0c482d1005611f431984eb0496058c4058d850b6a049c4778077056a21fc6b08dcd0f4536164238b13168e2d0c58b8b151aa61df41b885230896054403485d305ae2f8412d8bd3014a20443d1840d06060dec5988bca99930db439189b316820c844b784450d920f5c01e88d70a86058a6ffcb47168a2d0c054882110c61c8c4d987d30a3a20c432f803d07ae174446b8d6508fa1e640b183b1040e1aac125830312ce09f4405840d060e1be403b811100ce0ad404289ac9ba302a441088630e4626cc51981f70ab2282c5048c051ba2298c5528aa31b6234cc16f8bb30fae2a526e8c9e7015220844318723136628cc0fb8559141628246028dd11a7e279c054882110c61c8c4d98a89148228cc0fb87c705f2194c6408a0b141231fc60289fb13f229744bf844d053a17fc16f841704ee163c4ed86010cc214d41148d0f195217b46ff8a93154e2ab455a8bb5182e0db460c8d6d177a36cc0d88321088a0f5c2e888d708fa058c355827d00ee332469f82b515262ed41b68a33177a36cc190844507ae174423e86ab0e7a37f4364803d024e16d44538d8509c21e2c1da8b6d17922a4c1da8c7d1a7600a41b88d5704dd36165e48a2d0416211c3be8523089612ec4dd872904de121c1b88bd1197a065c23985fb135a22843e8881105ca133c181878308e137fe51989fd17f22aec6ff8d4f1b0a28cc6a78321152a06c44fc8da31bee362469f80a91042218c39189b312de008c364844508f20f5c27085d111ae082c23e81630d56220439e827d17aa049c03b82dd0b6a2e746fd841c9bef2dac01e8d8b1a7e368c149823103120b440158df708f21384105888117aa0b745ce841d18de232c4238d19137612ec22585230efa16d4093873d11de1aac03b847d0e7213ac0b18c7b056a380a6fbc36d1bee11146c04df786da11141eb85d108fa1aac13e8077114e380420e8b9d05ba37dc5e480a91042218c46b81630ba2))) (q (q (ReplayFast.packedGroup 6 0x1c1c6868121045619744b480c7187e10f4146890110e2200c1c0809715da2c7c41d8b2d06b9371e6e38543007937266d68dcb12c237246e581b11a7e31fc32987c71ba236b4654896115262ed45568aab154e2a645198d3d06422a245058c051a6e355c1f489e719b21ed432285010aae026434a830b178234fc4b08ca915261f1c17c865318fe360c4238d39076a1e2c270820b16a20adc2bc87071a1a2b5c56c8da2978300f4364883112de374c4d983170e46305c431810718322084125842100ee0ad42788bc1056e15e43838d0d15b2048411587d1060e25a461f830312ce0a340728207100637d26e4c163036234fc5198dd11a7a0c845498bb506da11141eb88d710c620845568aa715121f1c17c8653141631fc6028d371aae356c1f489e706e233643da8c410c8a108428080770aae041c134824b136613c44b78bb30a3a1b2418b8bc1007a305c15b8c190af21c1c6868dc9024213846e6820a9b4b2a942f68dca9ae316144404de99bd221ca668ca9319a12f0669f8a931781360e69b83e919b228cc69e8321175a360a69cca2d1a722b5c56c8d29111a17ea6e3ca93146634f41908bbd1b8e14744f3896f0f6a26cc0d88d371ae20fa40b18da519b135c65198d3d064234dc6b883e9007a380c66c4dad83ee15645058a09180a36b45318aa31b620b7c3eb8a949b5b06c46c48d3f1b5a2a5c6e58961195228cc6e88d3d06421f1c17c8653190231fc69b8d5707d2279c66c87b50c8a14042ab8cc91c1234dc1f48cd91ba2355c4f387b51b9634f43298c8118fe33ac6e88ca91a7a083c2da87c705f231fc4fe8da7056e15e47004ceb82c633ac15b85790e0e343456c8ad7145a211c694888d0bf5382601e8023088a0f5c7048d3d041e16d451689fd13f2369c15b85790e0e34346808ad715b20dc46338c3f1986377c42382071a52259c2fd8187099e025a661cc3f18ce2b6456b8a2d05d2330c16e8b9d083a31ec4238d290bf6133c04b88d5030e0c0c4b3878301ca27ac1038b55063620446508bf90395330e1d684310b0a2202704c16304d2235c4d98863020e25bc410824b0d92108423c807709c213c41058b5110fe0adc2bc87071a1a34041b88c4118ce37325ebc95d13aa0ba26adc20f0b6a119c1ba87630fba0f842778d011ab60b5c383857f0af20adc6788cd317ad37d66b08097132a072a664ca331ba234f41908d3707d2336432285010aae026434a830b1aae279c3da8dcb12c232a417c865318fe17046648479056e15e43838d0d1a020dc46208c671bea374463f86531b9632a44b08d3707d2336466482b70af21c1c6868ad915ae368a6fac03d10621b245f4896f102226cc3918863020e20841258421014a01dc27881971be937360cb805b10223732582c00309421b6a6d6cdcb12c232a46e887c705f2194c63f8dad036238042bc82b715be2b846d14dad807a06c469f8a331a7a0c846408d371aae0fa44f38cd90f6a191428085571b5a058c13489b312de2ed43644d839b06361615b8dff8af21c1a6b8cd3707d233645198d3d0642332415b85790e0e35c46c14dad9a6e0fa466c8a331a7a0c8410785b5145a27f44fc8e031b4e0adc2bc87071a1a340456b8ad906e231046338c3f1b5a0b745ce8bb1083a31bc63d88471a5217ec267809711aa061c18189670f0610d407289eb124a081c62c815d0636302403a8ca101762d540e584f517f136b661f8ad915ae28b44238d290bf6133c04b818712ce081c6ef82e9075a10c42c2888097f3106c2384ddf96e22dd418d4da794822b7c5708b39167e33c44bb8d6104b60ec4103899b0606259c2bf875d030e356c1b88c3f18ce025c58f8b189c071914280855701321a5418588310b822f9c23c878b056e1b241da857912de2db403a8c7d0e0e26cc680872306e2218c08388210496108403b84f1005234ea675c6450a0228b456f8ae116722cec59e8bf107ae235c43181071042092c210880b00ee08ac3e88847060634a42068ceb0bf5355e10785b51ae61c1c2bc82b719e2096c5f784871aae1ca2700c7071a1a2b5c56c8a2d108e34a444685fa9b4728b4423888d1a5217ea6d2c64504d2155c2804dc988f20db422283d711ae218c4108d371a1a34041f4837119b2310463386450842140403b8557020e229c134824b136604844b7851d0f160ed45b6860f005208ac69d8969018e315c146890110060e0404b8aed123137ee6378b6f18f621e467e82e31bdb0de42b94daf9006352e25080029b0714744b789b30e46218c4108d371a1a34041f4837119b219142108c67187e140403b8107114e0ad412581211b0608ac65087d112d20c0c14680e51006352c4ca80969ae31704520878b03620ed4686807518fa2b5c56c8c3f02ba0ec4181875d111a2c626e3cd2d1146034c48881db07d233646b987070af20adc0d88cc997ce2eb26b9cd2d1146034c48880ed108d37465448a4103ee282c5068a091ba2329c6b98ca30ea208a42c7814305be105c3eb82ab0a6227cc5558c39152935ce6e88ca7015220844318723136628cc0fb88650ab2194c5058a09180a35cc5318aa5126234d46d88d3312960b7c27b8bb308fe002c55d8acb1992371c19085c108f235c26b9cd3f1ba228cc3298dcb0bda25846b98daf152637b26d7cdd11b9625842f68d8b1b12194c5198cc90642) (ReplayFast.packedGroup 6 0x36cc5578ab10e6e0ba465f8d4f875a09d416e4db39b66353a6abcbfd148228845448229195202a441088630e4626cc3e98a330a3a20c432f896f007a0f5c19082fd0ba2235c5a2816308fa1aac13e80771c1f225c6b24d3d991234f26dcc85b11921c641058b4f11020ba46dc86e69a7b28cc69e83211b4a0be43298c7f14422ff470780430af2191415b850116722cec2ab81b10132355c6ad869513ce0dc41858a7b1882319c4858dcd1c2a3834440848d174a2ea4218858517ce14746cb896f018e26cc48087230702218c410842100ee2cc46d64e0f9b4a0be43298c7f190628845fe8a89148228b43838d7313ce29ec6e68df5036234dc6ad8e0f1b9e343470083711882319c7088c931b0e38547098ab10bda360c1148847113634a4076894b0bf634bc4da81d311b2063c0898dd3099e170423c8d3707d233645198d3d064227e41bd83030f062fe439189b312de1b24446803c97f31914280810717f2092c39384709ba72cc441d4e139c262a243838d7313ce29ec5fe8a211b4a37d40d88d371c0238446498d8705f2356c1b88d0d1b9a290451989f91ba6211c0768d2f03a6063c70c81e70452163c16f86390a9e002c55d810d1a422b2443683489c331c1c0d88d0d05f2356c1b88a891ae6279c53d8bfd144236946fa8d371c0238446498d871b9a384c6e9884701da34bc0e9818f1466320c4fc88d90d2e0b7c31c854f00162aec0868d21159221b41a44e17986e27ca709c1b11a6e0fa466c8a331a7a0c8432285010aae026434a830b106236943838d7313ce29ec70a803d1b9e383c51688471a52384a70acc83144229044708d0f11b2226c2d889b49c2722342fd4e11836234dc70087791b9e383c51688471a52160c2fd4df599062a2452084b9061e252c13b889b07b237d26cbc6450a02155c04c869506161474418896f007a26cc39188631042108403b87cb1b2d2fae5f581ea9b9f2b5c56f8dce9c1f2b645708dcf9b0a3432691cd2312a92f1624684150baa204c5d34e0d91022d4c5a881eb0d7610c42c28e0c9a6b320c5108bfd1512290460289fb1a6a2f1422682df0d2e163c6fa4d3599062a245208d35129626d446c81e70a92373a706ccd105d22754105895d1c171b9c12f4bf98c8a140443181071042092c210812100ed330e39181069c03083c45d824f1a1a15e456d82b69b0f361c3bc4da7977a1472675c2df00162aea704c85b0a3933260e9867b1991361e1d38d8699931edc0e94dcd99062a2452086ff0b5237d646c81e70451368e2d482289a732ce459d86ec9b072ea4218858511012f0665183829a77183c69d4dc795262ed41b6865f088a14741908db31779380e65189f29ae3145c0e74ced89a21de26b6cbe70a392e7e2e084790d9220c432f8be71aff35fc15b4dc9996a1caa67ac5d10f32092a6d4cda9110137c6423877d0a4534ce053841d173a18ea6d8c3ab00cd34ee63a86a91a75298e222836d174236041da82dd0c1e2e7420e8c79103e34ea67cc2e500b52fd62b98379016938165c08b830e6e0ba444088130dce10547024def891a1cdc69fc81308292ea627b827505ba1aec1d6848d05d210542ea88131751360623c8ba10b820ed45a58d809b97331c2e0847906da197c222851d0642216c70387189b4b2ff40fb8a4114422a246d287510452163c16f87d71b962a8c5068143082e0aac54a8de599463792698c53d1a6134be0db8d2e9a5b228c6964d899b12008a5e4c26f17912ed669f8bb49b17362c1494ba19742188a6e8cd3f09c136b62aa82a49b4b36946d68dd103ee194c5048def17ea06c26f7c1b11b5a329c5198dd11a7a0c840fb88650ab2194c5058a09180a34dc1f48cd91bde26cc4b78cf914c624c469a8db11a66252c16f84f708fe002c6638abb0b822b2c23c8df099f334fc6c48a331ba234f419086531b5a34dc1f48def136625bc66c86450a020be46ad837118ce31046ab89e70f6a33e40b18a2d03ee21946408c7f13f237dc6f8847909c2082c5a882b70af21c1c6868ad715b220444238d290bf6133c2e7803d004611141eb88d7020e092c052827b08e2246467a878297eb34fc5498bb5146634f41908a411a6e0fa466c8def136625bc5d98df10b52343a6f8c6c91be200f443187cb10422fd267cc1b11b5a329c5198dd11a7a0c840fb88650ab2194c5058a09180a34dc1f48def136625bc67c8a63126234d46d88d3312960b7c27b847f0016331c55d8acb1b9133e65d08d3f05f237446ad837118ce05041128c411aae279c3da8d37151207dc4328559141628345048c7f180a372c6fb8ca91b92331c27b8cbf131206fc6998571007a1b2423c862309c233e454b820b16a2220415b8bd50af20b745cf8707049e2e740538d0d083a30c44088b7918de2dbc63d88330e6e32bc6b6891902fa33b40e14cf998820ed45b6807518fa2cc41a88cf89b93170423c86c9044a00f26d6cda51466374469e8321151229040fb85590f8e0be43298a0b141231fc6028dad15262a9c5568dc914c624c4699822917662e940a189b3091a105c39186bb0722218c2188c17104230646b881b11a6e355c1f489e719b21ed432284210a0201dc2ab8107049609a40b18e03146634f41908d3707d2336432285010aae026434a830b121613c415a8d5b06e231045208c831b8e32b466882b70af2)) (q (ReplayFast.packedGroup 6 0x343e51688470efa148c225815100d2237c2438cbd111a17ea70aca33064234f4054882110c61c8c4d98a21148238546c185a91a1d385669b8da51982385453d8a830ef222ec6b989e69a6f365c42d8719036234f4054882110c61c8c4d987d305f228cc69b83711aaa36cc5d98d530b5216d45cf8e0511f600f26aacd551a7a02a441088630e4626cc519832105f234dc1b88dc51b06211c69e80a91042218c5fe8a210e4626cc4b78bc9137636946e68a7b11f600f468b85b50efa148c22584bb13cd37166aa8d3d015220844318723136628cc190896f0b8211e436488fb007938165208a211a1d377644b87cb02c600f446b8d891bb9345e6c486c9088a35fc23c8dd11a2d3556519832105f234dc1b88bc9137634f4054882110c61c8c4d98da51aaa288452085a91a1d35566c18cc10b6a385453d88470efa35544f34e07889612ea700c487197a17ea69bcd9710b61c640d88d3d0152208443187231366369417c865318fe28845fe8a89148228cc5168d3716262c5458b8b41168a36cc2fd88470b822f9c65e8479056e121c1b68729019626ec118818905a200ac5d985a91c0208a470380a91b66170423c836d019608c4702807704fa1aac23e85d107ae197c364803d0ea23712703ce0700ee23bc09385b50efa148c22584bb1b9a29ec4f34d379a7a02a441088630e4626cc3298a33064234dc6fb8d831b7e2ff45108d3d14660c8469b80a9151229042d482291c1a20844318a3306421f2c44b803d1b1211141eb88d70ea2058a706cbfd144228cc1908d3d1b4a0be43298c7f14822a242d4822919522cb46208dcd0ea22a1c0aa855516d60a944fb8381087a240444580c711f601345ea8d3900b600f45af8d891bba367a6dfc07704fa1aac23e85d107ae11146c488fb0079381e2e0847917ce2cb46208dfd054a0dec36e83810606259c48087cd040e031c61d8e070ea2229c6b2803d1b7e0f5a703ccf917d1381641088631b66170423c88970f9600f4364865f07ae235c3a88162976713dc5d98e05155e381a700ca21148216a46874d839766360a5eac0290c1e26b26fcc1971bf12ed65498bb49b032f546c04df7815220844318723136628cc190896f0b8211e436488fb007937f60cb8be89a6f34f4054882110c61c8c4d98a331a6e2ecc6c18d97165a34dc5198d3d01522084431872313662ecc62082f90ca631fc5108a410b8236e423c848d06da1054222881307ae174423e86ab04fa01dc6fe8a69150e101468789611bee163c44d82df1296002c23f8e01155e1cdc2aa8b6b011a0a944fb837902aa222c1964dfd9b4a3852700ccad188238044458555087a27dc1524d578b4e0aaa69bca21148216a46874d979a7a02a441088630e4626cc519851d12de0c846d98d971a6e147432f83d70ba211f4355873d1a7a02a40d88a331042218c39189b312de0c846a38b8116fa2c4c3e9890b0ca6320c5208cad06ba15a44b382071aae163c44d85a905be252c27b8bb3001612e46fe8aaf0e6e204c20a848d1c1a0adc09388bb0ef22a0c6e74d378ca634f428e865f07ae174423e86ab04fa01dc39e80a9146620844318723136625bc1908b410fa620c40d88d3707d233644858c7f14422ff45448a41007a1f2c6d18aaf1562357c09382b716a22eb45f54d5f946634f4054882110c61c8c4d9851d12de0c84329865f07ae174423e86ab04fa01dc3e98831007a0be40d8873d1abe0dc46d98d97145a2c4c2fd8cbd090e1ca44dd85a501a6211c6a38b17162a36943e38c7f14422ff42da88bb0efa1de429188371506112c69a815100d2174c16b8be104b62f4c4538b310ef21f2c6fa8c4119220e9c0e9818f0cf620ec1bd800306060a3405688031992311c04b4da39a7a147432f83d70ba211f435580a91042218c39189b30fa606c4519896f06421cf46d98d971106211c58a8b13121636945108bfd1b46049c15b8b5119e233445f5825b1c0e2f8427b82d70ba601a40a8844b0a461df42688779150637326d1ca331a7a02a441088630e4626cc28e896f06422df420e86530cbe0f5c2e8847d0d5609f403b87d3106200f43e582f903621cf46af83711b66365c5168b130bf632f4243872913761694069890b03d60224440804f05ee211c6a38b8317022c5c58a8da518fe28845fe85b511761df43bc8523106e2a0c2258d3502a201a42e982d717c2096c5e98da317660ba41af88730e5e204c39b810d13022cc46fac779150631045a18b41151237d46c38d2103a632e40c78067107633a411d4cf9832e33e26d1c779150637326fecd3d01522084431872313661f4c4858da5151228cc20e8abb0baa123470682b7024e22ec3bc8a83069634d40868d209b6722045c185851b6610c26afc88302ce2c546a98d5f0b6a096c0938cf1056d365e47d851d146634f4054882110c61c8c4d9896f06421f4c418890b14422ff45448a41007a365c69e80a91042218c39189b30a3a06c46fe8dcf14f6279a6cbc2b716a233445f58d97155e02f46d18e04975b38142d4822905122eb26cbca331a7a02a441088630e4626cc4b783211c0e365c27b4e0194662ecc55d8781005e05542aa8b6b19720cb25d9cab11765373e69e80a91042218c39189b30fa620c401e8da51c2936562258d9506e136b61cc80ac9b672e046d94d978b5228845208d0e9b67) (ReplayFast.packedGroup 6 0x36025e7cbb70afe2f3c16b81b09777323c3db4d5f991e1262708ce1106ea1d8c3ee83e1031a06c44a38bb70afe2c4c5868a31146e0a646af85fa9bff35143838847041e15e42da8dff17761df412d81350a462eac2258d9b03612eee4238bbb0efa32fc3d04c2590d229e46124e138996218c37887229af330ec1cc87cc9a571b4c4f683990f5620fc2b78b2b15ee297429749ff95ee14ba683c61f058611cc68389ff13f634aa683cd071af133063b187dd07c23302664c02b05a22e760c48bb58462362e6c580cb06da2ed416e8b9d08f233242e04e1197ce184c4234d319a62211a690c36d088935164238d4519a92fbe5f7868b11012fbe49a8bee9b0f1a5404c8cd18aae2fce2808645178d2f9e0b38df59bea2f9c6638bf29993331c1904df59b662f9a5f7c3970bee051c34a80990aae14043228bc783622f1c1f481db1222034c2d289bb0e52121c5f7825b1bfe211c69883bb07d12f1e021870707762f1a686cd0d0e0e15e457082b697a306c456c8bd09a1b06c456c8d0c978f2f8415b4ba98d762ea42464dff99e20ada503ca071bfe2f1a503cadf056d334e0d88ad717a335e42438bd0978f06c456b8d0c97372f1c5cd4dc795622ae46e34d559a6a35542bf4d359a6a334c50389fb175934d65018beb12ed2eb64db8bd297d72fac5d680dd11a20dfa5d6cbad107a207406e4bad800223ac1bf4beb97d62eb400085d906fd2eb641e834f01b92fae06e818506fd357e01a87429b4732dc1514bb799e2096c5708adf0d02266c4618bb712ed336656d8d7917a2121c0d84dcf858a2a0c1ef8a591c19338659e8b3919c138363c388e1005d36066518b3f1672050463b87e8976b11e45da8d8111012ee63098374998f2ae455b8ab3198d32f64fe89fb0d2e0b7c1338a3e979b2f3414c4d039856043453c82389ab72b6c15b85790e0e06c46ad8d0311820dc26cfcd9f0362121c65e85fb145a194414c4cd583622c4c586848719aa32f45dc4d2f81da34ba6dfccb7182a30444df4df795f62dac59a866b036a0cb46b381d89b8b29041144e0596822d1c3df4b9f933616f26fcc94b0e0229c26b9c06307ba26dc65d4dfd8b4e12f26dcc7d313652ef639188629a03296c11f4d699ad20ba2693c0a90e46349a5f2c65f07ae174423e86ab0e7a2e0450282b7024e06c42da8d0d0e0e15e4054882110c61c8c4d9896f06422f9468088469bbb32346ee4ce196d633826aaca31146e2f3c087872913761694069891101da211a5f3c5c108f20db4065823103120b4401585dd11061ecc39e82b70d562f9c23e851d0ba2197c1eb4d7981f611cc42b88a113f22e6a6bdca93198f331c5d2cbc319952ea65d28ba894c71c5c1ec4d0f8af2093a68bc9bb0e5134063be82d7197f148c6a8cd510ba52b9664c89ad15ca16426eac41d0e6e204c6ea4bcf86b2254c3a186b7179d333659e8b3916de186c3df4be395722f8c66682e897bf083c2da4be195b634340d84bab962e2c545898b0d06b22eac5f088c305322edc3a18bdf12ed2e9e0368c1310192e765c08b7d04ea2e7465f8ba69a8b03b46a24d9f979a142424381b09bbb1fcc5e54a8788aa313c48b4bb1992630ac5288a590b3d30966498c2b10b230942cf4db79b6e081a6c1cc891b052ece45d87789a8f150c67e4dcd84ea18ea69bc197102224626a9cb39167608aa6cbc30313d62d52660c18d128d360e6c18d3d0ca6330403b827d0d5611f42e883d71b2e36cc5f882b714660c846c5823103120b4401588ef024e34dc6a94d839b2e34f45198bfd144202a441088630e4626cc6c18da51b99365e69e8653198201dc13e86ab08fa17441eb8d371b2e216c38c81b1015220844318723136636945108bfd146617045f38479056e0db4065844504620c840c48d4717660b4401588ef024e22ec3bc8a831b9933066cb8cc11b662f9c15b85c108f20db4065823103120b4401585dd0f6606c45168b130bf632f424387291376211c69b8bb114f62a0c3bc84d10efa148c22584bb13cd2ec65198d3d0152208443187231366365c660885b0e322ff45108bb31b4a373270ac379107133065fe8a4114422a245198d3d015220844318723136633046c185a9045232a470a832112de34dc0d882f90ca631fc5d88a73150e2a0c3bc85ed0ea237746cf83711a0222ec68b803d17e613446874bb197fa28845198d3d015220844318723136633046c18da51b99367e5b5815518821554152837b13ee0e04181843d120227ac44580c7009a2f5402d8d3916be2d544408d9f15322ec41eb82dd088a298c6bd836c97e70c846c5823103120b4401585dd11062fcc39e8bf11af12f0e5bc8b7f083a2f0c1744cc19c2a34f4054882110c61c8c4d98a33064225bc2e08cc108f20db4364844507ae17443cc8d551952365c5de8db9091a34f4054882110c628cc19085c108f20db422283d711ae385439189b312de1b2401e8cc11a6e36945108bfd0bda1d440b18d531b9a13dc2ea841d119637ea6aacd9717fa29045108a890452226c4a589b5007a1f2c2da8d371b4a0be43298c7f114e35546418dfd11b229ec54189e70ef222ec6b94d559aaa0dc26fecdfd1882044c1258b31054a0e0448080c71bf12fa61ec8717061d347e68f88389bf337e45f44d5394f62a0c3bc88bb1ae6279a6aac03d1a1e06c25deca931779)))) (q (q (q (ReplayFast.packedGroup 6 0x324c37b4f8f9856324c0324f8d9856324c1ef4f8b9856324c11c4f899856324c2cf4f879916090a7c2cc8b11553e0e6498b370a3d3e0664883da9eff324437a4f7d99620da27bdcc8115ea23727bccc41191a20ea68dcc8d1a353dde6208c8d123134466468c411a213dd66468c4105493dce6468c410a5533ce59a8c8319e5326e59e8c9b168e1d62650cca1145626127b8c063096e22843408e9498e3325459c8c70973726dc450892d1735388654b814d117238827b7ca97094216cc7104f6d952e0de41268e209c0f2a5c3d587051c41364e54b81651c412f9e42381d317ce184c36a4d2f908e34bc0e94bb9908e2f9c5dc4e9793ce0dc474b8d929793279c1b88e07179136664f38e971b31345e4f38e071a2d34b64f380d31a5935761b88d5d07c213ba7b5c3711792034c2d24dc38362370c2fd4e019c0206c2660ccc103613da60d882d706b13d9e0d884870a112fbe14c85e30269379e174841d014e1cdc6f38bef022e143a5f7c7c517dd353e6a782e89ecb0ba41af82f69a430ed401e878b10612e861da832117423482698c3b5007a2e843644d419a820ed26a4cd4907693626190803d1b1211125f9c32108f234826c7cd8f0641361e6c3830b064137ae0b1824b176a37aa668ccd104d2058a6dec163176a36f25cecb9d0c66092a661c24b19862fca664c2b700ee332447781269a1f0adc3bc8d0f1a6135f615b8d7d024d3d8e01a85fa9ec3107405385d50f4d37a66f4841c9a7f029c39b8d3f0f4d37366e680a69b17362c2cb84ca9ebf1bc42654df380ee37cc5e34e0b9102382c1054dab9b5622027aec881009e02227adc8c9041537466e8820a9eb300f423c86c89beb00f442d883099db37d46764a958e2e25d454a4a718e2e16bc5384f578e2e03ba7aac7170fbd305e2d38391182d3d4e2d382409ea3169c4d14b85829a1f9c5c24f4f829a253c0914b55829a14e45aa4f4d829a27d27a5c4a103ae2d52595c4a102322caa502c4a11256281261dc4a10eae30ea7a4c4a101f93d1e250803a9e8b12843364f43894210a27a0c37905d6048a79fc379071a2d5279ec3790c3a281279dc379018630ea79cc3790ee53cde0688851182d28fe0688801147d371606883051b893cd606889789e6703443344f3181a208ca797c941019e2a52689c9410992344a796c9410cc93cae4a0831298b314dc1298c589e5314dc3d48b2a963314dc28d8b189e4f14dc1fa8a049e4b14dc0d58c3a9e4714dc4b94f218a6e261a78fc5370b453c7629b88f09e370e643ae8b189e330e643c18a049e2f0e640f44f1587320672789c39912093c461cc84b29e1f0e644dc4f0d8c821f5c54a4e278c820d9c7134f0b8c82099c51f4f098c820d6a783c6410ecd3c1632084d49e0719042a74abb8b620e1c55d4f018b62007460b4eff8b62172c51f4efd8b6209246894efb8b62226c6e24ef98b621dba77bc5b105413bd62d886869a0f25dc33183c302e52e7e4bb8663173e341a779c7ab11622e12778c7ab002a2d52777c7ab124a3162776c7ab0ade2caa775c7ab05222c62774c7ab0cb630ea773c7ab08bd3b963d586769c4b09e47124ee38fd6344a770c8b31a253b7e0af8d129dbb1b7c6894edb81ce2aea76cc53515753b5e2248a949dab078460b4ed3862e305a73ec7ff1cf93b461238a709d9f0f945384ecd898229c2765c8ad1c4d3b260a18dc49d8f12b46e24ec58f9e3712761c58f1b893b062d48dc49d7f233c51f4ebd830628fa75dc4e5147d38660f68e189d73056c5c24eb786322e1275ac4c517093ace4248b549d630fb462c4eaf835e2c62756c5f516313aae4848b189d530b045024ea78be630ea752c82912b93a8e0f5890a9d4320840544e9f88ce0dd274ec84d0a453a6e08783589d33109409a4e978ec60c425e4c9bb17913a4e26c8e929d2b230c749c3f7173538366568e0c97ab32645ea4d3b99322a5c5b68d3a9b6332b46d84e179946385a748cca510ed3a3e65180049d1b32cc4d04e8b99661b92744ccb30d113a1e65983c69d0b32e41104e83995a019a64ecc9d05b13a0664e87a29cff300c3af4e7d94e6138a73dcca70b8539e665382609cef329c0bd4e75991e04aa739cc8f110939c6647857c9cdf32dc2794e6d9946131a735ccb70ed139a665187e89ccf328c0ae4e6599460c6a731cc87012d3986652885e9cbf32940804e5d994a07c272dcc9907a1396664c89ac9caf32641154e559932016a729cc990b21281650284709ca332dc4df4e4f991e095a726cc8f02dd392e657881a9c9332dc3014e47996e0362722cc8906b9390e65385f09c8332b44e64e3f995a07ea71eccad0ab938ee65683a29c73328c0e24e37996e0cfa71accb70d3d38ce64e842a9c6332b43574e2f995a00ba716cc990b9938ae54b88329c53320c46c4e27948620ba712cabf0f59388e64e87489c43310c03c4e1f99321bb270eccb30099386e63f85109593320c0da4e19957e270a5d5cc2b17552fe657a8c811011374e5a18cab0e81340e6498d029b8b2a246e24d01991a340269ccc991a71354e64c8d529a9b32e46a64bcb991a2f2a6efcca31bbd35866518d60950f32dc5434d13985a344a5d3ccb7174d34a66518841182a14c26eecb2f1bb9372e6e38dca97d72fac1ee4cbf99660cb26cdc16311ae218a5d5cc9300ca09b42cf4d81987e) (ReplayFast.packedGroup 6 0x2a4c6e88d411b1e2ef4750820f0b6a37c46a88bcf143e4172765cecb16a636a46a78ba913121bfc5418ca7143e38a482f8bcf14aa3e342a8834b17493b2e8228d8f177a3a8410785b51be235445e78a1f20c1283e6b68ff920762f5c50f8a0f1fa63b2c6c78bbd1d42083c2da8df11a2d41ae5d99021041e35445e78ca720c52b4e7508d77194e2d4c59f8b391bae37b46b08d9b0a9a21746b58ad31ad141a65a88b4d2091419e59e8b3920cb2dac3df4ad396762ce433f88611cb52f760ab8dfd17461f647c74cdf99be395a831ca37146a35dc5708adb18fe418c5b58b3b167a2ce40aa8e571a461efa831cd6b0ca6161c74a4dcf946e287c5418c2b1b9e28dc51a8a1f150630ac52a8a5704223e3411b814b061e3cb46028fb714e218d48314dcf9c521a5c37989b51e623cb404e8f8f1b9e303c806c9312019418e4988e2e941f2a0c5868d511e061bfc48d8e29141e418c6f885b5041e3a845de8d8f151a2a2c71750639aa211ec2a8834b1fbe31ac8318c7f17722c345f883d71aee2ce47508bbd1b1e2f7432982f91ad63574430815515a63962831c20f0b6a37c2569cb3114c3378c7ba4f0393fe40e47e690549d972d4c4ff903917ae2a0c5208fd3179e28d451b8ecb025221a45d18f8d02960c3c25c87d91e06298c7a8903f14de298450d82371426161c50881ef1c4e2b4c10982e119d63bf461b8c2f1cf52e8e27b855106962e8a830cda917521bfc66c903f1a2d417e5a98da9175226246638a83177235446f885b5041e3a845de8d8f20b23e3c7fe8c19184e308c6678d5d16de416a765c9890dfe2a0c5708adb146a28dc81f88690252286c7c68e950f722844765505d9b522ea437f8cd9207e345a82dcccf1ad21c6c63981f51b4214a47235057a0b235b45a88b4d09062964717865520ad35ee82c8d6d123626245a88b4d1f1a120c52c8e2f0caa35ec6e88d40a0b335b45a88b4d0aa20d2c82bcd7b1ba2350282acb0d175236a46f88d6d0b6a363c693cd27041d414e6a88f68a0a3283c74a504f95c233c456d8e939a0e27f45008a031d2541367b48df11aa1412e5498dd11a41412654990479ba23502822cb511fe9410e6da8c7f1aa541066a88bdf9d422f7c6f84fef97e20f5c5f08cd11b363fbc6c7503f94f640f60948e289ff327fc5a88b4d1ff140ee4ff8b511eb637d24ffcbe11b72361c5de8fee9e533ca452e85370c1227fa81ccea316a2382a7b7cb6d00ea3dba81bc54310163a0a81acb11161e3ba2819cb491a81371e6e38bc30b8140c666385c0a05f26dc0318beb1e4940b632a85511db940ae6348f72a0532c2c5848c3aa04f2d3c6e85025946628e46e18bcca0470e9c7c5502199da37c25e8cb7d1d55334e66c8cd317a23ba280fce471a3e32fa80ecdf3177a197c6c783d71bfe35dc6b5501b9c063a3c73c8453065e3c1c6504e799c063a3c2298e78978f370c5e64dc19ece38045838bcc976b2ed40ea86cf1b812fde5fb8bc6a0332f5c6d55017994e398a80acc371fe5404e3e582252023366c6f9500f8c2e38ea806cfb7010637e274eccd71d3a35448058b071b85402e7b48d04a0133d8c682500798d23442802ce011ece28b45e650039d32274c7b18a2d17dd40064fe8a011fff26dc7b84d879b72361c5de8ea11bfd3ff64c48aa50caa136c76e8c131f1d344e2f68d129ff730e47d44bc589ee2f127fcca931eb635227fbccc5156a332a7facdd11eb13fce7478e1708a632827f8ccff1a853fbe7508fe69fdb262427b8f35198a37340128c2f1dc539863d78e609d4b36ac7e6cfcd15722adc5598ea517ae2dec5bf8de89fd72a2c5468e3f0dc238f27f4ca391c0228cc5838f6717993f9e1078d850b6a3f966ac8fd29fc72edc7784fdd9fba333a7edca33179a3f6c51c8f631a0a2edc6be8dc30b6a35627eccd511afa3f627f0cab715663f7e6e68d331fbb2de46654add99da37c46a88a391466335c7e8cfd11b852e7e5cf8add0cc61a040b94add95b22b745e94fdb977233027ecc5b51be13f5e5b68d2a9fab31847bc4fd3947228cc5e74fd19ed22c1c6824fcf947a28ec5f58cbb846e32ea7e6cab7156613dc5d14ddb9bb628ec51c8a331ed2370c5888b0f160e2eb46828d0a9bb728ec5198cd7179a2c2c5848d0b1759328e6518c871bb5373e6498cad1b9d32ee4db8063197536ee54b8b671b753a5603184b7114225dc1e18e949d27018c25b88a10cc6011c7494fcb9856324c1d3859e99f3135c64c8cf89c57301c38b80111c553f2652e87170bfe25fa7e3cc070b4e27947154fc59812169c374868c9f8712843b689fe9f83302406888950d193efe52e80d1037225fa7decb770a6e23f405d4fbb873220fc4ff4fb998121904029868c9f6f2974320844d12fd3ed660385b10d9a38aa7d9cc090b620f243464da1957a1eac2478da09f632ddc3d5874f01753ebe3d580df13fd3eb660381d11c553eae603836f1c553ea660381bf1c553e9e60482230d193e9652e829d12fd39fe513890d1cfd3e8e55e811d1b413e8655e82e31b413e7e55e80a31b413e7655e863f1b413e6e5bb85eb01753e6622d89fe99df2cbc6468c6915f63104641867f097e218467782a49a6f310464684d71a6d37ee55e861b1bf53e5e5808c85024937265b98dc897b3296c6468bd89f2b2aa465a850a9f27325c1db4f919856)) (q (ReplayFast.packedGroup 6 0x420483e90851d5a2d4c4ff903917ae2edc8058d5120fe274c5f7904f1d422ef463f891b194e2cec59c8bb921322ee4835908120fa42147568b5313fe40e45eb8bb72016354483f898913a62fbc8278ea1177a31fc5418d05194e2cec59c8d6d1b6636a45f883d71aee384482290591f1e309c6118d691aba35ec7b18b1f164a2fb461f8d9d1b012fb66cd854d11ca35ac7af886117da423472d50998cbe0f5c6bb908f21262c4c58f8d8f151a28ec51e8a8b15a635ac446903b1c5e32e423d8fe118d60e7c72d8441018e358c7a69094a12f083c2da8df0a12b398c62b8e46a1273ab45a989ff20722f5c5db900b1aa241fc37f8d0521163d8a848ca37146a2b8456d821d05f23a52557c555155d423e6638db31b1d42366da808e9af72a0c6bd4e11911a36cc5f883d71aee31fc59d8ae115be2ce47b18eab146a28dc6da8ad31ad6229c72b4ead97723302840d0811aa23844756508b9b32287c81f4ad38b0e194c11b4ead841e16d46f84e11a0d63a845de8e11210235448108c7f20fa41ac8428d6d1b662fc41eb8d771b523a8465388fb208a3ab46b58583210d384632f90731c220f5c6768d770b063f6a708cea1177a2d4c4ff903920d641f48428bd72102354483f86ff194e2edc8398d8f19da2c4c7088bb91982274c5698bb919822d4c4ff903920d641f48428bd71aa241fc37f8a2d1ec63a64827905114f63662569cd0517de3d8c8278a3518c62b4c11b8a1b207e3662844c555155d421e6d98b3b15c22b7c59c8eab1b6a055472b4a17942e2b8456d8a3504223a52756cbf107ae2d4c5708adf0a9a189c6cd8d690b0636046f68eac95a72ee463f8587043a40746ae8b2d0aaa2abe59d8b3914c2396a83fc9ff20722ea47e68da91be235b42da820f1d422ef46c78b7d17022f12840d06b17c23f4c7f28b13210241ac7f28b1317e20f5c83e8f691d32413c5928b1f176e402c7e99085194e2f8466c8b53167e2ce437f905114d229fc83f905f12c230546018bff0b0640846768bb31b2a083c7508bbd1b3641cc6b68da91b3a36046b08d690c361fec76e8ccea1032ea46d48d6d1b1e2ef4750820f0b062eca6cecea1177a319c1eb8d77194e12441d88d631b3a398c5f68999210141fe83f888d208941fe5898be11b1e2ef4750820f0b062eca842cbe1176e2ae47fc90691b6636a46c78ba9177a1bfc750820f0b6a37c46a88f6920163f9474c904f20a22a0c2c18bb2a0a328745188a2f15c22b6c7148da520a141f6835907d198e36cc84290691b1e2ef4750820f0b6a37c46a8821b1fc942168358fef1aa2421483e8cc71b6641ac7f78d511be216d41078ea1177a363c83f907d198e36cc6d4906b16a62abc6678d4f1786332c7f78d511be216d41078ea1177a363c82c8bf107ae35dc5d4891b1312329c5b78ccd1b361534070885d1ad638bc6b484bf15aa31cc7c68f91073e3064539871b203d42161429020999b2bec7508bbd17e20f5c6bb8ca715c22cfc56f8b390c36358443d849107623d0c58c8d9d199a2c7c59284bf17da42066b583451ebd2abe83e906b21062abc6a88fee955f0a1481050839b5236cc6638ca7210629a45398a7d0cd62dac5dc8ba916a63fbc6a88d5d1be216d41078ea1177a363c557902d20fd420e6d48ba91312420c65490811f1e304c5528edca10736a46d99083210a2ee45f883d7175226245708adf0aa23e3c6118fef1aa235746f885b5041e2b4c10d8eaca10b179c82250839b66331c6c78bbd1d42083c2da8df11aa2086c7f24aaf9a9e2abc6658c1b185e35a43c68c6903ea407a840cdb3198e15447f78d511be216d41078ea1177a363c83fc5e720893fbe10d8fe4a0fb41f46b6865f07ae35dc8358fef1682086c7ed8fe51b1e35445de8ea1041e16d46f8507d8bce40ea83dc437186e3b7283ccafb20cd41de2488e6899c32a9476e4a5998223b02765cf8f14fa37c46ca4fef84363fbc1078ea1177a35b432f83d71aee2d4c4ff90391ff22f5c8358fdb1b1e2df45c08bc51fde083c7508bbd1ada41ac32f83d71aee3f6c6c78bb919822edc7658d051ec62d4c7fc8b8116fa3f946a889ff20722f5c6538b3f16720a148108a5901c2366c57d8d6117ea3382765cfef041e3a845de8d6d20d6197c1eb8d771fb6363c8398b5313fe40e47fc8bd71d960a146764ecb93122e045be905b1d9541d68368d4e9fdf35b483585b520e62ef4750821b1bfe35b45f08fe720d6329c59d8ae1167e2b7c59c8eab1e3636d41d88d6102663fbc2a6901d097e395a836d06d199d3f965db907119ad41ce8398b131fca363a839cbb719ae37c46a890719b8628b4805506f9a663734836caaf1995417e51289611d813b2e7658f8d1f22299c60889611d813b2e82d891b131228944b08ec11c5e30546088ad51f1e332c534902d1989283e53c88691f19296682d891b131238bc30b8a5919963e347c88cc514d2304c76e505b8aa20d2c82bcccb198941565f68d9d076141ae17a8651161a2fc41eb8b1b163a29046538be112b641ac5dc8cc1160e2c345a98b51169a3da46a890211ec628e46f890550b6a262448d820f1d422ef46c78d6d208a36a482c8d7b14d229f46ae8b6b18ce415c7c88c13184e40b4824905aa0d73a64827906b190e2c3465389ff207233645a98a0f14822c346638ecb198e29045868b51169a) (ReplayFast.packedGroup 6 0x2904516906b1d5a42046a88df1204216d43e1820f1ec6425c8335081a10642145208a2f17c22b846788f691fca3a643e18d07176642041074e9fa08a234c74f8d511be240842da820f1ad6160c6d98c9f15c22b7c8218eaa9d3f41ac8428a2f15c233c47b48e9911c2341a833ce99209d420e8428a4121062f7c6a88fef21062f7c6a88f691d3242145208fe51ff241a48478a2f146641ac5708cf11a0e1e5480e8c9f194e419c0898cc2a107420c10785b51d3e42148358ccd208240ec0cc908916a627fc81c8bd714823fbc6a8907f1312417c6088f8f14f23662841d0851466420c8358ccd208240ec32f83d721122d4c4ff903917ae327c6538ea1177a363c5a08b7d17022f1482f8b3f16722ffc83c8d9aa083420c84490851482423c5de90411fdd33362f39088a10742248428a4116a635b46d98da921062ea46678fef1aa237c42da820f0bce411482f8ea117e20f5c5208bff199a366a844d0851466422482a906b1b3a37fc6c78a41041e16d4829908d203a28bc6788ae11a0e327c65381131986419c7f28df11aa1419e59d8b3d16722c945909066a11b1e5483550539d3237c48294d9d8cbe0f5c5a989ff20722f5c5168a2f1466329c7568ae119e23a845de8d8f16262d045a18b7d17023d8c5e28e991a0e1e546db903b033202bc52c4db7943a327c59f81e714b23b0465c8bff1d0636dc6b25055a11242145208a2f146641ac64f8ca716762b8459e8cf1211e2ef4750820f0b6a37c46a88f691fca3a645928b211a0e1e5480e8bed0fa23394740811319852fb659d8b3918fe395a844d08520d635b46d98da917e22ea41eb8d77211241144698199015e29648278e991ed235446f885b517da42146b68da9175241ac8449045033202bc52c904f1d323da45dc8ca721312fb66b5820e94b326245418a1d14b23e3a844d085148242246b68db317e20f5c6bb9085148228c45168a2f20d6327c6538ead16762b8456f8b3919e222347b18eab1d3236d46838ad31ad631fc72b5089841e16d46f88d51111a3f92840cd6d1b662fc41eb906b194e4202557cca90a863b045ff8d9aa10b421475689d317de2abc5db900b1aa22f7c8448bb7201635441429020a1133ab44e9908517de2abc8448d6d0cbe0f5c6bb8bed04363f6a5f6cbed211235b45db9085201635446c78bbd1d42083c2da8df097db42245db9085201635445a989ff20722f5c83f89891d5a34148358b131ec62ee45f68ead210a274c5f785e7155d2fb681d8199141e3662844cead13a642145f78aaf176e402c6a8906b193e329c59d8ae115be2ce46638db31be22fc42da83d7041e35dc75085e70266086c5de8eab1b1e36d48228e5711a635aa83cd07917ea3582842d08505ea4222842d08505ea2aba842ce991ed235443289020955f41ac844904f17c22abc8428aaf1ada2fb46538ea1177a41cc676907d11c240ea842c20f1766413c83588e111f640ea5efcff920d2423c5de8bdea0fb3a845de865f07ae35dc64f87c307563f6c6c78b4116863a0c2d0904304e64072557cbb717da402c6a88cc71b6637c481085b5041e3a845de8d8f212e2384822509797e20f5c6bb8c9f194e2b8456f87c31d56410c1398d6a97db2fb45f09097198e2c347508bbd1b1e23844ad9044a12f083c3288bb297db2f845f68d6d161a2edc7508bbd1b1e2b743a688e120752fb61078bb30e9a238481d4f039bae394a844d06b13fe2edc5a88b4d21122a4c7fc90691ba2423c5de8ea1041e16d46f88d511ed2402c74c904f12b6238469050899d5a274c8448bef1d323da45dc8f0314f23662781cb53161a3ab474c8b071ec628e47b48d511be216d41078ea1177a363c6b68da91a9e3c0c4c4906b12b641140cc80af1f1a3e3c2a4848318263b745d25089976e42248058bed212e35b432f83d71aee2edc844900b1a0a413c756906b194e2abc84b8ca720d641f48274aaf9ec631fc3ca90911ad62ee46ae8c6716622aba5f6c20f0b6a37c46a8507d96422c947508d6d0cbe0f5c6bb8c9f16762cf459c8273022641f46b55097976e42248058d51209e41ac64f8ca715c22b7c6d98df117e216d41eb820f1aee425c6d98bb7201635446f885b5041e2fc41eb906b194e420284bceab1b6a31fc3ca8d531ad542065908b251d4235dc64f8b3b167a2ce413981131ad641f667a90679d0209c46eb8c7f1cad4226827906b194e2f848448b0d17e20f5c6bb8b1b163a41ac64f8ca718fe1e546b58d53060e339c8335089841e3f9c2da908920d6256c4709044a11333646f88d51179e09cc80e8c7f212236546338b31211141ae835907d2102425c6bd8bb9212e28b47568e991ed23d8c6a88b131be22fc42da83d7041e35dc7508bbd17da41ac83e90851d5a425c5168e991ec62c4c5198ea1177a363c6b68da917e20f5c5928b1f194e2d4c82a8ead212e28b474c888d1ec54156822854d068a189c6cd8f5f1ad241546c04bed9ad62234835907d210a3ab484b8a2d1d323d8c5898a331b1e3da48408ca7208a416484c4d7b96a627fc81c908517ae413c5418a1d20a21bfc37989b5175241fc7968da91aa23f94446903b17463e3c60889611df542665a989ff20722f5c6a8907f131242647c78a7314fa35746338999211142665a989ff20722f5c6a8907f1822417a84bd06b176e402c6a8909720d6))) (q (q (ReplayFast.packedGroup 6 0x1d447605051a0fa28b458d8ead176e335c7b18dc31d323544827908120a241f45168bb719ae370c7568f631d32413c5208b1b1af609cc6a88bdf2102238481d8b5313fe40e45eb907f0b9e36dc10785b51be14146676905111c223ec81d5051945a2edc66b8dc31aa22d4c4ff903917be2f5c83f86ff1d5a3d8c74c905114fe35445a989ff20722f7c5eb907f12364204519906b11f6318c81d905f12c22ffc7188acb1b023a8410785b51be1360665c8b5313fe40e46a88bdf17ae197c1eb8bbd1b36363c5be8b8119962ee46628d5d138a37340fa8d81028231dc08f8f4d1c8d36de519865f07ae3a845de8d8f16822d0c6db507d963641ac4ff9039176e2d4c83e904f142e2c4c583900b1aa22f7c5eb908120fe246c7088bb7142e2c1c8058d511636420483e904f14ae2384446903a94af2edc583900b1aa22d4c4ff903917be2f5c83f891b21022c4c835888d20763fac6c78bbd1d42083c2da8df09c23384481d88e114ae363c5de8ea1041e16d46f84b39894e380a50bcb1b20fa413c50b82730226238464f865f07ae35dc59d8ae115be2ce47e990812076256c7ed901d18fe173c72b84410fa23c7c6728adb1d4237fc58c4fd3a0fa35447e9901d1aa22f3c66c8c7f212234e46ca4adb8cbe0f5c59d8b3d15b62ef467a8d8f16862fe47404d3998ce2cc469c4a17942e3a8410785b51be22f845db8d510ca2402a50bcb1b20fa413c5f08a1720d63ab44ff9039176e2d4c5de908f15ba3fe46a88bd720fe1bfc48d8a571b1e2c346828bb921163d8a52bca8d151638fa50bca17211e23ec81d4a17977a3a8410785b5176e37c46a8865120152f8658d907d209e287c8358be119da285c52b8ead13fe40e45db8b53211e3fe45eb8add1aa241fc4c4891b1fd6363c5868b7d1702341482d8f63141e373a52bcbbd1d42083c7f385b514ae2ef4750820f0b6a37c46a8905d179d295e7fc8a571be2354250bcb1b20fa413c50f8b1b1772285c6a88bdf210240ec58d907d2126413a50bcb1b20fa2edc7e9900b179e2c346c78bbd1d42083c2da8df1142e41848274a1792b640ea52bcb5313fe40e45eb8a1f179e295c5d18dcf207e2fa45074a57946e2a0c6158a1f0dfe246c714903f14ae285c6e78e3f180a0d2c2a889311db63efc7664add976e3f4c8058b0d1b1d33b65f08bb719da2ecc56e820f1d422ef46c78b0d20e5424e4ad9092a103423c8408df0a0fb3ab44e98e9917de3da45868b071aa23d8c51c907c95a73a0467a509999ea12246b54b1b963642645698d53209e238482288fb16362b4c84c8d53209e23848228a41204235444468fe49aa728b47568e9920a63d8c2c18cec963742645698b1b1ada36a45d486ff1aa6160c66c8ced2042414c8288a7b1a2d2c6e84c8a2d15a63ab48278e9920a63d8c2c18cec9aa728b46b68da917521bfc5dc8ead176e335c7b18dc31d32414453d8d98a1332b4c5db9099160e402c6a885832041426684c904520d63ab44e98bb71aa642648228b1b11c22b4c8278e991ed23544328902096372b4c58d8e991ed2354432890209637413c84c904515a635b458d8d510ca2408258dcbcf1b522ea458d8b1d1b662fc41eb8d77123641ac5f086511766083c7508bbd20c6420c6b589a9112e3d7c6cd846d094e38fa831cdb317e20f5c8314d539a0a2fbc82788e11d5a3d8c7f28d6d1aa237c42da820f1d4236cc5f883d71aee420c6b58d5318fe421a69cc55514c234e25e1cde31c3d354e5de8d6d1b522ea448d8b5320d2353c6d98bf11aa6185c2368ccb1ebe2f0c34786551ad227147184d539ada36a45d4891b1b662fc41eb8b5320d2353c71f8e410caa129c5e18d9b199616344748d68a1332b4c708895b15a63f946a888fb204138465db8b070f86402c8108d5095a735b46d48ba9123641ac569904520b238444b08e3114b2413c74c90531ed216d484c820e9c232b4c8228e11160e3ab44e98bef209e23846b690691b522ea44c4905915062d4c6a78f8d123641ac7208ad519963ff45e150999d4241646b68db317e20f5c6bb9069177236a45d4905f081e2ffc6b58d9b112e4262569c88d1c23324c6b68db317e20f5c6bb8ead176e335c5708adf1c2228bc5168a3114823d8c6e18eab1e363a646a88db5040635ec8278df11c8a327c2da85cf041e2b4c6b58c7f1aa53846708904520b235b46d48ba913122ee48358ead210a23848278e991ed23d8c5078d98a10b411482c8d6d1b522ea448d8b5320d2353c7568e311c8242148278e991ec6185c66586551785421682c8d6d1b522ea44c4906916a6353c5418f8d15aa332c7fe8bc29c233ab44e98bb712b6402c6828bef1aa2413c6f885b5041e173c6b68ead1c21420e51a8a3715a541ae8359083210a35441429020a10b42145208fef20d74214519906b1d3e349c8218d51212e35445168a2f1d5a2b846788f631d32341c833820f0b6a37c2821ce9f210642145208a3317c23f945898d8f177a3a8410785831765425e589907d9b1e37c4840cbbd210216d2833cea1177a423c470903a9a4f3a7c8419085148228b45178a3320d6329c7568be115c233c46938f631d32341c8338ea120fa2ef46769072a0cf083c47d8bb29a4f2c4c3e18d8f1a4e2eca840cea1041d3a7e8419085148241ac6538d6d1b662fc41eb8d771d3e35b46d99083210a) (ReplayFast.packedGroup 6 0x1847968f51197a3be47838a7b187a31b464384752192373c5078c13184e34bc8608ca91252334473c8de51fe60d2c55d50c1831e19ec65c8c6716624302865c95b217a432c511903f1c0233fc6a150d99a4a435e2208e5519f243560148eb2a1a7238471450d19a9634dc68880291e95379e798809d136a3be465386591c062b2c70b8de6a19f052c1878fb714e1433667f8d2ca19711d47008cff1a8542f64708b31188242f4862cd371add43066208d2706f634948608dad1e222dbc8628f9ea19329ec43490c788ea3e22862cf7f18922eea861cd851aa543066748d4b20c63ae2733ce671cda17246ec50bf9b0a354a85ec6dd19d2352c8318ef316de3bb485dca5d1f3142e608984971c51331e6638db31b1e2ef47508d8519fe42e46964fe5994e19647018c3320dd42e685c8cc71b66363c5de8ea11b0a33fc6a18f6719ae35546869001160e2b747f2821b173d3f966638db31b1e2ef47508a071a7a2eb285cccc71b66363c5de8ea11b0a33fc6a18f6719ae35548418bcd21720bd45cf4ff795623fda84bc02520ad42e66638db31b1e2ef47508d85217241845988cc71b66363c5de8ea1140e34346c28cff1a863d9c66b9001212e42e48308c4114f6420c5e68afd18da38045d68a23180a262437f8c891b3e40fc687854904e630ac4348f8d1d9a407465c8a5d16d63f946c050b999fe350c6638db31b1e2ef47508a071a1a3d9c66b900105f22eb285bc475207d42d66308d10a15b307c85650b385ea086c7ed50b18b0232fa5dbcab715662eda857c46f207542b647b8d00a1573cd404e50a984ba0b145e350a788ea0fe45e350a58f0e1c5477f50a3987e04a43cf90a31cc606047af81cd08da389a851cc85132a389c2368f5e9fc72e045be8dd595622ad46ea8ea31526382c6d58fe29f971bac638508f97022df45e28db91bea2e0c8478dab17ae34865498d2097f30e9c5fc8fcaa14330fc15a8e63163e26547ed8dd9163a358284fce8f183630e46a48b6d0c1e00a46c9509d85ea086c8124d3f95723f3469f90851ec9426e6ec8e64a11b329c5de83d7068a15347af8d9b1b3b265461f8e629bcf30cc6f350558ca2160c81250798cbe0f5c6bb8b3f1b1e2c5458b8bad20023d846be85b4a00340045018d0a967f376c6a88df11afa16d27b0ccd7211228cc5168df11b1e35445898dc29a7f13dc55b8ab31a7e2de47b05089a112363c51c8df11aa23f42844cb0d1ab2402a666d041204a2c445878ccca0832c2c5848ccda0022f4a7f1cb491a912f5626b8bd519f23f8a833cf3101393f467e88cd699e3412c6c78d0919a9336e57d84bf0cfe336c5644e9f98c23a7a84bcba91b51410e4e48d111a4a364a74fce9f1fa9349e7bc8e9f85e23dca842cb4f1c163a8a530ccc5004a3732572c897056a2b92843cb6d0c1e3882841ca2d1b0a3efa7d8cc091f61418e5b88b771d6136065b58d809fe33fc456e4bf19a122b727f2ceed0b01354e66b8ff11ecd41ce4608bca9f7f3424700506199fe3daa849c9b71d2941760ca8dee9b9f30747e54d219bea17047ad8b491a41422e5538aad1da53fe60ca8cca95bb3d9c5e64be19f122fe63708f8aa00340046854b4d9b0a35545cf8cd719fe350c7b34b9fa0022e7a825cd091fd12d466c28cfe93ff27fc5a88b4d209534e6644907ca1231ec466ccaa31f512f3e17e8ec095b72cac7e1ca5d1f853c7e3f98f749fa72a8c7fd4a578caa30bc4e28efc9c2325147134a179b363a82719c0ab0e1605147194d8182aa155465f4bed8c4e23a47204d7b88de3e8a5e8c2f3197d2b7e67d8cbe95c3289453c8f8f1f1a304c608810d1b8a3b0c6758b3d954a3b8a689c5ed144a304c6088d131d89413e3a88bff1df53ab649c88cb17892ede49c88cb20ad336e66d8f78a05b2a948164ba5954a3fb27eecd4f069615447ee505994fa308c5d5506b9a9e05f4046906ca0d31e046654d6d857a38ba83fcf9f18f6366a84ccd7721323a8259dcb69207731cc6d050818f6a38a25a9c655154a27145a94bdf91c240fa5a9cc2f1db933b66768d4e9b6f28946db4ced919624e48364fef921e385a828cdb51cad36be6d78f74a08b12fc564507da0fa411452090511fde35441428ced16a627fc81c8bdf17ae179c840903b167641fc4c48bb920be30447c78a791b312cee5198df10b6a083c7508bbd1b1e2df459d5045a08a35b46d48ba912362d4c8348d4f20fa2904828906b1fde3544142902120b2258471d898920be30546088f8f1f2229a456a902d1749411682885e7208941f683e9051176e0a146765053811a05f4198906e976f2edc8298ead20a23414827821b1ec5413e8278a791679413e8288133166a41f45db905320163544840904f20762cf45218d5116a627fc81c8bdf17ae41fc4c48ae115be21a45078f89069611ec2a88c1918463f7c5dc8d5d03ea3dd436e8d4b1dd62f4459d4b3d976e414c8058bb91b312cee5c0905aa09f179c828505385ea414258dc14b1e5a18d47208e310c2e1954675507d9ada36a45d48989177241447568bb70bce0bd4142821b1fde41146828d511ec6408482c8a0f1b314146828858320a241f45198b1b1626363c5de8ea1041e16d45209053209e2c845928b3b167a33b46bd8c9f11c2044c1398cc3203a3a041388dd7144a223481d8da917522fb45fb8db797fe)) (q (ReplayFast.packedGroup 6 0x19446c78bb31fd2373c68a8d429a43065c70f50bd888216ec227855521ae058470f4d098b1a31dc7324db1977a3a846c290cd177a3a848418db1177a3a846c28d0919fe350c70090832096361c85f8ff1144627ec6b686ff198e2e7c85e8d0f08ea40fc4ad88e11a4134266848bbd1d42420c6d84fbf90d23efa684cbbd1d4236148668bbd1d42420c85f89fb173e36147f88d092096281c686900117a635b466390bd1a1e432c5118c89131229ec6e78d2f0cf631744ad8c3d02e228345058fe31932361c5de8ea11bfe0a9c4c486ff219240fc5078c13184e23840f38cb92182406c6688bf71bf6398c5ed8eb89fc7380467f8d42a197194c80e4d6f9c5223846b7508194f6044c84050bd8ca23fc2684cbbd1d4236148668bbd1d4242fc6c28d6d13f61f1c5cf89891a12420c6c280b91fe134266848d0e9adb35b485e90cb1fc62ef47509082a197432c85e8a2d1c02197c1eb8d771afa16d46f88d169adb41e45de8ea1140e34348618c53a0022eb2847cc8d18463b2a865d0bd145a38046a18bfd0cbe0f5c6bb8d7d1446432c8418cff1d422ef45198d8f0bce423c4b08a3319120a1477d8ec3176612e47308ae09fc736e455c8fe31b1d42f64fd90bd1d422ef432f83d71aee35f42da8f611e12314c6b685b51fd237c468b4d6d9b1e33542da8df11a2d3c2632f83d71aee41047ed8d8f162a2c5c80bd00117a53b6e76d86551679435600b8ce319d2346c0cb90d498a7197c1eb8d77219642cc8658afb191242f47508bbd19e236e4751865f07ae35dc6be85b51b1e2c345a18b4716fa2e0c66a8fe3179a37c46a88f5d1b863d946298d9518822cbc12c82850bce319c5d9908f10d2405c507814b1e5a3c2431a8d6d0cd62b24369801719ca2f6c6748ddd15e220447408f3f19ea3f5c6288e2698a73a845de8d8f170636e47f18ea31eba3d945be8b4716862bec6448cf10cbe0f5c6bb8d7d14ee1c4414285e71766423c61188690866405c7c48d6b02963cb425f8f090c6a2cd45b58d6d1592314c3698017189631446728bdb1c4e3c1a629c4bf0e222ef46c78b83168e2d0c57d865f07ae2b2436980171a5633945ed8c43189a314c6cb8e2705ca2b4a783cf0719e935b664082d519ea159415e8d6d120e195471181451bd1390e70f8e42a14337d48609018a17b36c48655017869615446f44e27829615947138b1b190a405a6b6c5651ad936c66c282f51fe129165978d2519d2435c00b8aeb1591389e05582bd1c4d3e6636e8ce91f323bb2860cb4f1add349e0c78c5b1a4d34266128d091c01432e86590c1219628c4516865f07ae35dc7008d7d0b6a29147508bbd1ec237c46d88b9e948b420c86550c1a1063a8483c8bbc9b630be46c18c671b293c1e0908e80a197432c7508bbd20f2432c7508bbd0cbe0f5c6bb89fb1afa16d47b08b9f1e0e36c43298ea10cbe0f5c6bb8d7d0b6a37c47ed87c71fd235ac86082f91b2a197c1eb8bbd1b723a944fd8d771afa16d47b0904114f6282c5068c6702e230f45848c6d148a288c6788cc715fa256c85e8df52142197c1eb8d771afa16d46f88d5120a942865d984db1c5232043da8cf5024213c484f8d9b112e0ad472b8441060e358c7738cdd214136c62da8df11a2e3fa2783c9fb21963a845de865f07ae35dc6be85b51ec22e7c6c78b0d19aa2f346f88d511b8631fc17c8653141a282c6ca8d6b1a2e319c5de8d8f0cbe0f5c6bb8d7d0b6a37c46a88b171ec22c548008bd317062c344fd8b9f144633c453d8f0718ce2ef46c78db91fc6197c1eb8d771afa16d46f88d51162e3d8458a900117a62e0c5a18b41161a27ec5cf8cf10d2e1bcc7968db10d2e27ec5de865f07ae35dc6be85b51ec22e7c6338b17162a40045e98b83165a428c65e90d11b36023c6448bbd1b723f8c5c18b7d168a2d0c32f8de711f6423a6d8cbb3214e283c65c8b3121a21684730908f0f9626047414f079e0e319c58b865f07ae35dc6be85b51ec22c548008bd317062d0c5a089fb173e288c5968cbd21a240fc2d08787211e1f2c4538db09e0f2ecc853903f2172327c4708cf5211e04843e58b310aaa3c1a84fcfe91a862a445458a8f213e329c6ab8feaa13f319c0b8909f0972373c68a867b031e398c78c88d49aaf34a46ab879aa13f3bd477c84df1d1e427c5518c0b18363ef40148d48a18327ec7508bbd0cbe0f5c6bb8d7d0b6a3d848208d6b02e230f45848c6d1b7237c47528fe915162a3c67886f3136a01847988f2d1df23d4404e82f91b2a43045d98e7b002630047478d291816306c61c8ca71a9200a47de909e9cf7319c6bb8d6b02e229ec61e8fe91a862a2c5468ea1177a36e46cd889719122c744ad8dcf1bea34544708feb1c5e19ec23d8e631cf6061c6528ee719ba37646b24fbd98ce31046928d6318b23ddc73187ef1f79430632f83d71aee35f42da8df11aa24152783d0d71a4a3442730c34b0aa233aa6f3cf31013a129c6f38e3f1ebe26547304e3f88da239471f4cbd91c223ec8474e0f9d42366c6bb8e0f1ad5428e59688c118ce30fc66a8d431706197c44b90d11006398c64488fb0cf6423c8518d14a19736148668a071a1a430c8008bad13f62e7c5038d0d218640045d68d851fe230f46368dff2096363c6c38bd3198e2bf43288d0f05f241846338653141640748658ff1141a412c34b86f3136a) (q (ReplayFast.packedGroup 6 0x30c43d88cd89e4f06cc66c4ea5986242426f4cdb31b4e3c227b2c4ff18d6391a7aecdb913122e045be8a79212d337e5a38b4115f61efa842c4bf168a2d0458b8b15210a16ec15a8cdea10b30ec43d82b51ac13a8e5498da69bab335c5898b0d20e136e66dc903917062e045be8bc51baa2f5a66fcf091c1236cc66f82e51eb5337e5a28b4119be3582661ca7705ce42b25e5cb691d1937b663a86eb1ede1b6c7234f399e7237b46ec8d60973f34d45cf4f7199ae2efc6a18f6694072fcc6d485c0a0973d645a78dd09fcf420c6c28ff09b57281c6868bd3200236146a949ff952627fc74e8f08a07336e481c8f091b5638226c3cb1319822c348014bbd93a633065dc8cc09b7336e45de8ea11b0e3f9c8254a01940227f44db8a031ee1373e5038d0d18a53efe7038528a0f33db405a4bc39e9a031a74fc2e509ae3a7c0cb8bc2a0332a4c80c4b2b98862db45954fd9946228dc7ec8fd0977f33fc6be8bb29d2b396c45a8e549c9b1e7c7264e9d9a623d646aacb491ba12d4662e8d2ea0130b1412e9008a0f72a9483d505d89ee29846e68b7920b9430e6e68c33198a298421b8b3c99e330dc59e50698aca246c65c905316a639048348cc4a0473074811509d943e238438a8e28a1132674776501b9bca406a6c7c78d17892f966138bab1f1e00946754e118c2e3842784cf0917022f946c78a3d0cbe0f5c6bb8a331afa16d4844909d17ca197c1eb8d771e122e046c78b3f1afa16d45198a3d211237c46a88ccd19e236147f482f90ca636546b58c6720c142765cf8b811b1e16d46f88d5121392fe660e8bf897cb3c245f28bbd1d42281c68690c314862d445d690011b0a26dc6aa8e9d145e2efc74a4b51977a3a8485f89fb21862d4410d8b9e96a32ef475090c3160e34f456e8b511a853d86630901ca0c32dac0aa85551662344469282f31b022e3c70e501d99fe3daa861d0c3177a3a848418d851fe242fc4fd901d05ea2e7a80ac437202940767848bbd1d42430c6c2904b0ca640745de8ea11b0a0be48308c7f177a3a848418d851fe219446878f61219a2ef47508d8521063fc43288d0f15fa2a0c6368a2320f22ef47508d851f7e281c68690bf20022f4c3798f2d1b9e3e34697818f166232e45e58d2505e6360283cd08120f2330a7b0c4751c0233fc6a1507989e231045b5855516621d6c79482f31c3935b679482f29e133c246b68ea120f22ef26b6cd6d161e2c447848bad200236146a94f099ada197c1eb8d7713f635f42da8f091d422ef47b08ea304362e7a860cb6f18de2bec6208b2f1a562b22751cd6d0cbe0f5c6bb8d7d0b6a2c4c7848ea1177a363c6f88fe91a2e350c5888b0f1ec240045e98cf1144631fc17c8653141a36546b58ea30dfe262415390c11e793a8e6b68b11161e197c1eb8d771afa16d47848ea1177a3d848008bd31626363c6f886531ad63fa417c8d951416283463f8d1715722adc5598db91d46288c7e690851eba3d946f48c6f1d493cf62678a7b0b6a32242c18b25164242045d98cf51b9e04842788d15031e3cf4793827108823a042a38e569d4b2c4c5de8d8f1b723a8c7ae8fcd210a3a942678c6714f633c42da8b0f0cbe0f5c6448583111a2c845d98df511c22a348408cf5024213c484f908518ce3a8c08290d71a4a34dc705509fa13e366c44b8a0521ad2a365de8db91d4a2a445458a8d136a3cc477a8ef9013a137c8608feb1c5e2a8c3fd81551a9234ec69f4e6d8fc232fa784cf09043635b2623c6a91c8d312604089611d9137d66d58df49e23312c6884f099e1234f45a64f099ada36145838add19fe350a6b6cd6d218741e45de8ea1140e34345d690c3200142ce5518ecc998f23145fbc1751dd936c653c8dce9adb35b46d8865f07ae35dc6be85b517ee33546f88d1697ef363c7f48df11a2d35b632f83d71aee36c46788d6d17ee331c64485e7216635f41428bb313f616d47b08f0918822cbc6338d8f16822d145c1898914f2373c66a8d431a2a063c6ee86dd19d20dec6d68f111a4a11043618d4b1006312284bd06f184e3e3c5d59096988b27244768ef09893005c66e867b0e222bec85d8f7f177639c46248c45188e3bb473188c516da1a0c5648ef11cda2bac5ac87a50822390a663ccc71ada197c1eb8d771afa36c45fb8cf11b7216d45118c051312197c1eb8d7719120a142f382f521662ecc6c78c2b16fa33546f88d9520b2308c8658ccb1ade2ff482f8ec1211642842f68cc49fb7358c38f50cb94ee308c4348f8897ef36c46788d8513f6197c1eb8d771afa16d47b08b9f17ee36c432f83d71aee35b44fd8d7d0b6a3d847848b9f21963f6c6c78cd51be233c46c28b41168a0be46ca8c671aa22e0c5be817119323a846dc8a230dfe331c644908119ea04842788a0d1416360c5e68dc3207e23840f38e0f1932321c15389891bca43147f24e0f9b36383c44b82b519bd2fde3298d6a9adf2f346ac8dc2a1b32d7470e4fe5976643246098c27203543166f28c6702e223ec85090c51fca4362502cd631cc5432e32f83d71aee35f42da8b0d1b1e37c47f48c3d02e229ec6788d851d4236e451182a713121bfc6638c8912b6432c8408c5d0cf633d409082f91b2a063c50690c11cc6200c6a58a051a6e32046b750c195162a3c65388971a52366a7f1d03f1c52370c6d28bcca197322467885b5161a) (ReplayFast.packedGroup 6 0x36cc7848ea317ae33545c08b7d162e2c545468ca71c1635446ea8a011a162eb4772906f1bfe36cc7848ee5162e382c6a88dd514022c546858bd32176339c5b58cde9bff36546d38ac3985236e41be8b8116fa30c41738e6f1c6e2b1c6658cc5158628347d44cdf889e096459a8b8116fa179c84f8d4b1a4a0bfc1798cbf050a3a12673cdb31e12339c85dce0904f63d6a673cb6b1b663c247058d51162e37545008b151a162f4c12c8b351c1217046738db31e1238245a48f5a99cf35047ad88111a361b746738ee5162e382c6a88dd514022c546858bd30cd642ec64a8cde9dcb36cc7848da71e12382c5468ee51b663c247048f5b152e2c5c7058d511baa280458a8d0b17a62a3466a866b1bfe190c69f8d949bff3c247058d511bfe2a3269fcb6b083e2cd412c88110cb2346c36e81411a7d37fe6ff8c71162e37545008b151a162eb46538db9054e36cc2e0830102823d647ae8dbc98e319646b54ee59b6638247ad8b35162e35446ea8a01162a342c5e98cd51dca2c5c6ea8a01162a342c5d68db91bfe2a8c1c58433028219646b58ffb1b793b966ca825918d220447bc86dd19d23b9467380170cb2050454b8c710cd62d1c5a08cf3029e4192705d0391be216d45468b831b663c247518bd70b822e045be8b17162a382c79d80b50cd62dac66f90791eb2348c3758e5720dd348e7848db30b8241e47ac866b162a2c5c7058f3b016a2dac66f8ee90b0237c42da8d7d151a36e46de8da7192a2cd45518ffb195e062c65f5079a0722c546d98b171c163cec05a866b16d6337c5e990011dd2160459a8df10b6a35f45468ca717063c247518bd717022df483c903919822dac6d98df10b6a35f46538b831e123a8c5eb8e0916262c3465b8d49197e32e482990212012348c0a08dbca0f341bc5fa8e571b7a32246914e57992a2a346d98f090b8201d40b08d411cae3322691ccc11b72246c5c08b7d16262c34253907b1b6e33146828ccb201e3d8a705c66b1e1236cc2e08e0b1eb226dc6f885b51afa2a346538db9054e348c83c8d411eba05046de4f5d871630042538c391c0541e681c8f091c1236cc6f885b51afa17047058f591a4635245b589b7151a329c5c18ea317ae36e448d82a717022df463a90790c1e01d46648dbd081e30042538fef198a332c6448acaa0f341e466f4d23a07226dc5c18db31e123a8c5eb8e091b720a9c5c08b7d20de2ce46de8d2316923d6a691d03917022df45c18db31e123a8c5eb906f16d626dc7048db90b823504618838b19b23d6c85d8caf056a16ec1728cdf1a46387a6a4cdb31a91382e2e78a8c9a93107c7ad4a8d8cd640e45468b831b663c247518bd71c1236e46ff8b8116fa369c7ad8aa31a9232bc39c841f1c1641ba6a4d0391e1236cc2e08d491eb238247ad8da7166a2a345c18ea317ae2e045be8b4516863d745af8b5d01922bec5b58ef5210a37a4401808f0db60bfc65f8e5f176a26dc2dd8e550882338c5648c8915ce43646dc82a71bfe3a845c08b7d20a62ce46cd8deb1b161a9483450d99d0a31ac7318c5721b12ed658b8b151dd20c1c63f8e549deb2dac54b8a8d162e2c5477a8a8d152e2dac69f85811bfe26dc5da8afb166a27b4294818718d6436462b87111cc62b9c5644ef59e7635e405a831f1de93d766d98f091b4e3d747848db31c123d6c59a8de916d638727aecb6b152e2cd45468e1d0b023b946738c7119bd382e6188fa91e4e27a47054bb5976a42ea69fcee519ce3bd66388cde9bd32c5c58a8de89a9336cc7848e091eb62cd458b8b151a921ce45b58ef520722d0c5a08db31e1238247ad8d490e7242142d08e831972023c59a81a71912369c5c08b7d17063a8c5eb8feb20de30c45518a8d1b720df46ff8ea1168a2d7c5b08b5d1cbe34fc1738c291f52394473789e90c7a362c6cd4d3fa0722ee457d8b35170636cc7848ea317ae335458b8b151a7e40847ae8d99148a3a5a69fcb3519aa2e0c58b8b151aa229146ca4ef59c3a37a6179888b1e4a375c6f44a459baa19fc68d8a011a1629145e94d499b663c246d38b351c123d6c7f58a8d1bfe2c5c58a8d4920722a8c5c18db31e123a8c5eb8db917022df45a18b411afa33246de890f1ff632bc3d88ef520dd35262da8df11aa237545008d0b17a62eb45da90ba9fd72d0c5a0841f1deb1ff474185a10476347470a8e8916ba2a1a705cdbd1ad5427e6338f74967330040098b3897eb36e45c08b7d11d22d4c82b4b399866217459c5085962e2c546da8c3b1bd316ec6fac2e51ca92a365468df515f637a48428b47168a2d043358b6b217632546b08bf50f7d42ee81c8b8116fa2e0c6d98f091d462f5c8378c311b7242ec6578cd8a17740e45b5866b166a2e045be8b831b663c247518bd720de30c457d8e091eb636e46a28cd521762cd46188db31e1238247ad8db919aa0bcc6928e5719b2332417385b51be2365440882591a3542ee70e8b6119b21ec41738cc90b6a37c46ca8d171882096468d86dd19d242ec7768c89166e3d745d94a8d9b663c247048f5b168a2d0463b8a8d10f6047c68e8f4d18d64362546cc3f1cc92d666d18b591c8d37d681c8db31e1237a48428b831d462f5c5c08b7d168a2d0458b8b1517a630ec800887b1baa35846a88c951be216d46648e5720de31dc61f8e64a1b3107c59a866b16d643647354e579b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc5a38b43162e2c5450f88e121023b947148b9d1992320463f806b1d023dd40908ee90db935266dc89891832318481084db1f1d2f565dc8d991c09395e81c8d23166237d47848db30b82337c7ac8e051aa22e0c7518bd71b7226245c08b7d1cae408482d84db1f1e306479d888b17a9395e6918b3118c23cec4458ee51b023322638cb6b1d0d2f567728d81199137d65dc8e0514f6366266fce051aa2348c6d98f0919be37d45398a83204242ec5b587e118c232fc79d888a9beb40e466f8c891c0a35446918b831b663c247518bd71b7226245c08b7d1bea348c5988cdf18c23cec4458ee51b0233226fad021212e31a479d823b1bea2d0c5a0898109523a0a6facee5199139b65b58e6c9dcb36cc7848d2321762cc458b8b150ca626dc63f8ee91dc93cee6d98f091a4642ec5988b17162a33a46888f3a9dcb1b747ba4cdfa07232247028d51170636cc7848ea317ae36e44c48b8116fa26943fe8cdf2041381681c8b171baa280458a8d0b175a36cc6be8b831e123a8c5eb85c117022df47028ee51eb2194c6648659112e41bc6fa8dbc9c0b36cc7848d2321762cc458b8dd514022c546858bd31c0a2c5c6ea8a01162a342c5d68bd502aa194c6644bd59a4a110436e8b831a462c5c6ea8a01162a342c5d68bd317aa194c6644e0598ce3442691cbb9162e348c6ae8dd514022c546858bad19aa36546f885b5151a2e7c7028bb920722e045be8b831b663c247518bd718e241bc66a8d231b2a2c5c6ae8dd514022c546858bad151a2e7c5898b0d18d6360c5e68dc31cae36cc2e08b13161a429c3c3902111f63d6272bce57177240e47848e0917022df45c18db31d462f5c638906f1a4635245468d5d1baa2e7c69f85c11eb6307c5614e5797722c5c6ae8dd514022c546858bad143636e437f8cd5207e3a5a702c6531991307e47087fd1eb137d658b8dd514022c546858bad1b720a9c59c4c7197722c5c6918d5d1baa280458a8d0b175a2a345cf8cd51b2a37c42da8c7102aa2ee46d98f091c123d6c6918d5d1a7e37d405a8dd7183d37d65dc90391b663c247048f5b162e348c6ae8dd514022c546858cb7175a2a345cf8cd51b2a37c42da8d7d1a7e2e0c7518bd71b720a9c4c485c117022df439c8df51c0a0ad46de8b391eb223ec72b4e0597722c5c6ae8dd514022c546858b6b175a286c6dc86ff19aa38145938e1d01923a5c5ce8c89210131c63298cc8983f2c5c6ea8a01162a342c5e982e50e7205c472a4e57a042322466fca83212d348e81c8d3f170636cc7848ea317ae2e045be8b17162a348c69f8cdf141a395a66fcd3f162a2c5c5d690011baa35446f885b5151a339c66f8b15162e2eb480089b718d63c245468ce7183e31c46238ee90a52061c39d8ea71c122e0c5898d491c8e2a1c62b8c7516aa122c7cb8c7f1cc5337e2f48cc89a4741bc69189b7175a30ec800887b1baa35446f885b51afa369c61882e71b722d145a08cd9192a27a466f4d23941a36cc7848d231b4d41e661882e707163ea2691cc3105ce348a66fcd611b79395e5468db31e12382472b8cdf1baa35446f885b508663d6c2ed8cc89caf36cc7848da71b663c247048f5b151a2d145a08e57198241e465c8a8d1b663c246dc89890b822c4c58683310ffa3d6419d82f90d3a2e7c6ea8d512012408272bc43319be37546a88df10b6a35f46648d23187236f461f8d0910f636d44fe8d87162e2c5463f82f91a0e2f4c17282b51cb542b653b90ac9a4733646dc5079951a41e417c8b9e9f7f3efc72350799baa35446f885b520f210cc66450799e1238246d98d4915863d6a832cc7516ce407a561c15516d62c5c58a8df51d162d745af8a870db636d461d81711ca937d658b8b1505e6222c7928dd702e237d2638ccc11baa354453f8db31b7226242e08b13161a32e419887fd20423d64804d0091f1d307e58a8b17175a40046ea8d51183e308c5f39021162a2c5c4db8ee90a523a9c7848e09170635246384c47962e2c5477485291d4e2e0c7058b5518ea311a705c7a50bb62a1a638c3311c8e2a1c63a87a516a934fe81c8b8116fa2e0c6d98f091d462f5c69f906f151a31c466f8dd51aa237c42da8e0b19ce10cc5614c71a0722ee45c08b7d170636cc7848ea317ae34fc8378a8d19aa2c5c58a8d951aba37c46ea85b51402342c5cf8bad0ca619646644e0b951a337c6ea8d511be2382c2da4cdf962e2c545008d0b173e0be45d64ac38cb23322673cd87162e2c544db8bf59d262eb2705c5e90cb2332269fd0391772329c5468b831b663c247518bd71b720df42e08d87162e2c5469f8bb9194e2a347848db9054e36cc2e08e0b1be216d46be8bf5185235746ea8b9f19ce3d6459c8dbd112e194c6644bf5977236cc6538e0b1be216d47848bf5207236cc6538b831e123a8c5eb8ac31b4d2fd66ae8bf51862369a5fad0391b6635f46bb8ca717063c247518bd71b720df415385c117022df47728f5916722d4c5fa8dbd198a38d4665864d0302362a69fc9b7175a40047498dd51aa235746f88c290b6a35f42f48cc90f96225c7ac8dbd186634fc66f8e6e9a7f2e045be88e9138a415a66fc2e71b4d339e3e5865319913f8e53d8a1b1b721bfc5898b0d1fc537fe38a8bce9dcb2a346ea8b9f0ca61f2c6644e0ba0722e0c6d98f091d462f5c66a8d951586369a546d0391706) (ReplayFast.packedGroup 6 0x31cc635830116b142ee5d48b491eb53b8669c81571752335c7b3903920060f5c6bb8dfd0fb23f446be85b51be232248658d1696fb34e45d4903920060f5c6bb8fd91a69314e5888b0f18a536ce7e88a009c0b055c5d48f3b1c0a3c2469c8db302ae2ea481c84f71d462e0c6f78433200633441eb8d7716fa3d647568ee114c20c047ad896b0ace107c5438db90db635ac68e90bf2176342c5948e889dc33c240ab8ba9170636cc75184f7198a37bc6688b7d1eb23ab481c900307ae10cc4fe89fb184629f452d8dfd0fb23d540a98c2b1f16408c77088691f66350475e8bfd1e0230bc61b8dcd09fe31ac3f08ded1eca4042702c9fb184629f452d81571bfa1f6481c88a518563e945118ed1154a33ac6448baa9e773c24549903399a240cc7ad50bb9aee35ac6868765173536e64c08f6497032ff47804b7d93fa27ec6118a7d02ae40e47aa8bdd058a097475e4ee1986a2a844fe89fb184629f46fe87d902ae40e47aa8f8b1dc221a42f68ebc97072e0c5eb4ea396f22dec6f78bd69b6737f43ec8c2314fa32245d54b83969e3d6a7f1c2f52009348e39c84d710222cc46c08cfb99f6346a66acab316a62ea48014b4595162a4426f4d459ac22a365598ab720ad36a669a8a0114fe0b9c6148bd905f2424a64dcb6902fa2ccc65f50198db6003c1868c6516663e0c7248b230f4a3e02733c87b0562399a704ce09169e302480c8a931ad23f848014a298ea22ffc7014a5d9d2e3654681902098133c245a78b491a822e845f18cd09faf0cf40648e8a97372e7c80082f9043a2e6a6b9cd391be235448388a011a6a2e7c17c821d1ae52c6e51c8b1aa02b2ac455990149d3f20445968e9e9887310c7eb4df7990632cc6fb4ffd950615447fe5091986206cc8484dff943a37fa5fcca7917f131265128bfb18913c7e6338b2f1e3d424e5f59092999b28f46664fc1955a3f027cdcc091f353ebe52e8fae9f8b28a47e24fb3955a3eca7d3caad1f4d3ee65148fb89f632c0c7d84af995f2326a650ca8f155632827adce091b523d6a668cda90b813d7e7af8cd097e71c6c5f9506589fe419266dcb2f19b542e650f90b89b7732646dd4dff97fe37fa5e7cbff179d420650f90809b032cc46c04d13954a344a52cc3f914b1408e53c902299e310dc678506ba0d61aea827ca25209d2cee38d8b3a9fab2cb47ea4fff9a6a3ffa820cd3520813d965b58d390cb21e345bf8d0b1726365c63a8f650a52183c7034b938f1a08640dd8e8b17262a1a685c78d12d6159c7458d1f150d3d8e74c8f631779411e38a8ec0a0e341c466b4bbb96022c0c5dd4d559baa35545d04b4b9e122d2c5a79046a04f37542e09027199e36a258acbef15ba37c46ca4bef945a37c46ca8e0097730f5c6cd4e099c123c2669c8f089f9b155483a4d03984e06546814f63960e3d8a7f7c4371fdd3eee52e8fba9407309c7c550759332427a859cc07216541b66a7878d0e3641b283ccaa320f12fce6398b69203d35866b08a9317e6409c83a8a02a00735845014cc19982400a6c4cd6114720b146c450319ac2197c6c490311eb12e866b08ba0a0733f3481c4b199ac22c62755cd611d553c6e6b08f1a9ec733047b14d5d977235725c2cd6117093ad66b08eb49d6f358475b4ef39ac23bca757cd611d5d2ef65de8bee9dd735847754dd59ac22fca74bcbb91d2d36665dc8d9897af2f5c81c4b179ac213b2586c25d058a3f42589c25d1fa13fde0be8bc4a0a740e48298bd6a0d741ac0be808d1fed41f65588ab51fbd3f4e4f48fd29ac33584644907c9ac335842da8df11aa22c4c5868b171baa280458a8d0b175a2a345cf8d45168a2ecc8538cd51a463f8c68b4d23a072348c5c18db31e123a8c5eb8b7d162635842da8df11aa22c345468dd5173e35145a28bb3214e2e046dc89891506425c63485c1193e23847ac8b3121763cec5b587fd111632fa5a2cc89168a327c5468d610b6a37c46a88dd5173e2c5c5008b151a162eb466a8fe31a2d2d165a28c89162e35842da8df11aa237545008b151a162eb45468b9f19aa3f8c68b4b459a4631845968a8d1ac216d46f88d511baa2e7c7848db30b8242ec79d8b6b111632fc4d288e11eb1369e3078e069ac335846d98da71992348c7848e09032e3d6a6b0cd2318fe358481c8db31b4e33245c08b7d17063c247518bd7168a41bc32c8e05151a339c6928441162e361c58a89fd1a0e2f4c7048b411b660b947ad4d619662427a5a2ce051b4e2a346738db31e1236e41538d7d168a36f4692844119922c5c6c38b1513fa341c5e98e090b822ce47ac87cb16820b947ad4b419b4e332463f8e5b07f639525a2c6dd19ba369c6648b451682225c15a8d609b4f36cc7848da720722e045be8b831b663c247518bd71d4a41bc6918a8d1c0a339c6338c7f162e361c58a89fd1a0e2f4c6be8e091eb623b44088f770dba337466f8dbd187240e46d98d7d151a38146dc8ce717022df45c18f091d462f5c752906f1a4638247ad88ed18fe319c58b8d87162a27f46838bd310223ddc36e8cdd19be36f415385c11e4e18c45988f5d1eb20c043f08fea99bf2d145a08c3f18ee05047324ea5951a38146738a0d1b723a946d98da71e113dbe63e8f6ea08731a463a90429c0b32246d98f091a4638146a885c119be3d646fa8e571972352479d827117aa42ec5988d7d1b72)) (q (ReplayFast.packedGroup 6 0x55c5d48f3b170633ac55f8bc51dc22dbc81c900307ae35dc6be85b51c0a334479584691bfa1f6427b8153114a30ac5f28f09158a32246758157175233446fe87d91e5641947ac8dbf183230447d98d3902ae2ea479d8b83157e2f1438d8c7316de2dec5398aa107f616fc59d8fa10b0214a47b68e871c922d7479f4aa194e6299c0ab8ba91e762e0c55f8bc50e3631cc6fe879b197e2fcc2c08ca71b4232a48078ec915413ece7c68483154228947d94dbf9e12055c5d48cd120ca3d6479d8b8319d62afc5e2871b18e62b146448b6f1bfa1e6c3ec8f8f1f2229cc2418ad5154225846358e3b1c5e329c64f901e97cb37346138be51b7e3e445328a6714e62a0c241856115aa2a847dc8b810f3631244b08ec91c762ff42738c7f03512e067ac846f11961f8465f8581194a36844db8c1b170136fe7848ac51912055c5d48f3b170633ac55f8bc516de33447aa88a91bfa1f6481c8f2b114a309c5f28f9114ce29cc2418ad1154239446df8c1b1d8a32a44b08f5911961f846d090b0994b37c42c08d1719a53ece4b08ec4a0cb055c5d48f3b170633ac55f8bc51e662b1669c8f0919123b840ab8ba91e762e0c675903920060f5c6bb8d7d0b6a37c47028cd11eaa22a46fe87d909ee32bc6fc905d1b9a309c7c88ad11ca230c46a0835117912f765988bc89e6731ac6398b6f04c611bc81d85290602391a770cf0902ae2ea427b8f3b170633ac6fe87d91a06373481c8c6b1dc237e466888a51cc23d6465c8abf178a31cc7998f0902ae2ea479d8b8319d62afc5e28ee116d2334445290391cc23d6465c84f71bfa1f646818dcd18e614a42378da09e670c047234adf95be3442770cceb1bfa1f640868a7919123e32675c15717523cec81c8b831bfa1f644528def19d63b847998bdd158a419478481571bf22ea466880bd1f663d62832caa11912283a5eecd391e122f745508a4302ae2ea479d903920060f5c6bb8d7d0b6a38147998c6b170637bc6688df920ca0b145c98f58a0cb2f745508d391e12055c5d48cd1114a3cec81c8dfd0fb23b845078e611eb23ccc6fc8b831bde290c702900307ae35dc6be85b518d62e4e69c83010f1a2dfc5b587e1161a256c5c98b151b2e2cc48324bdd9e123ccc7708a7902ae2ea479d9039114a33ac5c18def19a237f47aa8bdd1e12055c5d48f3b1e662e0c6f78cd104ba3d641648f5b0ace107c4b58ca51e12055c5d48f3b170637bc7998cd104ba3d64164888b1c2a0c045434ca596d63b8a5eecdf91f663d645d18bdd1826304476f8a6f1d9137e65d4841f1eb53ece0ab8ba916d63d6c678c2c90ace25ac771888b1c2a0c045434e199b2a29ae5988d109dc71f847454ac198262b047c54f339dc229e40ab8ba91e7640e44528ceb170637f43ec84f71e66054c615905d1b9a408c6138c2f17ca3ee47c58a4f1542291c5248f0114d63b8a550cd3902ae2ea481c900307ae35dc6be85b51be235445be88a51b663c2a770cf09190e055c5d48f3b207222946758b831d46400c1eb8cd116fa37f427b8f3318563e945528ee11d422a847708ea102ae2ea479d9039114a33ac6788e18954341746e690c3184e30bc6cd8aa1167a3d64654878901063ecc6fc84e71f5a3b5a6fccf0902ae2ea481c900307ae3a846cd8cd11eb23ecc6fc8d771eaa22a40288d6b1cee229c15a8ca50c7a3ce4728888b195e30dc6a08b6d18fa3884306811f1a3130de657815717523cec5c18dfd180e3b445398b6b1d5a32fa7d9cdf902ae2ea481c900307ae35dc79d8b831eaa22a47998dfd1cde3d6c76b8caf0f62301c6b58ed102aa0ad45b58ead14e632fc4458dd71e7212547294df982ae2ea481c900307ae35dc79d8f5511523ccc65383cb1cde35ac3d88ed699e33c240ab8ba919a240e480183d71e762e0c799830102823d646cd8ba319e1386669c8157175240e480183d71aee35f42da8df11c32335c68b8f669c3334e40ab8ba92072400c1eb8d771afa16d46f88e191446345c6484e1982ae2ea479d9039114a33ac5528dfd16fa3e940a98c2b1c3229cc6fc8c051a2e324270ccd391c32055c5d48c6b03ea3cec5c18def0f1a2dac81c88a519d62a946fe8b7d1f4a2dfc6158d17192230147688a83173e19ac78f9065161a3bc436e4e199c0a2f22648c9b718a641048024ee19a7236148664db3946a36ca550caa502ae2ea479d8b831e662e8c32a8ee2a1531f845b58ba91eb62c3620f8d0a9c0b3c240ab8ba919a240e479d8b831bfa1f6479988a514fa308c7028f5b1dae2c346e790a91eb2322482c8f8f1bde33ac82e8aa1186a107c0ab8ba92072400c1eb8d771e6636e46b5864303663eb2854cd391c0a2c3462989b72082055c5d48f3b2072400c1eb8d771afa16d46f88d51184629f45c190a917b92c3669c8f0902ae2ea479d903920060f5c6bb8d7d0b6a37c46a88c2314fa33445c18b0d1a72335c0ab8ba91e763ccc76b8f5b2072400c1eb8d771afa16d46f88d511c0a26dc6118a7d17063d544548dfd0fb213dc7708a2d1b8640d42948c91157e2f145ac905d1b9a3e2c61882e715a23942648cd3902ae2ea470289b719ae3cec81c900307ae35dc6be85b51be235447708a2d1b8640d45c18def093e32240ab8ba91eb6308c53e8f3b170637f43ec8f8f1f1232e482e8c9112d6159c70c4b0d9eb22c345ee4b5984c6) (ReplayFast.packedGroup 6 0x16d46f88d51181e36cc25c8a7917062df481c8ba318923e3c7c68a3f1826043476d4a0397523cec5c184f71b9a41745014c0f8972303c6448db0981f303c53c90a917523cec5c18c0f20ba33445d18f59097229e46118c89175637bc5d483010fc22dac5868f5aa15332245d48f3b170641746688ba31eb232e48548f5b183237e45d48f3b1f420f5c6bb8d7d0b6a2e0c5f78b29166233c47b58bc508de3454639903b0f4a14a47244bef9f420f5c6bb8d7d0b6a346436d8d4b17de31fc84f4bef911a2fba854cba91e762e0c82e8cd117463d6425c8bab1bde0c048544d1986022ea479d8b8316b234645434fbb97523cec7d083d71aee35f42da8df1170626dc7708f5b1f7637e45b58cf09f772f146378b6916b21b6c29481bb1a3a3eea607c4b9191229e45d48f3b170613dc7c78f8d1a2604347518cc4974f2ea479d903912c20974570509b9dce337484d4cb39752148427b8f3b1706397c7518cc5185e2a9472b8e2b1afd3bd627b8ba91e762e0c72f8ea3198a30bc5528e57138a195476f8e2b1afd397e72b8e5f0dfa39dc6bf4ad1936e3b8272fcba919a2397c5688ef5196637a472b8b7d0c4e103c4748ac7174e303c6068c29159e2b343268d7f154606cc7da8fc7066e11fc4a686b91c5a38f450a8f930106241c7688e230ab239f272fcf5915a23e841eb8d7711f62efc6a1888d12b64012568cef51752395c65b8f3b170641746138e5115a235fc55181b31f6a12e46448f909deb30c46bf4c4786a22cc465f4de99e662da46bf8f331cae2a8c6f48c471de937a60d98c311cae2a8c7da84b91a061bf45d48f5b1e6631bc7528de9188e2b1a6f4cff716663e841eb8d771afa16d46f88c1918523084770827b2096350c68a84f517ef3dcc842c6dd06f634941798fba9deb2ea479d8ea31cae3bd48428bf71cae1bf473b8d7e97ef2fdc5638c311afd2fde59889b70a422da472b8ba91e763a8c6378fa107ae35dc6688b83182630646bf8aa31f6a3d6c23f827b1a221b741bd8d2505e63eec65c8ff71d5a2efc7ac8d43081e322460f4fbb84f62cc46208cbf1f762fda73bcaa31ced42165d48f3b1f420f5c6bb8d7d0b6a37c47518e57136e10cc6ca8f6b1dea412c5df4ef5996e2ea479d8b831a0641745ea500998c22cc45b4835118f2344436e8da10652381a752cfa107ae35dc5df8f711d492b1e7378ac71c6d3e5e5ec9092988f2ea479d8cd10c4e3d647518fa107ae35dc6238f971a862efc68184b91cee35fa7cbc88d12b64012623cba919a2189c47d8f5897f731ec4298da09cef30c40d98fb4980f2a246038ba91e7619346bf8c311f6a39bc6a489e917f639da561cc3107163ed2603cc071afd307e7188e4112c2185c6e04d3f9f420f5c6bb8c6518d22efc7b5504b8b06367a784d04b1e11435669c90d49fb334e47ec4fe79a723f9a6d5cd391b553a7674e8f089ee334e47b84bbf9a722efa622cd39188942f669c90bca17f34e485f50d19a72434259fcd39167d435e69c90d6a10734e48414b4d9a722d3281acd39206940be69c902ea05334e48144d319a623c226bccd391af13d667ac8f089afb34e46be4eb39a723aca6cbcd391b2d3bc669c8ef09e9734e47a54b559a722d52753cd391d4d35066a08f08987734e461d4cc99a723322774cd391dd1361669c8d849a1f34e46874fbd988231645818fbc9d4b350c7d28ea49d032dbc6d04ee599fe350c6e04fb19f623bba5a1cba90e723d6a5a3c85d1c692f563ec8f53184e39bc6188d7e9a933c0472889571f71363e5d48f3b1b1e2e0a72bc7b11afd37d66a18feb9f4a401250ec2e71afd3cc67848ba919a23cec5c184f718f231cc6a082e71b99369e5b68c751b4d361e69c8d8714f23e841eb8d771afa16d46f88d511e623cd47148a0f143a2b1266fcd391f420f5c6bb8d7d0b6a37c46a88f691d322df417c821d21253c9669c8f249d4b3d9c8028b4199ae41026c3cd391f420f5c6bb8d7d0b6a37c46a8847519cf0fe4562501184f63d6a6f6cf5b1a33159c5e24e219a723e841eb8d771afa16d46f88d511ed23a645be85870ca6424a61bcd391f420f5c6bb8d7d0b6a37c46a88f691d322e7c5f18f2b21632c447498bd298930b1450750179a72281c68690bf202d3c965858b091e492e0669c8b11161e3c926c7c71b1b1d3fde5d48f3b170602347fb4a658e2a1e1c6e04ec985ce2d2a79fcbfd04ba417a6aacf6d1aa940ce8198f089edb3c2455990329aff3c245d490bb19a2350255ccd3915722a4c6f88d551afd3e865d4903920053b866ca8f6719ae3b848208adc954328bc51a8ac49f6734e46ae9025162a400c6bfcd7f0b692f5e35d8f3b17ad36fe69c8bbea0cb128c21790049feb3fd47844ba1956637f45d05049a0923c225f2cd391af92f8e8388b9e95671aec5598ab717c62dec5bf90569bfb1aec6e88dd517c62dec5bf8d449e572c3c5848d599ab241c2702cd391b0a354c6e74f33956a2afc730cba9178a2e0a5e5cd390fc22dac5bd88cb08de3e7468e8f4b197e2d5c5e54ee19b2a2fbc7b38b11161e335c80b4bbb9a721b741bd8eed1b5a2bdc5dd8ee8958b3f448208bcd1b863e965888b0f202d2f1e4db8fd118a641045e34ed19f4a3b42675cf0902ae2ea479d8b8319d62afc5e2903919a222945628ee11cc241747998f589dc334e47848ac51912))) (q (q (ReplayFast.packedGroup 6 0x37345d184a7218621748078ea296072ea479d8b8316522e8c6d98a030fb23d4c79a814b09ee373475f8fa107ae35dc6be85b51be240e45208a2512c209748278efb182a300c5fe8b3d136e38146628abb1d4231bc5b48de91a92366c6b58ee118f6225c5a1899918822cc46338f750dba352c81a8eef10062c0c7cd8e631dd61fbc0b58af317752ca66d98ba91e762e0c59490a9175233447ac8a4120ba3eec75f8ba919a23d64854830118d63a8481d8bfd1bf2303c5128e470a5234646448efaa0bb22347f34b29a0ba2ca268ccba91e762e0c27b8ca90bda2cec6624fbb975233447ac8df9181e36cc4db8fbb1a32337c0038b811b7142a65d48cd11eb23afc6d98f3b17062df481c8eff148642a465c905d1b722fa45be8db31d7e40e477f8df905f231ac8574be99f7636cc66f50a996fa36cc75f90391dfe2ea46688f591652363c6fc90a917d20be463590ae97d32df46d98ebf20723bfc5218db8a0773bdc77c8fa107ae2ea479d8b8309ee31dc6398d9b198a3fb60098c01202936e67d083d71aee35f42da8df11aa2256c2f38be2a1532ea46fc8d8f16fa36cc75f90391dfe290c79d8fa107ae35dc6be85b51be235447b48e99136e38148498ea118d642a45d48f3b1bf22e0c6dc8d8f16d23fb4237903a9fdb363c63984a91bf214a46358e469b7336e45e250a99ad642a47518b6918e63fb45f482ed14863e841eb8d771afa16d46f88d51193e1bec3b28cf517c622dc6c383a91c652fa65f48be3166a0c045f950a998d62ea47028ea11d7e3cec5c184f7178a331455290a906021f846754be990d229e450f827308ea42dc5f48f8c99d737e46c78ba91c8e1b6c68e8e8912d63d6a7f6d029057e3e726d9cfa107ae35dc6be85b51be235445178db296532ca45518d7e9653280c1878f3509ee2ea479d8b831b9a33447ac8ebf20722ca47f687d91ea6052c6a490bb1bd23ccc5218ba919a23d6475f8f5b1a8230c467589b707163ed46578b6918de3e841eb8d771afa16d48418ba91e762e0c7568fa107ae35dc598881119f635ac8428d5aa107256c58a4ceb97523d6c5b48f3b17063ab47d083d71aee35f42da8df1202e3b846b58b3104f6260465f82f31a4a41d27f6cea31bde2aec7f690c3185e33ac6598a2319520c3c53190831f420f5c6bb8ea11ad6366c1e58ebf13022d0c5d48f3b17063ab46bf8f5b071625ac7da82e719563a24172888b1a3a375c2d08e551d062b8c5ca8f40a107361485f8cff1a86079c85b9065173d33ae6138a7919d63e841eb8d771afa16d46f88d511ed23a645be89b71c0a424c8418ebf1cae39dc6bf50839ad6420c5988ba91e762e0c7568b431b020bcc6929074a1073b845ec82e71afd2ca650184f717523cec5c18dcd19a23d6475f8ef71df22df481c8eff16523ccc6f49083149a37a43ec8f531ea2052c6138ebf1afe0b9c6188c071ca129365268c1b18f2350476d8a25061e3d5c79689f917fa3b1449783f91c353b6e4db8edb13d228a45ff907e949b420c7998f2d08de2932594cba91e762e0c81c8ea3157617b47f64e899d122ca47454cf99b0235d467c4cab96862ea479d8b831d5a3e841eb8d771afa16d46f88ee1166236041798d2520e935266138ebf14f233ac6158ba91e763e841eb8d771afa16d46f88d511ed23a645be8a5b1afe0b9c6188bd91a92305e505909299f72cc44c084d719f632fa83fc4f919423a3a524cb6917523cec5c18ead188e2922526cb6917523cec5c18ead1b421604526907f14932cc45e54a4d944a3e841eb8d771afa16d46f88ee1136e2ff46448ec4a107420c6188d7ea1072ea479d8b831d5a3ccc5b48ca90ea237a476d8ad715b2420c4db8c05149a292408687d91ea60c3c5318f350296309c75f8c2b1f420f5c6bb8c171a923ee465789571c6a329c6558ba91e762e0c7568fa107ae3cc463d8d9b1eb63a846f98d851a464072655cda10df216047718cb11c4a32ac74184a313021bec6b58df319ea42045a6507f8fc2311a841ca411f420f5c8418b1920fe3a8276dcba91e762e0c7568fa107ae35dc80b8ea11ad637ec6cd4a0389ee2ea479d8b831b9a309c75f8a7916fa40e45018d031f1e21a455d8eff154a30bc5248efc9f8b11bc74050a99f420f5c5d48f3b170613dc60d8c7718e6366c66284371df9303e5d48f3b17060b241318bc49a332ea468c8f5a9d7f3afc6c78df91f420f5c6bb8d7d0b6a37c46a88c0f1b662df481c90a91f8a21a47e88ac515ae2b645cd821b1db53f168548c23097229e46448f889d7f2ea479d8fa107ae35dc6be85b51be235446078db3097229e46158b8316fa40e427b8dcd20ba280c6138d03204621a47518bc71d7e33146028fc5185e282c60b4edb85ea2c5a854cba91e763e841eb8d771afa16d46f88d51181e2e0c8548edb021a21a46f78bc71b822b143298d431b2a33fc6338d8520c235aa76dcba919a2322476d8f59181e12e453c8fa107ae35dc6be85b51be235447c48a03183242bc6e08ac51b2a2cc46888d4b1eb61b6c68c50af86022ea479d8b83148642bc7d083d71aee35f42da8b92a15f2f146398b691c8e42bc29450a9975233446448edb1eb2303c8548a431f420f5c6bb8d7d0b6a37c46a88bef8bce256c5f150a99f420f5c6bb8d7d0b6a37c46a88fd10bce2e7a76dcba91e763e841eb8d771afa) (ReplayFast.packedGroup 6 0x30a46d98fa107ae35dc6be85b51be235447b48e9916fa39dc21981531f2d29260ba8cbe9bd32ea479d8fa107ae35dc7518de9149228747b08d6b17523d6c5248a1d1f6626d46578b6916f631bc5d38fa107ae35dc79d8cd1170643547d083d7149228745d48f5b1aee35f42da8df117ee3fdc5998a49195e31848428c7f1ee92fde6ca904aa1ab3a945df8f711ed6310459884d71022346c86a86dd210a3ab47ac903d173e33cc0a78faf1dd942165b48c6f21093d865d38d851a1e3d845fb4c1f9022346a7d9ca49143a32bc5d48f3b1d4637a45bd8ba71f420f5c6bb8cd11df23ecc7ac88e9183e2fdc7508d6b214a2ea46688a49183e3cec7518de91f420f5c6bb8a1d17ee35ac7fb8ea11f663d6477c8caf1afa16d46f88fab1b362ce44db90bf1dc142967528bbf1ee226dc7b58b391662344486884d71b3634944018f5b05ca42f45cf90a5194e1a946ce8e12983f2ea479d8ea319a23ecc7ac8ef9149228746578de91f420f5c6bb8d7d0b6a37c460f8ff718c23dac7708cff136e361459c8ea11ad63eac6cd4c1f949228745d38fa107ae35dc5df8c671ed542965d38fa107ae35dc5df8d431b662df481c90a511c240f48338c1e9f5b2ba48604fb3949228745d38fa107ae35dc7d98c63177e319c7b54fb397523cec5c18ead149228746578ea31bd22da47d083d71aee2fdc6b5898115be326c1798d251f6529265248aa31afd29265d48f3b1d4637a47d083d71aee29247fb8fad1c0a3a846b58b431df6366c7d5cc7b16d2055430d8faa9df73bec5d48cd1186642ec6a089e91f693eb677d8ac31afd3eae64d8d1d1f39292677d8ba71d4a26dc5618d7e9df72e9c7d083d71aee35f40a98efb18c62efc5d98c5d18ce34bc8568f6a9df72ea479d8ea30dfa334477d8f59136a054c6f48db31f420f5c6bb8d7d0b6a37c46a88f691d322df481c8a4914b629dc61490ad17b235fc8498a0b141a30c47d58fad158e3ee442e8f3715123c2c5218b511fee367c6a18cff1b0a3a846b58dfb1b352d465d38fa107ae35dc6be8ea517663dc456c8ff105ea2e6a524cba71f420f5c6bb8bf71ad629247fb8bbf1ee2350c81e8b9f04360bd48024a4996862e9c7d083d71aee35f42da8df11492335c7b88f67217e3652524cb4317ee3a845b48ba71f420f5c6bb8a49177e2b7c6a18b50a07b2e9c75289b714463e841eb8d77177e350c53d88e114ca40f47148da51b8129265a18fa107ae35dc6be85b51be242fc6ca904a96a3113c0358b9f19ea299484050bf966641d469282f31b01313e67f8d4320952fde5d48b6918de2e9c6c290171a1e2ccc7fb8bf69df72ea45b48c6f174e3cec5c18ead1df6361480b8d0f1666313c5fb8efb174e36cc66f90be97ef40747ad881104f62fda627cba718c6343a77dc15317523cec7518de9174e3e841eb8d771afa35ac77d8c4f215a318c5d98b509df72ea479d8ea31bd23e841eb8d771ad626045a18b831d5a2da477d8adf19360bcc6928fb2989f313c5d489811e762e0c7568b69174e3e841eb8d7718c62efc7b58a490b0211bc6d04fb396662ea43a687c31f6631fc7ba4adf974e3e841eb8d771d4a2efc7b58b3115bd3bee5d48b431e762e0c7568ba71f420f5c6bb8d7d18fe23ec7528bb31ee22b6467f8d43173637dc2428fe29e6b260468e8db51dc62d7c72a50bf9a1e42fc0d38b9e9dfb30bc77e4ebf831e3dda81eca6520792ca66b58f6b1407361467f4a519c62294471e4b1b9c8e2e347354ba7974e2c6c5018d8f1bf22ea479d8b8316522e8c75f8db31f420f5c5be903909ee3cd477d8f3516362ea479d8b8316522e8c75f903915762ca416288691486027458d8a031b1e37e45d48f3b17062e8c7d083d71aee35f42da8df11aa23ccc807861716d2329c7178e0d193e38945948c9f14063ccc55f8d8f1bf232b45d48fa107ae32c47448f5b0b02222c10c8b3b1bae38546728f15150e122c5b18dd308ee0fcc1948c9d1fce394c84c4e259c4a32d454386db0a52347459d8cbf166a0fcc5f14abb95762cf461a8d7e9df73bfc512825d1df6413c60a8bfd167a38146358cc51d4231cc6cd81411c8e14a430d8b3a974f2ea479d8b8316522e8c75f8db316fa40e46248ba71dfd2c6e5018d8f1bf22ea479d8b8316522e8c75f8db316fa40e427b8ca90caa1fe44b08cc51dfe31cc59d8c49058a2c6c2948ca718d6391a501cba91e762e0c5948ba31d7e36cc5be903909ee3734501814b061e1f645318f571ea62c0c77f90c313f2288c6438ba50caa1fe455d8cb3216e352470d4ba596522ea479d8b83174613dc6e68db31406321c4fc8f35013a1f647a9830f1eae052c75f8daf1bd2352430b8e0d1c35430e5d48e051d423e841eb8b291e762e0c5d18db314063cd45be8ebf20722c0c77f90c31b3635dc6be85b51be235447b48e9921260bb44db82c50fb23d4c0a584f71b9a30fc5d286550ff22aec58d8de91c212e965d48f3b17062ca45d18db314063afc81c8ba5175238147508fa107ae2ca479d8b83174636cc5018f3516fa3afc81c8b031dfe430c6cd8c3f1aee35f42da8df11aa23da474c909305da26dc162809d0fb23d4c0a584f71b9a37a4708900e9b5f2ea479d8b8320722e967518ba5157538466a48e111ad6329c7708c85168626645988c671b5e398a861c2c5013a13dc5d48f3b1706)) (q (ReplayFast.packedGroup 6 0x35b45118ef7152635fc37f8a4105ea256c6e08b9f1d3a238485b4ef79fce2b7479f888d13fd37a63298b9e9adb36148664adf9b0a33fc6a1904aa0af2a645eb8ab5156218a42e29056972f2ad45588a9917ae2e5c6398c75198a4124665856715be2a1a5cbce4715bf329c7508a931aaa0f5c6bb8d7f054e2aac180865902823a746b58d9b121e129c6944ea589fe107c8244c25a02e26246124d7996222c3c6bc4ba796222c3c61d4af795ee2bcc7764eab95ae2b647554c9b969e2da66aa8bc59bfa3d6a5d0cfa11aaa2a4c8488e09174237445c18fe11ba93d264fc8f6719ae32425fac9b716222c3c5fa4d3f9baa372c6e38cca9bdb176c3548ba11eb529ae6f8901702ae350c6ca90ad1a2936c680b89891b61431e60e81ff218d405e5d48f3b1706405c6fc8d8f14d634746f68d3f0a523d245e28b691676326c6f68ba71f420f5c6bb8ea515b23dc456f8b351735326e2df8cbe9e932b7c7d083d71aee2e9c6f68f711d4a2b647a48b3517353d265d48f4912d63d6a7a4ca6b1a3a405c6c78df916d63a1a6f6d01717522ccc5358d1d1b1e37e479d8b831bda2f147ad896b16d63a1a6f6d01718ca37b47a48a6a9bdb2ccc5358d1d202e363c6fc8b6b197d29ae56f8ba9202e363c6fc8f3b1f420f5c6bb8d7d0b6a2e0c00786db14d61b6c56f9017174e3e841eb8d771bda1b6c0078ba9202e363c6fc8f3b17062cdc5998c651f06326c5e28b99172e39245b5817518aa35b47434ded9d4a343c4db8c6b1bda19642198d6a94d734fc59b8b3318ca3e0c5918c9b178a2e645cb8e891c922dac1798c551e522bf457d8d729a7f2b7c80b8ba71f420f5c6bb8ea51a1e26dc6358ded0cb210cc6b54adf974e3e841eb8d771afa16d46f88d5115be34fc7b885830ca241c269fd017174e2ea46c78fa107ae35dc69f8c9b177e29ac7b590851eb534fe80b8ba71a7e2ea46c78df91e762e0c5e28de909ee2ea479d8b83198a405c5d38fa107ae334477b81551b663e841eb8d77189e36146b5866b1c422e7a77bcea51a1e26dc750830102823d646cd8ef7136a40f43358b9e9bd337b436d80071a9634746b88a6b166637a47c14adfa02e363c6fc8adf1a9634745358b3316d632fa56fd017174e34fc6c78df915be2ea479d8b83001e38ac5e29017174e34fc36d8ded1b1e37e47d083d71aee35f42da8df116663e0c4028b991b3e3a246ca82f31a4a1e5c7ba4adf96d62b7a715d017174e34fc6c78df916d2326c56f4f499666405c5b48d8f1bf234747a48e871dbf31cc5bc85bf067a2cec7be852916ba39226f4cb9918e129ae80b8ba71a7e37e47d083d71aee3a945df8a6b1ed5326e80b8c651b1e37e46398c9b17523d6c80b8c7316d22de45998d8f1bf22d747438d1d2031326e72486db0a52347459d85bf193537b65d490171b1e37e479d8b831c8e2a1c6398deca02f2e9c80b8d85189e343a80bd017136e13dc5d48f3b170637346f48cc5185e2a947d083d71aee334476f8e2b174e3e841eb8d771fda3dac47d8bbe9dbf3d6432a89c51dbe2cf465981551ad52cf6715901717523cec5c184f71b9a37a45e28ba71f420f5c6bb8d7d0b6a37c459e8f671a8636545df8b311df2319c7fb8d111a96349400782f31f062e647444b3d99ae13dc5d48f3b1706373480b8de9198a195461789c5167a40544da8ba71f420f5c6bb8ac3136e288c6448651179a2ff46e24ac3977e40f46a18b9f04360bd48024e2ba02a054c27b8ba91e762e0c6e68e2b1afd3fb65d48f3b170613dc6e68de9178a319c7f6896b1eb53fb65d48ef916623cec5c18ead202e2e9c6d98fa107ae35dc6888d2505e623ec7448f7113021d946b58e21173d3be65d490109def3bdc77c8feca02b405c4db84f717523cec5c18dcd1bd233145529015143a2b0c6bf5015a02e26dc5d38db31f420f5c6bb8d7d0b6a2df481c901517fa3bfc5218fb51752334427b8f3b170637346f48cc514ae3d6480b89b7202a30047d083d716fa36cc81c8bfd1dfe290c67c8ea11b36089456c8ad71662230463390131cae39dc6a08351213e1b746a58ee719ba3bac40180f719453ed67b58b150ca22efa67ccba71b0a313c68750159752334427b8f3b170637346f48cc514ae3d6477b8ef9202e26dc50690152026395c73b86531a8223ec5d48b671e762e0c7568ba71f420f5c6bb8bbf1ee23dac5cf8c6706a21d9456f501397523cec5c18cd109ee37346f48cc514ae3d647569017174e3e841eb8d7720263d6c47d8bbf1a1e3dac6b5898119f136ee6bb8ea11ad6366c4c08dba94af2a9452b501789ee2ea479d8b831b9a37a45d38ea5202e2ea479d8b83178a31847fb8b3317523d6c4b5827b16d63a1c1798d2518fe3dd280bd0171d423e841eb8ba919a235dc6be85b51e7637c477090bb1a8213dc5c18de9198a30bc50e8aa51c56054c7da89e91b362df46d98d511ed23a645619093034632544528f051eaa29dc7cb8d6b16862f147ad896b1852296c616903918fe223c5088cdf112e30dc77f8e7f1e023e9c647879f175e32d43a38e13092a396c22080c71e423e147a74c37954a2ea46688a410bda30dc77e85e7138a3d62715ca1d185229dc52d84f717523cec5c18de9198a30bc5528c2d1b663e841eb8d771afa16d46f88d511ed23a645be90ad17b2424c5058a0d1c563e9c76a4f97943a) (q (ReplayFast.packedGroup 6 0x3ec462f8adf18062a6463b8f6f1c8e2c6c73582b110f63ad416d8dd917163992669cadf141626da4fccadf13f2282c4db49f98a5227e455c8d1719a53a460998e6293f3001c56f89f9141640ba4fcc0071ac61b6c6a58fb118be2b7c5498d5507ae35dc6be85b5157235444fc8f49136e350c5d3902919fe36ac8388ea11d222ae46a886db13f226dc5d3902920e236ac6a58a931aaa0f5c6bb8d7d0b6a0a146b68bdf043a3b82748cbb31d222f7c7704e9194f227e46088c03152635fc30289891aaa2aa45558a1518fe284410e8e631ada322402085e71f1e384c74e8d8d0f723a427b7cc771f62317c7358f6f1b231e948244fb195be05045018a9306023a7402a8141194e2b7c5138ab91aa23da474c8d5507ae35fc3028aa915563ec47098d9b180236445e34fb195be3a846c28d531416373a501ca27157235447b48e99152635541eb8a3117fa2ffc8498d9b1e923a845018d4295db2c8c7c14cbb87e63a0260ecf6719ae3fae8208fea94272a4c6aa83d71aee35f45d98f7120823fc2727ca131c9d35b655c8d511ed23a645fa8be2962b352c6928b1495bf2b7c7508ab91aa23da474c8a931aaa0f5c6bb8d7f0c0a0a9c5548aab154e35b46538055060219640a08e131d3a35ac6cd8e3917820bf41b989b7178e2a846c8ca3708da424c1c48d909adb35b45838c1d15be35b465d9041136e31fc61e8c6b152635541eb8d771c422bb456f8d6d197641044db8ea1152635541eb8fb11b363bdc6294aed9eee3c7c5768811173e398c8248653030e369c6b54c1d983a2b7c6b68cbb208226dc63f8c3d18d63a845498d5507ae35dc6bf860515522aac6428adf1ada32ec82089b7152635541eb8d771bca40f46b5865305ea2e7a642ce63163a256c6428aef132a3a747098ef708da366c6c88c77211a426c6b58307207a0ad472d4c1d9c0219446224de586723d340c3880315be35b465d9041136e30f46358ea1152635541eb895b1d3a3bdc6cd8c7712523dbc84d8de51cd532ee6b68a4116122c2c55c8d511ed23a645498d5507ae35dc6bf86ff19ae3f647e88f67146a32ec66b8f671a862a4c6aa83d71aee35f42da8d6d0ca23dc46028d7f1856422c60e8d15188a38844ad8e9d1912290455c8d511fa230f46368c6b15be3a844c48aad18fe3bdc6cd8c771b3e3ef4507800719723ada65dc9b719762eb477486dd0ca23dc46228e211e3e3a4c1088a1f08ea2a0c71488e118a7256c4ff4b158db63ada6b6cab91aa235b458a8cd720e23d9c2c18c44962b2c546298d6d0b06311456e8c6b0436360c5cf4c4595722a4c6aa83d71aee350c6ca8c45177d37962459048a07b1aa42ed9048962b35b45498d5507ae35dc6be85b5200a2c546a18c451b7e35b45498d5507ae35dc6be85b5162a0a146bc8b9e988b296c5498d7f1856308c8454d799736087417c8bea9d6f2a647238a8718e6045475b4fb19a961b6c36e8e21188231ac54c8c77187e3ec26b6ce21188231ac56f8ea115322a4c6aa83d71ada35e47ff8c451ada35e46488fff18a638846358adf157235445498d5507ae35dc81e8a931afe32246db503d978e40f47108c6b15be3a845498d5507ae35dc6bf82a70dfe2aac55384a71c7237942a688e5192a35ac7098999156a34946c9844118ea396c24a9048956b3c7c83a8b9f14e60844715503d93fe40f47108c8d18d62a4c6aa83d71aee35f42da8ab515622a645eb8c73198a2e4c665503da07a3c7c5cf8f1b1a8638846358a931aaa0f5c6bb8d7d0b6a2ae46bf866f155a266483a8d3b1eee2cb468a8c8b177e345c60e800d1c993c6e2c38d6a988b366c63b8c3f17be1b746a586db1f63391c7358b1b1de631bc5c58fb105b6426a5efce21152635541eb8d771e3e2e7c2c38d6b166241d26cfcab91a2d38ae50f878721a5364e54c86dd1a96349436d84411c8e39ac58d8e5b16c63bcc8248b891b2535e66b689b71c4231ac56f8ea115322ae46a88f691d322a4c6aa83d71afe335c838900b1ece35e45c08d4306f606ec78f8bf51c5631dc6398c751b363adc8248dff0ace367c4ff4e2b952635541eb8d77153235fc7238b1b20ae3adc5df826307f232ca6b6cab91aa22a4c6bf8d6d20e2402c644888d196535b66b68d431c562a4c6aa83d715be3a8477b8d9b187e31dc6b68d43157235fc644905f1a2e32245118ab91aa22a4c6bf86ff17be32b46358ad715b223046228f1b118233fc5118ea1152635541eb8d771afa35fc4c486ff04362e7c3298f3d1ad53c6e7558f1b1a96080c7318aed1faa37747224bdf958a2f7c6358a931aaa0f5c6bb8d7f13120a145978bbf189232e47528b6b189d2f7e5ef8b9e9c5727fc56f8c7f180a38846358a931aaa0f5c6bb8d7d0b6a2a646bf88fb0bce2efc5cf8c2b2116194c60e8d6b1c563452659d05f1d392cf65498d7f054e2aac55380130ea23a3a7f6c5671b3f0b245434e2b9a761b746a5903d0db631cc63a8ef320920b247054d3b9c423ddc27a88a71a76412281eca990dba352c36d8e471636098c7794e2191da27248244c4f8cd6407a77bca931afe0a9c5558aa70026129c7474c45952635541eb8d771afa16d454c8d7f1312200c0c38d4b188a3dd47bb8b2d031e2efc5fc8d149adb2a4c6bf8add200a223474e905f0e2a086c5cf4adf952635fc6c28d5319fe373c6a18adf1a1e) (ReplayFast.packedGroup 6 0x13e47094bd79ee22ae46d58dc3152635541eb8d771afa16d463f865305f235ac7708b2d2092427c69282f31b863cec54c906b02aa28427b8c9b705f2194c7b88dc315322a4c6aa83d71aee2ae46318d8315ba350c6ca8cff165a36146b590d10b063aaa7b8c6511b872a4c6aa83d71aee370c5df8f711a8632445058a931aaa0f5c6bb8a9917ae370c7b88bbf1a8632446878ea11afa2ecc7b78ea520fa35fc5548c19185230847b58d2f179a28b47008fa5099e23040c790731a96200c59e8d9b187e398c1128c8919652f365498d5507ae35dc6be8dc317662a645eb8ea520fa2aa45df8d431ece2f3460c8c3d184234bc509867b18523dac460818f1ede41cc6a5880312b63a747b882f5173e398c6488d0f1d4235fc1538b391b36225c3298d6a95532a645eb8ea520fa2aa45498d7f06fa2a9c5558caf1c6e39443fd89ff1aaa0f5c6bb8dc3177e350c7b38f71192230148458a8912b62f32824c19700524122555ca931aaa0f5c6bb8dc3177e350c7b38f71192230146bf908b15122f346878aab1ad6194c17a8b9e95572a4c6aa83d71aee370c5df8d431ee232446028d7f2116343c75082a715562a9c4fc8ca7112e366c5068bc093f32a240aa8dc314262a4c6aa83d71aee2efc6a18f67179a30f456c8f711ede27e40b88a9918ce41d48688d251006435c5778e6293f33dac17a8b9a982f349483a4dc39b86335c7b38ab9182e29e468b4c179b86335c7b38a9917ae3a9483e8c27182e27e46698c45144e282c7324c179b86335c7b38a931aaa0f5c6bb8a9917ae3f64752907d184e3dbc55c8d511ed23a646bf837d02ae2aa45538c171ede370c58989ff1aa6361466b8f6715322f5c752907d184e2ae45498d5507ae35dc6bf837d15522a9c71a8f6f1b862c4c4ff8d531b0a2a645eb8ea520fa309c5498d5507ae35fc4c48c990f9626045008c891f1e32e450885811116393c6eb89b702e2395460082e51b76412271acd6b0e6a139c6ca8e3518ce32e452587e11421305e7288c1719722c4c4ff8c6714961f845084c179b2a31145ec8a27182d292e17985811a4a34447274a019b86335c7b38a9917ae3a9483e8c2718563dbc5498d7f211631146029075136e393c36e4b139aa636147508cd71ece2a645eb8ea520fa309c55c8d51152635541eb8d771afe0df44c48aa9154e11ec7288e35195e329c313885d1ad6366c5898a7d1b2a41d44cc8155056a373a589cf8f149e2c4a6e7cd25088239626e1cab91b8632446e78a791a2d373e6448a9917ae3a9483e8c27152635fc4c48f8f15322f5c752907d08f627fc65c8dc31b9e32445008e65184e3dbc5498d5507ae35dc55c8d511afe26240ab8f8914962a645eb8ea520fa11ec4ff8cb91b8632446a189b71ede2a4c6aa83d71aee35f42da8a5303fe21a468a8b6b0fc22ec44fc8ca49763317454c8bd71d4a41f46138a931afe26245d8847b13fe32e46e18dcf1d4232445008e651ede2ae46aa83d71aee18140ab8aa9155636546228bd9142a300c65787351b1a32fc6b58e1305e61f2c0208d6318fe398a525cbc71496373c5008e6513f22a645eb8ea520fa11ec4ff8cb91406349417987e11421280e5498d5507ae35dc83a8f1f1ad6161c5cf4a4b9b2a31145ec8a4b17fe280c6578735044a35ac4c08a110b02222c68e8cdd0b42375c5498d5507ae35dc6b58ea11afe2abc15a8d651d063ce43998e5299a72ae45498d7f02ae32bc4fc8bd91b2928465b58cbe994b329465f4dc398562a645eb8ea520fa309c5498d7f180a282c8454b4180ea381a4fcc27b06a241227b7ca9917ae3a9483e8a931afe3dbc6158c2713f23dbc5988a9917ae3a9483e8c2714e62ae46a88a931afe262466b8f67188a2d0466b8a9917ae3a9483e8c2714e62ae46a88a931afe26245168a471b863e3c23d888d13fd2d067e8900b149e11ec4ad89fe93f327e45a08c0514212d065008b31152635541eb8d771afa16d455c89b71cca3b8459a821d173d27e654c8bd71d4a41f46138a93157235446bf898913f22a645eb8ea520fa309c6158a931afe3014505908a93f332445e38b351a2e43245cf4f6f952635541eb8d77177e3dc47b78d431922301454c8bd71d4a41f45498d7f185227e46a18a2d16822b6459a8b9a93f327e46e04f6f96623daa4fcca8914232ff48454aad918220447bb4a4f949e3e3a56fcc6b0282391a752cea514162b7a5a0cf6716822b72752cadf1822289c7328ea5152635541eb8d771afa16d47a48d43155a3452727ca931aaa0f5c6bb8d7d0b6a3cac55c8d51206a3ba45859070955b2a4c6bf866f155a2aa45088e4e9ccb2ae46a88f691d322a4c6aa83d71aee3992752cea513f23dbc6698ab91aa22b7c5018ac5146e289c7b48e99152635541eb8dab1d42366c60090931e9235dc6be85b51c423b846088d7f131232e482b8a1314fa293c76549f993f23ec462f8e47150e31d46c84e65a1263f647ff4a4f949e3e2a710cfb118be2a647108e650dba35b458a4e659c42334c56f8a27157235447b48e99152635541eb8d771afa16d478f8f6f1406399466989f918be2b7c6088a27157235447b48e99152635541eb8d7f1312280c5628a371b563a846cd8c0121262e5c7a490571a2e43245094e65958a2e7c52190711e5639926b6c71b0f1a3bca732cb0b1637341c5e94f6f93f2))))) (q (q (q (ReplayFast.packedGroup 6 0x357c64d83d71aee35f480e904b17652d3e6b5904b1a1d2b466af8f6719ae3fac697901d031e2b4284bcd5f111a4012582ccb716f62dfc730837d184e29847374d5f99360f5c6bb8d7d0b6a37c46af8d169dd30b9c5a54d5f9a86357c64d83d71aee35f42da8ee91a2a3fe467f8d851ad62cc45829097177e2cdc5bd8b7f20de26646338c41169e05542aa8b6b1eea42fc36e837b1a4a26947d78eed1e2e11041798f09133a38747be8eee9abf326c1eb8d771a8635f42da8df11b2a357c5ba858320ed2dd65ba8c8b18ba29dc7fc8c9b07ae35dc67f8d851ad62dec5bf8e6102ae2ddc5b98b71169e2efc6118d01195e3b2483786591cd61b6c0038f451e3a3c8c7c3867b1cea2c8c7bf4d5f9a2a357c5d68c891b612eb61428bbe9abf326c1eb8d771afa16d468a8df11aa22dec5bf8e61131235e46af8bbf17f23c24446895b1ae53df670f81211ef9425e5bd8b7f1cc2262453090229dd33fe464d83d71aee33fc6c28d6b1dd22cc45824ee99ff2326c1eb8d7719fe36146b5899918ce2dec5bf906f1662349c7748ff919360f5c6bb8cff1b0a35ac693888d212e35f42da8df11aa2256c5f18bad11f62efa774cf091ddf310464d83d71aee2dec5bf8e6113122ddc5b88b53198a332c6818bbf166e15545b58f750dba3bbc57b8aff1dd1349e633818f1a4e33dc56850979ff2326c1eb8d7719fe36146b58b7b16fe39844c48b2f160a0a145df8a791912425a582c99918ce2dcc5b8865910c239ac5828f749abf19442c190709af335e45cf507799360f5c6bb8d7d0b6a37c46a882850ca241c45f1821d05f23ffa5baca7719fe36145bd8b7f1cc2055c5ba8c5d1ff2326c1eb8d7719fe36146b58b7316e2196483b8c5d16ee2dcc36d80071e3a3c8c6af8ad11ce62e9c8148b0114220a1464d83d71aee35f42da8df11aa241c45cd4a11974e2dfc7bf50779b4602547354b75a0de30a45a582e717b230c41738ff919360f5c6bb8d6b1d422dec5bf8e6116e22dd47e9907919b2366c8178c95187e225c83b504996f62dfc7308f671b82335c12e8c9114422f3a568cb7716e619ec7394df598622d2a732cb7f16f639927fccff91bea2b4464d83d71b0a3a846cd8b7b16fe41248378c6b16e62dc461f81411422377c04a8da29beb354c67f90411be9377e5b88b750a5233746ef83291cd13fe65bd8b7f1ff23c24824906f19360f5c6bb89b71afa16d46f88f5f1c5a2dec5bf904920de3d7c4db8ad119360f5c65784331ed633fc6c2907d1d4138b62198e2d1ed6365482d904b177d38b65bd8b7f209241bc7af89b71c5a10cc7b58cff1b0a3a8463f8ca716f62dfc7fc8f09209241bc6358ad119360f5c5b88b751b36423461f8f3b030d38b65bd8b7f1ff23c24824906f1ebe26dc2908c6b15a2103c730891b01b6326c1eb8e2d18fe10cc64b8f6b19fe36147508d9b187e05047098b7316ea265472e8fdb1cc5384e7098b4b15463ea461a8cc5199603cc6448e40a0fb366c61f8a1198d62dcc5b88b75028239ac2948f3b99ba377c1948e68a0932dec5bf8e6121222d2a7afc1f51ff23c2459888c118ce26dc568840f16f62dfc730891b19360f5c5b98b711eea352c36d8e6b1c92329c02a814119723d7c6cd8ea11b0a33fc6a183311a1e3cfc6e0846d058a3902568cff91e122dec5bf8e61054e15345688f5d16952b465688ff91e122dec5bf904920de31ac4db8c7f1696326c1eb8d77121e15345bd8b7f1cc20a9c2538d7d0b6a37c46a8904920de103c48d8b7316e23f4c61c8caf14522b145988f3b14a12b467fc8f091696326c1eb8d770a9a2dec5bf8e61054e35f42da8df11fa63d743218ad09e773cec7ba4de9978e3f446f44f3b9a9632e436d8e48a0932dec5bf8e6121222d2a7fccb7b16fe39847fc830120de42445a54ff996f62dfc7308ff920de42445a54bad96f62dfc8378e61131229846734e93936e2e7c5fa8f2b17c63a4c5858bac99cf309c5418c2f149e339a7fccff9136e326c1eb8d7718d6179c82486db000e40a45d3902f1afa16d46f88d510b0e2f8a824cb7316e239ac04a8da29ff3194c64d83d71aee35f42da8df11aa22fbe4468bee94c32dec5bf906f1ff22982752cd15177e0fe46d84e6591d227146658cc49d030ca47404bd7a02e26246a78d691a06332a549cd7d0b692a665bc8b7f199d2a365b5866b197d2e0e5468b829a8b35145c14ea39ee23a8a836cf7120d929865308b82a0a73dc48295097a12e2e0a5dbcbb717053f767b88fdca0df41bc5c14ead9d5a2e0a5d1cba31705416e82d8b8299db3dc46764ccf9ee2333a699cd33170533166628b829daf3dc476b4a959ee22a52786cf711e193cbe7b88f2e9a9f3dc46a74def9bde2e0a76ccf711db13f7e7ef8b829b9b37345c14d699ee235a250bca171a1d2ae66398b6f08de3e725a3cc33168d30be6138a831f1d403e30b900f0ff23902670c5ed185e3382704cafd1dd93f865c18fe11c1237446ea4bb9a062406c5dc50279ee2409a6e1cb83144630144fd898909ee331455290ce97073dc435d8b829cc339847b8cf711b862ae46a88583050a19445f150d3943e434a7b8cc7f1ee22a6455c8a931aaa0f5c6bb8d7d0b6a35445508bd71cca08747708f491a8633fc6c285871ad63a9469282f31b862cb48248f3b20d605545084ea59b862cb4824909e9edf) (ReplayFast.packedGroup 6 0x30045ee8d771b7a0f5c61c8dd51516380a5a7c37d1f413ab648d8fa097bb0a9c7d04a1d88ae3e82867c9891f412ea60ab8fa096031bfc7d04aff95fe2c04731501796463e0a7d0cfa107ae35dc6be85b51be2405c5d48cd109ee2dac86782f3143a2f747568f59169e363c6e68c911b6637e472f8e1d171e37ba6d9cfa107ae35dc6be85b51be235447b48e991b662df47a48fa107ae35dc6be85b51be2405c68b4f499e92424c6488b4f1fee363c5d48cd11d5a3d647d083d71aee35f42da8df1202e28745ee90cf12c60bcc5b58f67183a335c77a8d85176635ac5a18e1d17922e3c62084d71bde39846a68a65173e2bec7d68c891a3640e452f8f989deb405c8664a6594ca2a0c81c4c9189ee2d3c6c78dcd1fee32e45d48cd11d5a3d647d083d71aee05543358c910cd6055427b8b4f1b1e37347fb8cb9175233447568f591f420f5c6bb8d7d0b6a37c46a88f691d3236145d98d6b1dea395c313852117aa26dc6738e929923354c67f8b9f1a8629946488c05201a2d3c6c78ba919a23ab47ac85211de940366b58d0f1856309c541900d1f1d2d3e6af8ba919a23ab47ac8fa107ae35dc6be85b51be2405c50e8bdd219e0bcc5b58d511ed23a646d98b7d169e401c5d48cd11d5a3d6450e8fa107ae35dc77c8df91651401e65f8e870b7e0fec68b8d2d17923d2460e8cff212636146b585211dea401c82186dd1d662cec4b58e609d5b3e841eb8d771afa16d46f89017143a2f7486782f316d63ab43f08cbf1df22f2250eca1d202e3e841eb8d771afa16d46f88d511ed23a646d98b7d1a2e34b47a48cff2126361485d8fa107ae35dc6be85b51be2405c68b8f6719ae2cd46bc50bb969e10cc6b54df99bf22ea46688ef5036642ec6a04b4fa19e0bcc5b58b4302aa32fa50ed0cf08823e841eb8d771afa16d46f88d511ed23a6480b8db316fa13dc65c8d8f1fee373450e8c291a2e34b47a48f67183a33fc5df909319ae2b646c28a7d08662e6c7508c7f1ad6086c5a18e01169e2f54527500d8972403481c8daea01b12e40a5901716fa4032867d0cf1f420f5c6bb8d7d0b6a37c480b8d171839433e8678ce319362dfc7d083d71aee35f42da8df1202e345a5bfcf6719ae26dc7d083d71aee405c5cf86531ad636148664b1995b22b5c32885831631326e33587111935433e867901702aa338c7d083d71aee35f42da8df102e2326c5cf8cd71a2e3d9a64dcfa107ae35dc6be85b51be2405c57d8b3515920bd464d50cfa02e05545a189b71f420f5c6bb8d7d0b6a37c45d48cd109ee433c68b8d2d177e30ac5418b7f1eb229945d190391bde3a8c7b28dc3185e37325bfcad915ae256c4468b18a19f2d0c4db8d25166642d480b8fa107ae35dc6be85b51be20be45e45039944636cc5be90391746433c498854916fe2ff46e28ec5013a3cb47e44b7f96fe3c2c30b84831c5e42ac7c650cf974630ac5118c05202e2df48678f8d1f1e120c6088ecf12c23b0c7638fb714e12dfe0a581091f9338bc56a8f8c9d9f288c60290171b662df481c8f0b1d7a3f247674ef589ee3bd46e64b7b9a8a355264dc4851a2e40125e1cbc31cb1431e54190c69abf31fc6af8f6719ae324464d83d716f62dfc7309097187a30fc8028add16ee2e7c4468f09209637fc7fc8a1696ef357c84b8c3d043640127fccb7b16fe3cfc730509796f62dfc84b906f1abe3d9c66b8ff919360f5c7308b770cb205041808df31e12366c5b88b7b16fe425c8378ad119fe31ac6af8f6719ae3fac56c8c6d05ea2e6c7b58c41166207d48318d4b200d2dc68028add1bfe086c5cf4b7795a22dec5bf909720de31ac6af8f6719ae3fac56c8b7716e22dcc0038d631cc6133c8028c6d05ea31646208b9b20392dce5bd8b7f212e41bc6358b7316e239ac04a8da295a32dec5bf909720de31ac6af8f6719ae3fac7fc8c9b07ae35dc5b98b711b0a35ac32c8171073e39ac36d80071b6a358c5688c9b07ae35dc6be8d5f1b0a412c5d98ea1187a30fc8028d9b148622348248f0895a3398c57781551ca9425e84b8d5f1ece335c5688c211dd23dac65b8c9b07ae35dc5bd8b7f1cc22624644904b05ea2efc5cf8a61185d2b467fc8c9b07ae35dc5688d6b1abe3d9c66b8feb11822cc46338c21195e3dd46a5904b1a4a0bcc17f8cb716fe2dec6c08e8512b6223480250979912357c7b38cd719222dec5bf8e61200a2b744468bfd20be3c22568cd5f1ece335c7f588c11662319c6108caf1eea412c1bd8dad191a32dc5bd8b7f1cc226246c28ad11a1e298481190cc9843357c8258c211abe3d9c66b8feb212e23045988e651ff2326c1eb8d771d4235ac2aa8fcd1a4a11045a74c219842357c7b78cc51a1d3dbe6af8f6719ae3fac84b88c1166239946538ff919360f5c6bb90cd1b0a3a846b585551f9a055469284411edd2d3e65383d702aa3dbe5728e551b361ebc7b75097a12e30866138c2118522d3a84bd0971abe412a84bcd5f19360f5c6bb8d7d212e2d2c6af8f6719ae32445bd8b7f20f2398284bd01d1766331464d83d71aee35f42da8df11791331665b8a6116f62dfc73089891a0629e46658a4f198a33846e04e6596f62dfc730837d1cca256c84b4e659e1239946fa8b051cde30846148b4f9abe3fe464d83d71aee2d3c6af8f6719ae3fac64d83d71aee35f478b8b311a4e34bc8258bb29e2f)) (q (ReplayFast.packedGroup 6 0x31547c18e0916462c5a69ec54b0b0232fc743896b1a5530ae6358c2b1766408469e82f31a4a386417c89b69a7b34f417c8d949857238453d8c2b1fba136c8598f8d0ae238a2695cedf1ac1415620f8b6b197e3a1c2df896b16763bca6e5cc65083e222c68e8e152032159c7244f71a06223844db8fe105f240c450d8a7b17d63dc46e58cb908f61fec47489c520aa32446be8dd5151e2a2c5598d2b199238e45038dbc9b9726dc50d903117d63f8463690551b9626dc50d903117d629ec7b88dc11fc20be46368ff12042365482a8c83178a2ea4598909f1a4a0bcc2208d4b05fe1b744608c4105ca2dac69e815520c2387c6a690889b97194c6644a0798c62dac0aa82b5140e2cc46e58eb11115281e6e08d951632408271ccc01186638e2695c653136d34f66c0865319913fc64db8c6d14362fac82a90091fe2318c3298cc89fe326dc58c81550ca63322631c73917894026835817d011a2e0c8014b4f871633625b3cb3306a22d9c85a86dd1a9634945a7800f05e63e0c7438b9920123bca641ca7b1ee2286c5f58c8318c637048108d511fa2319c6bc8d949ee3286c6d287151c5141564db905518c62ecc63382f9203941562da8df11aa23da474c89b71b0637047e88d4319fe2ecc5999055213e36546d48d54a13f230484f8ba984f62f1282acb33136e27f44fd8ad915ae1b746a5800f169e3e0c3288b2320aa2c5a5a7c17d011a3bca5f5c787207d2da60cb8b68951330ac5d98a88987726dc0318beb18752f767f08d5f004a2a62807cbc51572159c5bd4bd783e6205c6484be7a042408c5f350c7a19e431a673d0cf19cd357e6af8bd69d5b3ab48074a519d5a2942617d0cf185d2ee67508bdd1771293e8678a4e968f2d3c5a350b7960242da869cb0121a52b1e5a78ac6a047433c8114a2997ba28a2560d0cf158129768678a5c9a07433c6814c49a19e312279fcf3f1f4136a65d48da8a16742cc7d0506d9abe41b283dd07b1f413d765ee8f5c96732f7459c4cd999b23e8283cd0791f413f4e7e98fa0a12342447d04cc39752330a7f7cbdd1fdd414e6af90529e4f3c9c7d0506b9abe41aa856cba92159423e867908e97f3433c5fc4bcf979e3e8271fcead1c7d43466af90d0a193433c86450b9960242e2840cb012101432e86790ca9fbb357c7ee4ae1a19e3dc4570501b97ba406a6a9d0cf20b1283e8678a0ea05b40b47d0503f960240fa5a9cb531f41417e82f8fa094b329647d04db79b6e3e82676cd5f19d9333e6af8cce9b0b3ea47d04ffd9ffa3e82760cec11f4135ae6cd8ea09757433c5d54b859abe2e1275acd5f1d693bce6af8ef29d67357c7594d979abe365a778cd5f1de13d2e6af8f4a96ab357c5aa4cf599ea3a826d5cd6b1b55353e6af8d4e9da73b4c7d04edd9dba3e82766cecd1f4135a66af8d689a032ea46804e1797ba385a565cead15953a3e5ee8e8e97b32ea45ec4f91a19e3e427c7d0cf1f1d3e368678f8c9cdf2d3c7374f8ba19e3e2a7c4d0cf1f11287650e84de9ca32d3c7284e0397ba380a71ecead1c7938ee7568e3a9c732f7471c4d2997ba34a2718cead1c6138a65808e289a73357c7b88d39100d33365c38ccc978b2f146aa4ce19abe3e8465b8bd7153200946704deb9d42366c6f583d70aca40c2844cfaf21113ac66748dd709ae3ac27f3cbdd182630447014d0f97664072715cb011c553a867508dab9b56343c3288dab1a1e160c7f34dab9b5636146a98ff1173e34f469590cf140e34346c28dab1aa640045e98c8919fa36c46978ff1173e29ec69e8ee51f12308c80e818f18822cc470486dd1ab534ae56e8cff1a853fc610d8ff09e23005c6748c4116d640447888d2a96332ccc5b58cbf16320bca67ecd8521993fc617a8fe69923357c6488cd097db3c343538e4a97c3433c5f04ee590d23b92733d0cf1f123e346138e0d1eb20d2c2a88fde9b97404465f4dab936e36aa706cd5f1ad233425c3ca3314723f425c4cd5f19da260474450bd97ba357c7f08d7d04f620445a48b31136e096468d8d2516722e846de8cc905ca42f2758cd1b15e2387a5c5c8e1136e286c5c58eb1168a2a8c6aa4b8b9f4226dc65c8b5318da411c6ea90271b8e2e2c5c48b871c1a372c53f8ccb02fa40847338bdd1d5a26dc59c904711c21e1c807861717da329c3528ff11afa33246bb8dbd02e2055415a8cfd1b1621ec3d790509fe32ecc7f88afd2039399e68b8dc09c1b26dc65c8e0d208e05f46e0871b1fc231b48108d169d6326dc1c58d549c1b2c048678cb90f0e23844db8a1b1c5229547c6817d2042411c7068d1715b9411e7d08a1b12c22ff48234e0d96f2408468b8ead219e320c65c8a4116123fa47b38dc10ca236cc66b8c8912b62af45c48b872062372c5cd8ccb201e329c57e8f6b1c1a35dc5df848315063e32636d0cf09b630ba57ecafd18da3ac45988e669d63319c4608c41187a2c2463688031d62398c33d8f9a9ccf310456d4e0d9d5a433c4ad90311fd236cc55e8dcb199632e46448a411b82403c30b8f6719ae0bd45cf8e0d01c2329c60e8ad917362e1c3288c3d07e640747b5871b1fc230bc3528627177e2ecc6c58dbd19921ebc0b882b51cce05548284db39ac23552704cc6d1f5e2dac704508798ea1aa48434c919a9e2fc654c8cca9adb357c5b58d6d1d0d2a265448bf0968b28745a24d8f9b7a) (ReplayFast.packedGroup 6 0x29bc1eb90311466400c7ee825d12c22b846cc4a6f9d323da46a88df10b6a35dc6be4edd9f1e3e346098c11021a324405e8ec114de3b727d5ce991f564084520858319813eae6a88f68962f35dc1eb8b1719aa2ce476f90271b7a32bc7d54a9395263542822cd59173d2bd657a8af320892bfe57f8ea71d5e2bbc61e8e629b9f23143418dce9fd3266483a8de39bc63a5281fc9fb1c8e1b6c2948d1d20aa2f12825c8e91921373e6e78f749a87350c7f14a93952637c27f1d04b1fc5385e0098e169fc73f8c81f8d7707ae3fa46ea8fef20622f2485c8cc9183a3d9c66b8b9f208e3dc46e08ffd176643327f7cfe9207e35dc1eb8dd51fde383474d8e991ece335c8328b9f179242e46648d551b522b7460c8c6720392b7660e89b71ece335c8328b9f1b06256c56e501da03a2ecc5418a21185e2eac7b54fef9ece335c8328b9f183a31ac4db8d8312b62b7285cd03f1aee0f5c7b38cd721722e7c6aa8d7707ae2a5c5d08fe920062dac60e89b70a4241b47f789fb166a31ac63b81410cd6407a7f7cdbd18723fbc51482f515b942e660e8653136d2f2681f8f6719ae2f245cf8c1d1aee0f5c5e282e51aaa3fa46ea89b702e242e470685db18d619648029031208e2b7461e8e9508820c1c6b18ee719ba398c58e89951b1637646848dbd11ca3d72802c95b111a401285cd0b9183a26dc0b882e51fd235dc1eb8dd51bae395470a8dd7183a05c41728fe91baa26dc3e58e2b1c1a176c5ac8fed1ac139568188f7102aa39547008e0ca173222c11d8c1d136e05c41728fe91aee0f5c8018c31169e32bc85c8c81018e2e2c6768981171225ac5c2846f12b63a0c5929004971735dc1eb8c1d136e3fa48188f7119aa2ce45c58da4990326dc6188b4f195e3a5285ccd7707ae1f2c44b9031167236f272ac5db0cb23952715cc31169e32bc4c08e549a5b2a8c61a86551db92f2617a821b20093f8e10d8fe29c032e2c66a8b391b4b409c6fd8dbca08f40c482389b6960f3dc45cf4edf98622d3a81fcfe9207e37541eb8edf188235f42da8f6719ae30744db88c1160e3d9c66b8edf20ca2e7c4ad8da520092c1e7ac8b071c02401417a8b9f17921e1c6968bbf1506431c7158653217234546408dab19ea19ec0c781211d522cc4704503f9dbe3d9c66b8c1d136e40fc6339065173e256c6c18adc979330744db8a23208e23845f58dc0a07f40fc5e44ffd8f0e2a0c7fe8e2b192229541a58f8ca07f3b7c58390051c0230744db8a231afa16d47b38cd7207e2c1c17a9004a07f2e7c3c388e1207e34b45df8ffd187a37f46488ca706963ab266dc4bf165e09646208cdb15d62ba47bc86dd06f634947d784411dda2db43418d211b2d336e25f8b2f04b22b2466d81d9188620445aa4b07983a26dc5838add17fa322482f4bc99dbe2f2453f8dab200a30745988c671882382436e8d371fe929fe7b38cd714fe2e7c60e8653136d29fe17a90049793086c7b38cd7173e30744db8b0715ba319c6c14da5983a26dc5838add18ce360a6fecc1d1182319c8638d150cf6063c73188031a962cc47bc4a2187f211d46e04edf9dbe086c6be8f6719ae2e7c5108bb31af24072510cc1d136e3b7c5838add17fa28846fe83f91b4a3b040f38e289dbf3d9c66b8edf1afa2f247008f6719ae3b7c5cf8dfd14fe04a47158c1d136e194c6d58a0d140e286c64390051afa3fa486490b7182630646088d0f193e079c4ad8b1b1772200c6da8ae497932ecc6bc901c94ff3b7c6be85b51be229fc5e44a079ece335c76f8b9f183a26dc5038f6719ae380476f8b9f1bfa35f4802839f12b62e6c7ac8b0f1c19281e3298daa94ff3d9c66b8d789bfb2a0c53f8dfc961f343c7b38cd7173e2c3c23a8c2f17563dae0128c9097373d9c66b8edf173e380460e8ad917361e1c7b58bbf1506399c52a8e2a96373d9c66b8edf173e29ec60e89b7200a30f47008d7d0b6a2b64644895b18fe194c5cd8dab1ed62efc86388691a2a399c33d86591cc52c3e5d98d7920392c466488f589dbf0bd48024dfd977e3daa687cc29184e343a6c7d019175240245e28c6116662dac6c78c6116660bcc6928c7f1ee9363e82a8e870dba2d847b950199aaa40646ae8d8f1bb6400c4db8aa11ed23a648048b33152e37f45d08b6b18ca27ec76f89b716662cdc1798dcb205e31542c38f2915f638e27f7c631169d363e6c78c651fc242446aa4d8fa0122ccc6aa8a97178a2e844fd8b6b1b1e329c7f78e8720aa2d742948a869fdf222c68e8dcb1c2a31cc54385671d69363e54b8ba113f62f1482590191b2a37c42da8d7d20122ccc5b58edf152e2e845e286cf201234746e58c7718e636f46c78eb518023fbc6e34edf9d0e32fc82a896b0a963b7c5bd4dc9901e14a47238e490f223722703ce811c0d40662198d550c8612947e78c3b20062a5c5e2900917423c9c70c89fb18362a6480c4e399c722c445878b1a9c732f8c5858b091635386661a8f26962f41ac8014e179802385a6a2c5b51be2354270bc4371c2d342e3f08b6b0ffa27ec6858a871a8a14a42378b3a93f7107c5e24d3d8e361e345bd4c2b9472400c7ee8c489ee33dc481889b71436411c4708beb1b82350c67f8d5515460e2c5e28b45083e400c8368c2b200641b45e2841f16d62ccc6328d3d18ca2ccc801906d136e27f44fd8ad915ae41541798dcb1ae2))) (q (q (ReplayFast.packedGroup 6 0x345a5b4cb6918de2cc47e64be7a0422f745f34f299a863f8c8188a8f19fe2a845d48b311e522cc45d48d3d154237c42da8cc91b020bcc69290749e53345c6378f291a862cc45508bf916f22cc469e8d81182e0bca5bcccc90b6a345462d8c7f1ee93ca65d99075199131be5988b6b1a7a310436e8d251f5e0bcc7438cbf02ea3bb45e28c6f12d63bca583cccd170e2c1a5e8cafb0cd63ca45e84aeda06a1b2c5764a8f951e2dbc5bc8bc518c22cb469e8ba9210a3dcc68884f516c23a1c1798d711e462e047c08f82951f2dec5e28c61165a34f45b58ba912d63a1c1798d2518fe2d6a545ca8b151e30040098e8ea05f3f8c7f08b531a7a26dc7e79003204e2a645b78d5f1d0e0bcc8178f25170229dc6ca8d5d204241c41428b9f1912238450f8a7b1c5315ec7144fcf9f9e376c6ae8a7794ee30a40d18bb696c72f146f68d3d16d605545868b7b18e62d8c0aa86db0a5234746da8e811d122d7c7294b63950e2d8c5ae8e890b02222c7408f02978f09746db4a2f99fe350a4fec9fd1afa16d24feca351be2354251aca3513fa28bc5e34fab9f563d8a5decfab177934d67ec8d349a7b34f47f0900919722adc8108c271b3229e46448f8e95233f8c5518bc515662a4454590311bb633345c38b39144641e41c58dbd143a35f44708deb0b6a2e7c63f80c91be238746ca4bb785ce34026cccd991fc62adc6f885b5176e40c465c9009204231b465b906d1bb633345c38b9f1aaa2f1483c90bd1d2d2ade7f18d171fc641b46a88b87199a376c5598ab714762edc8188cb91ee22e7c6028d9518fe2e0c5d48c41166a41b46668c6f16de19ac57d90c115b62ba42428d1b1d56382436e4b8397062e3c70ecba9166a2dac3358afb1c3a3c441798cf31a4a2ba468d4c05980a30a46aa8c31141a0b9c6618e6f1ca236143528a0b14da3e547698fc10ac533567f18d03146240846ca506d9fc63754801906d1fc22edc8188cd5192240246768f9f1fc6400c8368fe1176e40c466a8a9919da357c68b8df10b6a409c5b78c6f178a2a846648c63166231040aa8ae09f3f29746448d5299db350c7f19009200641b47f08dd5176e40c466a8c9119da409c5b78c6f154233fc8108bb31a2e33246318155146236546208b31178a2b864cc8fcd0dba349422082f31c3a2d7c8448e1e94633da474c8c2914ee355483c82e7136e28c45ec8ae099db35446cc8d0320412ede5db8ced20052a86550840f20623e7c5db8a3c9f3f3e7c4fd902a9f3f3e7c6f885b51afa2a841008b9d193e31f45b58d1d0b42160480c8f9f1be216d46be8aa104022e74207903117f63ad444490370dd62d045d04c7d9d1203245e24b4198fa2d0280ccaa11f3e37c42da8d7d1b7a35541678fd295433e7c5509019204237c42da8d7d146637545e58ab9192235ec6948a3320562ae48138c7313f628f45b58adf0a52186c6d04d299b7a243c2a684a71fce34a45658e3d14a228ac12e8ad501e63e2c6508a6914ce149c50e8a19147d2ae65e58ab91f3e37c42da8d7d179641ec6de8a33157a36cc81589fb147a2dac3758bc512d63fb468f8ee2957340c46968d54979728cc8018f9f154240648108fdd1af62af46d990031f3e2a8480c90211fba40c481589fb147a2dac6ea8dd112d63b8c4458e1506023fb26bdd031146637548138d551ba22a5c8158c7313f628f45b58c990fc235ec2378bcb15723c4c5938f431a3a3d1c7eb8ee315f22d743df8fcb1a1540ae7f090911aa928f6801906d1fc242446aa4a339466288c2908b4515463552519ca3314723d8c51e8a3b1542424c6ed84a51ab92a865508ba1178a2cc469e902b15422e845988c69178a349463f8b5aa0570bcc81590550db940ae59888ed20562d846384aa1952e35527cfcf9f1aa2376c6ea8dd11fc63e7c6a88f691d3226dc5508a31212629bc5b28a3718d23e7c6a88f691d3226dc5508a312126376c5b59003166241b481f8c730b0e2dec71c866b161929be2528d9496cb28dc5b28d4314de329c60481b31aa23e7c6ed9003136e28dc6c7840f144a350c51b8f9f1aa2329c02a840f14de31a46ed90031b1e32646448e3f177e35b47ee8ca914a128965628a2512c22f3c12e8a471c052f3e6a18bcf1c6236f47ee8bbe96cb0c048184e03977e380c6de4e3f9aee36f46c584a71c7d29be0a08a369f3f3f8c51b84331b2a2cc45e28d3d1f3e1b7469282f320a93e7e7f18a37086636545988ba918d631fc7ba4a379fc242446aa4a31946228dc5e34d6d9afa36ac2da8d6d178a2dbc6398d3d1b423e7c7ce86dd0a52107c6f88d511ed23a647248a6f16ca3c945d38aa11ab23ffc2198ee118fe3dda7ffcfff15e635447b98b2f0b0e38e2579c4a51dc135b67f18d6d1afa16d46f88d55178a2dec57984331b2a1b3c20f85671aa234f44b58b3114ea29bc6668cf1186a409a53acd4b1a4a1b6c1798e491d0e306c53a8d849adb3f8c6be85b51be235545e28b7b15e610cc6ca841f153625ac5988cf114de1b7469282f31ad933c66a18d7d0b6a37c46a88d8f177e33348138b6b205a33c48184af39a8635f42da8df11b1e2efc20f8d511bb6409c61a8b6b205a33c48184ae19542424a537cfe3136e10cc6ca881118fe3dda701cc391c052d6e7ba8b5b1ef13abe56b8ad91d5d33065498f689f573eac520888d19813eae74c8fab1ed2) (ReplayFast.packedGroup 6 0x32bc5968bbd146236ac83a8d2505e6360270fc28513f931965de8d7d0b6a31946f88d51186233245968c41166e387c6308b2d15da2ef46b48c41166e28c46d589991dda3f4c7ad8d6b032e2d6c44b86dd1a9637847f48dcf15ee200c57f4e1f93fa2bec70f8dab1dda3f4c7938e191ad6306c6998b6f0c362b6c7ce4f0f95f6310433f84bf16b61b741bd8d2519d242247874e1f95f631845968aed1ad219fc25f8eed1fa63d6c6b5819716b60ad41bd8d2519d23c3e7878441002e387c7bd8ac898cb30c46649053177a35f42da8c65165a2bb46ac8d7718ca2cb45768b529aef36ac5188285173d33066bb8cc0a01735dc549900a93fb27f471c4d439a8635dc75250cf9aee350c8678c89050a41646df4a6b94d63f8a5f2cd7717c92efe6bb8bbf1a85423e8478fe29ad72ea46b54d0793fa341a6becd771af934d64fe8d351d7536566ca8fe29b5735dc6d550939a6a27f48494d159a2a350a7d3c9fd1f4d345e68b8fe29d7b34d44fe8ebc946327f469a85870ca6424a7bdc87f1ef533266bb8fe31afa16d46f88d9498e733447ac4adf9ba235025a9c8611882319459b90750cb2266436e8d4b1bc23fa44018aff11f62bdc5b78b5316da26646338ef1032e373a5a9c6dd20ea065c4308ff51eb6333c5a98d68949335dc7f18d7d0b6a292263bcc7715bd2a1e7238a8718e631d477985671e954226341908898630a146bb8c311afa16d42c18d591af129266f88d16953f1e940378e7095032a0454f8ecc96cf402c5cf4eed9ad240ca618cc3120a6405c7768a9718fe31845968d4b16b63d2a80bc00f1d56318459690169ddb31845968b371dda38345b38d409ddb31045b581f51a221b746928faf1dda0bcc5244c319aee3f8c6be85b51be23652550cc6116cd27f66bb89fc9a6b34d46bbcd7717530f5c7f18ba9154230c466485b51be228c46ca4c31975230c46ae8b811e4a3f8c5c08ba9186236546f885b51afa2f1466a8c6302aa2dac69e89b705ca400c18380c71ace32fc7458e97166625ac8108b7b186632ec63d8dbca00731fc74a4f25999a3c9480182f31fc2353a5c0cfe317022ea46188d5d1b2a33546318cff204a400c6a78fe105e6222c6b38d6319c6375c74b8f69166a0a141928be71d2a2bd462e8afe9ed33f8c6188ba91d2e2e046ae90252006353c7f08d1d1d5636546f885b51afa3da474c8a351aaa2f146318cff1c7239bc8108b33191223ec8409031173a2c5c064902e9fc33f8c6188bc518c605545b58cff1a7a3f845d48cbf1d162ccc4b58a5d19952e067f18ba9186235746ca8c6302aa2dac67f8d3d1fc2290c74b8b811fc630c45d48e971b2a37c42da8d7d178a3354631815516d634f44db82e518fe3a540638d67197e3a2c599896b20422dec6198dfb1b792e066668b81158a400c1798ce1197e2ccc8104c319aaa2f14631815516d633fc69e8fe118520b9c5188df10b6a35f47e99079186236f465f8e8b14e625ac5ec8b7b187631ec66cc61b1f3930c64458dd719fe3f846aa82e718623354631815519b2325463f8e5894633f8c6a88cff1fc228c468b4c3399fe3f846198a8b200637546af8bdd20f6371a737cf691d3228d467f8fe1199a38e48018bdd19cd33567f18ba919aa3a5c67f8fe11aaa30c46538c2905ce41e47378fd320963f8c66a8cff1fc235541738fd3079636f46be85b51be2345a825d0312096375459f88971b79335666a8d5519fe3f846188ca717522d4c6568d5d18520b9c83c8ac71f9e34fa656c8971fc62ea467f8fe1146236546f885b51afa35dc5a98cad194e2a446de8dd5094e27a46488fe711d226a45a34cd58f9640c2825ccff1fc227148254b179fc62ea467f8fe1146236546f885b51afa2d4c6ea8b1719aa32425a3cb470c9a362a67fcd4319fe2a846c489fb1766332432c8b6293f735544fd8fe3178a2a845868cc90b6a37c45d48d9518ca34f459b8b6b166637b482a82f31b9635c462a8f8317a238245918d729bdb3f8c5998b6b15422c3466485b51be2345c6a88c651a7a37b4365854b0b023e0c65f8a8d1d0e2c1c5cc8d2a961b19645b14ded9a860c046c48cff154237b46648bb318ca2f145b589fb0fc22c345998bf316f537b663f8d551bda34f45e2830116d6342c79a900e9b1336241808d8913f62dac69e8bc51aaa342c8078b5d1a3a3b8a6c4caa11b1235446f885b5199219645b14d89a06227ec69e8d89170e37dc59a8d3d13f62a344458e150b023f748018b21204a382458e8c4d18aa2cec5e28e490ace416a6fbcc7f1bed2e1e8188d891fba400c5c38c2b136e2e7c50d88e1141a2d145518d549b1336246448fe317523e3c53e8a791d2d36267f18aa11752308c6ca8df10b6a332432c8b62985740c466690031baa3f746158d89199a400c7ee8dd51ed23a6451a89fb04ba258482f8a5918d630546088e39205a3e4459a866b1922409c56a8bf3194e38ea6c4cac51b123b746488d2d1aa93b767f18ba91aa63a5a615cccd20063f746ea8a7918562b1412e8edc9e5311d47944c6f9bc23aba794c3f915892ea65988ba91a7a3ca473682f31a4a31bc5478b31175234f47948e6d05e634946348c7f1ee92a3e5478c7f183e2f12547cd43151e33fc5508b6919922ecc7f08c2714f216d46f88d51199a400c5ee8ce1149e2b12637cfe315422da466485b51be2)) (q (ReplayFast.packedGroup 6 0x2a2463590c7186235f42da8df11aa2196464c8c6b1f7e350452d8bed17ae344a52dcc9914fa296c5118c23215a34046e88a0b0bb62f84086898d15022a92618cc311b553c368498bd9094a40cc78686a71c96322454250b3a16631946be85b51be235445048a9b153a32bc1928c99199a12fc74e8869158a2f0c6b58bc717fe1d4480d50b3986236aa5e1c65918ee0ad45e14a0994fa308c5ec8d0121262824859898d19123e22521cbbd1ab2431c10e9092a18f356452190c69d3b29f46118c891f112f865f08e9d20662a5476b8fa71e6e306c5608e47199e3f142944a839afa16d46f88d17150631a44db8fdd166a2a0c63489b71fba10cc6d58a231ad229f46be9053151242cc2da8c8d195e196463585bb15b22b5c10d8eab1d5e3bac6da8f4d030e3a547238aef18ae3a42646c9b7086636ac32c8c6b191a29ac7e98cdd0cf635ac61f8e90966b2d3c6578b35151a086c68e8eaa969f10cc6d58fd3169e35ac61a8dfb1a653f765418d69136e40cc54a8f6d0bce3a747ee8c491e7e3af2552ca5b14462fb476c8d01154a26347664a83950629225ebc43317ae36ac7df8d4095072a0c6be85b51be235446348d69136e354c4db8cc118d235a453e8d7d20a62a2451185b518d62fbc21990b31b5619640b88a871ae6398c61f8c891ad636dc6828d7897df35f42da8df11aa22a0c6b48c69136e40cc7ee8e9d05f22fba6a9ce0d1912354c7ef855105f22fbc7ac4d739afa16d42678d72950f10cc6d5865918d6200c0c383391e9a33746578a8699bb0ce47a6818719ba10cc6d586591546283453e8c23191a3404535898d1c162f847fa8ba91f423a847d48ffb1836351c6cd4a4394860be45f14ed9952a3db476c4a839ad235f42da8c691912423a6b4d053177d31a68298c691ad22a0c6be8a2f176632e45888e1e95072ef46be90531ad228bc5d98c69197235646be85b51be2354470f8a831e523e3c60c8a0f1c522b140f38a58962335f42da8df11aa2344e53c8c890bce3e3c7c68a0f182204345628d1320be2c426b4cc691972414c6be85b515ae2b646b48df1177e3c7c59782591a2e408c68a8c5b031e3de436e8ce91dd6005c2428cf29e3f414c78f8bbf1afa16d46f88dcd1c1a26dc65c8d1714f2408c68a8c67031e19ec779837b1b5a2e348378ccb119604347ac8f8d1e7e136c8058b9e971b2e345c88e709de72cc48394f1f977e32e46be85b51be2345c8118d15031e3c7c77986dc9e3f2cc48394ef38e361e347794d699afa16d46f88d9498d333246348d6903ea2cbc78f8d2505e62a326b4cd69202233245978bab1a4a0bcc5464bab9e3e3322542ca851a9e2eac7c781f317e131a66648c691ad240446be85b51be2414c5918cc91c3e2ab66a88bbd155a316c6a14c69964633246348e1e9ab32ef46be85b5173e356479590b098d331a45de8d7d20a628bc5d985b51ee621846d589fd1be235427b9cc69177a35f45178bb30b6a37c46a88d4313fa36ac7b98da70b0236027b9cb311b020bcc2c08d251de213d47b95045977a35f42da8a23143e2fd48224aad977a35f45178bb31aa227f46d58b311b020bcc69290749c53287c53c90b7158a360c1fc8e29212527f64fe82730b0e287c85b9093218f360c5624d439afa28bc5d985b513fa34546a190c715892c8e6be85b516462ab48298d7d0b6a346c4db8a9f18d22cbc12c8cef1b5631bc54b8bbf210a2c7c6888b5b195e3d2c7e98b4f1c3235ac60d8ccf16de3362842cc69210a23b47ad5085965e344469282f3151931be12c8b2f18d231bc6888b5b139234e254fcd7d0b6a37c46ca4d1b9ad237c46ca8f5b102209ec12c8b2f1a3634941798a8c964737c468b4b1f95b22b5c6be85b50dba0dec7758ef11b5a322458f8b231b622a7c68a4c6f95b22b5c36e821b1dd533be5978c6919de21842428c6f1a212ab66be85b5155a35f42da9085212a2a5c8298a31136e2efc5028d7d0b6a42548298bbf152e28c463484d710c2365c57890231a2a19640c78de31d663dda6cbca3118d2218432c8de31eb528166d58a05195e23b47e98b4f1c3235ac60d8f5b199e2dbc30d8d971f4528164db838b1afa16d46f88d5118fe31a48538a43099e28146b58fd3187237a43188a28a10b37c468b4aad9ad237c46ca8f5b04f635a47ad8c67155a34941798b3116d64214743896b20dd281663b8141187e28140034af19fba348c43084d718d23bc47fa86dd060e12a47bb8af11d29429e6be85b51be235447558be3214e352c6d88ebf1a2942568298a31212a421c6d54eb39a4a3aca84ad09511da272456f5095936e35f42da9095177e40cc5598a431afa16d46f88d511e5e230463489b7169231d46538b6d18ea288c7038b41199e35ac60084371bd232247604ca78dba14a47bb8e4718ee063c6538d6b1b92385c54c4f2f948626dc7978d351e7e223469850959ab2194c5cf508798d2421c4308c691f7e19646f19094a10f3aac7578d4b210e34dc5aa50959de2061c29490949bc7135c55682e51bc5425646084cf212928c66be85b51be2365284acc6b0cb2218484a4fbf96da31d463586590d523efa829d053050a28c2632c95f18c93efe3078fbe946335f42da85831ab235e270fcd7d0b6a37c468b4c65911e424a618c433094a424a829d053177a35f42da8df11aa230c46648c651c3e) (q (ReplayFast.packedGroup 5 0x41e48498bd905ce340c7b68a4f004a3b627b6cf6d20d541e670f8dd120d629f46348c2920f240cc7b68bf1149d41ae6be906b145e0a145d9506ba0d635646e88bbd043a0be4849506b936e3744634907908662efc6d58155206641ac58c8739103e34e26e8cc691ba2311c5b38c4119262cbc7c78cb908f62fc463990111eb62dac692909117a236ac625867f16b53e3e7c78c931ba22c4470f4f8f96ce311c6348dd11f1e32e45f88d231eb53e3e6e88d7d0b6a3e3c6f88d1699272d9c6238c691ba2324c6be85b519ce32e45f88f5b2022348c70f8df11559348e69190911b55339e6e88ce716ce311c6e88c69196e35f42da90911b5631b46f88d171abe319c8304c6d98da311c63489b71dbe32bc5b38c7f1ba235f42da90231a2a37c462d8d51214e3cfc4468c7299cf339c6ac4b679afa16d46f88d94988f311c6e84bf1804a06545f84c47988e387a636cd7d0b6a37c468b4f3f98d23cfc6368b669f1f29e46348c2719123e3a623cc6914f2309c6238c691a0600945f89032988f293c7b64d258fc22dac36e8d2505e6311c7368e8d16ae3bc2673cc691afa16d46738df11aa13db66348f6d152a40cc6708ebc9ba3387c6e88cc9177e31a459b8b2d18c242446d58fcd208a19fc57d8cdb1a9e2d6c78790350db9353e8358f5aa08b3f346308c69177a35f42da90451a9e2ce46ac8a7b11c22fac6f88d51158a360c84e857b21254276580909c967342446d58b2d166e31044db8edf167232bc6b590b5056a1b747d78a97198e3a7a54bca971de13f365968c69212236ac7e68d2505e636026a7c9a520d631ca5f8cbf11a9d374670f8d7d1ba22efc6be85b51be236545508c61165a35f42da8df11aa2405c6a58fc3165a43427e1cdab1f86194c4db4fc391822d6c7e18b371e962cac57d858317c537465178cc9176637446a090bf20d633426e8c285177a35646e880291afa16d46f88d51217e2cb46ac904516da26945a48f5911c22fac83a8ac50dba1c546db8b409ba337446d54b41968235aa85fcbbd217e36ac6e882851ab137462c38653212542fe2aa90be9e1f065c7874b4996923742550caa11a8241ac66850d198c2434480b4c699afa31a48298a83197216d4644908ea0a7414c5df4a839c3e2ef46be85b51be235446349053150628bc5d98a7d18462a246a18eed169e2a6c7064b4f97b22d3c8494eed95123bb2706ce0d18d2179c8678f59205a3f7a6a1cc69177a414c6a18c5d14852a265de8d7d0b6a37c46a89053150628bc5d98c6915123c3463590b314853c365de8d7d18d2414c5178bb314fa308c7868bbd1afa16d46f88d5118d2414c5418a2f1766) (ReplayFast.packedGroup 3 0x1afa16d46f88d17148231a45858bbf1afa16d46f88d511912432c7e882f51af12c2e63482f518d22c2c5df8c411c3e2b146128dd11992319c4348a3914f240a436d8bd316123eac50f8475219204a485b8dab1f1a434c7338c131822309c4f081e70aaa32e463b8bb8988335f42da8c411be23652620cc69177e35f42da8df11a2e31045988e090dba41cc0c78d15191236c2562ca411afa35145624fab96162efc5e98b0904e6287c85b8fab13fa35f46a24b0996122f9468385b5209a3a626e8c95b18d12efe5df865118d129065208c6896132c246344b0b961631a670f8c691ba241ac53e8c29177a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2040000002000040040060200000000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2040000002000040040060200000000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [9,34,58,66,77,102,106,153,161,162,174,186,205,234,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
